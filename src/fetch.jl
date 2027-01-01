# Where the OSR rules come from.
#
# By default, the osr-rules-condensed artifact (Artifacts.toml): the rule files of one
# OpenSymbolicRules Integration commit, condensed (scripts/build_rules.jl), which Pkg
# downloads when the package is installed and which then work offline. Two alternatives:
#
# - a directory, by `use_rules_dir!(dir)` or ENV["OSR_RULES_DIR"]: an Integration
#   checkout, for work on the rules themselves, or a condensed tree;
# - `update_rules!(; ref = "main")`: an Integration branch, tag or commit downloaded
#   from GitHub into a Scratch.jl space (one directory per ref), kept for offline use.
#
# Which rule files a client loads, and in what order, is the client's choice: see
# `rule_files`.

const INTEGRATION_REPO = "OpenSymbolicRules/Integration"
const _LOCAL_DIR = Ref{Union{Nothing,String}}(nothing)
const _ON_CHANGE = Function[]

"""
    on_rules_change(f)

Call `f()` whenever the rules directory changes ([`use_rules_dir!`](@ref),
[`update_rules!`](@ref)): for a client to drop the rule sets it keeps.
"""
on_rules_change(f) = (push!(_ON_CHANGE, f); nothing)

"""
    rules_dir()

The directory of the rules in use: the one set with [`use_rules_dir!`](@ref), else
`ENV["OSR_RULES_DIR"]`, else the osr-rules-condensed artifact.
"""
function rules_dir()
    _LOCAL_DIR[] !== nothing && return _LOCAL_DIR[]
    d = get(ENV, "OSR_RULES_DIR", "")
    isempty(d) ? condensed_rules_dir() : d
end

"the osr-rules-condensed artifact's directory"
condensed_rules_dir() = artifact"osr-rules-condensed"

"""
    use_rules_dir!(dir)
    use_rules_dir!(nothing)

Use the rules in `dir` (an OpenSymbolicRules Integration checkout or download, or a
condensed tree); `nothing` goes back to `ENV["OSR_RULES_DIR"]` or the artifact.
"""
function use_rules_dir!(dir)
    dir === nothing || _is_rules_dir(dir) ||
        throw(ArgumentError("$dir has no rules/ directory (or order.txt): not a rules tree"))
    _LOCAL_DIR[] = dir === nothing ? nothing : abspath(dir)
    foreach(f -> f(), _ON_CHANGE)
    nothing
end
_is_rules_dir(dir) = isdir(joinpath(dir, "rules")) || isfile(joinpath(dir, "order.txt"))

"""
    download_rules(; ref = "main", update = false)

The directory of the OpenSymbolicRules Integration tree at `ref` (a branch, tag or
commit), downloaded from GitHub the first time or when `update` is set. It is the whole
tree, the test problems included.
"""
function download_rules(; ref::AbstractString = "main", update::Bool = false)
    dir = joinpath(Scratch.@get_scratch!("integration"), replace(ref, r"[^A-Za-z0-9._-]" => "_"))
    if update || !isdir(joinpath(dir, "rules"))
        _download_tree(ref, dir)
    end
    dir
end

"""
    update_rules!(; ref = "main")

Download the OpenSymbolicRules Integration tree at `ref` again (for a branch, its latest
commit) and use it. Gives [`rules_version`](@ref).
"""
function update_rules!(; ref::AbstractString = "main")
    use_rules_dir!(download_rules(; ref, update = true))
    rules_version()
end

function _download_tree(ref, dir)
    url = "https://codeload.github.com/$INTEGRATION_REPO/tar.gz/$ref"
    @info "OSRIntegrationBase: downloading OpenSymbolicRules Integration ($ref)"
    tmp = mktempdir()
    try
        tgz = Downloads.download(url, joinpath(tmp, "rules.tar.gz"))
        out = joinpath(tmp, "x")
        open(tgz) do io
            Tar.extract(CodecZlib.GzipDecompressorStream(io), out)
        end
        top = only(readdir(out; join = true))       # Integration-<ref>/
        isdir(dir) && rm(dir; recursive = true)
        mkpath(dirname(dir))
        mv(top, dir)
        sha = occursin(r"^[0-9a-f]{40}$", ref) ? ref : _remote_sha(ref)
        sha === nothing || write(joinpath(dir, ".osr-sha"), sha)
    finally
        rm(tmp; recursive = true, force = true)
    end
    dir
end

function _remote_sha(ref)
    try
        io = IOBuffer()
        Downloads.request("https://api.github.com/repos/$INTEGRATION_REPO/commits/$ref";
            output = io, headers = ["Accept" => "application/vnd.github.sha"])
        s = strip(String(take!(io)))
        occursin(r"^[0-9a-f]{40}$", s) ? s : nothing
    catch
        nothing
    end
end

"""
    rules_version(dir = rules_dir())

Where the rules came from: the directory, and the Integration commit when it is known.
"""
function rules_version(dir = rules_dir())
    src, sha, git = joinpath(dir, "SOURCE.txt"), joinpath(dir, ".osr-sha"), joinpath(dir, ".git")
    commit = isfile(src) ? (m = match(r"[0-9a-f]{40}", read(src, String)); m === nothing ? nothing : m.match) :
        isfile(sha) ? strip(read(sha, String)) :
        ispath(git) ? (try readchomp(`git -C $dir rev-parse HEAD`) catch; nothing end) : nothing
    (dir = dir, commit = commit)
end

"""
    upstream_dir()

A whole OpenSymbolicRules Integration tree, test problems included, for the rules in use:
the rules directory if it is one, else the download of its commit.
"""
function upstream_dir()
    dir = rules_dir()
    isdir(joinpath(dir, "tests")) && return dir
    c = rules_version(dir).commit
    c === nothing && error("the commit of the rules in $dir is not known")
    download_rules(; ref = c)
end

# a rule file's name, from RUBI's name for it ("1.1.1.1 (a+b x)^m") or its own
_rule_file_name(n) = (n = replace(strip(n), ' ' => '-'); endswith(n, ".json") ? n : n * ".json")

# RUBI 4.16.1's load order, as rule file names: a rule's priority depends on it
const RUBI_LOAD_ORDER = [_rule_file_name(l) for l in eachline(joinpath(@__DIR__, "rubi_load_order.txt"))
                         if !isempty(l) && !startswith(l, '#')]

"""
    rule_files(dir = rules_dir(); files = nothing) -> Vector{String}

The paths of rule files in `dir`, in load order, which sets a rule's priority: those named
in `files` (names such as "1.1.1.1-(a+b-x)^m.json", RUBI's "1.1.1.1 (a+b x)^m" too), in
that order; else those of the tree's order.txt; else RUBI's load order, less any file the
tree does not have (with a warning). A file in `files` or order.txt must be there.
"""
function rule_files(dir::AbstractString = rules_dir(); files = nothing)
    root = isdir(joinpath(dir, "rules")) ? joinpath(dir, "rules") : dir
    path = Dict{String,String}()
    for (d, _, fs) in walkdir(root), f in fs
        endswith(f, ".json") && f != "meta.json" && (path[f] = joinpath(d, f))
    end
    order = joinpath(dir, "order.txt")
    names = files !== nothing ? map(_rule_file_name, files) :
        isfile(order) ? [_rule_file_name(l) for l in eachline(order) if !isempty(strip(l))] : nothing
    if names === nothing
        lost = filter(n -> !haskey(path, n), RUBI_LOAD_ORDER)
        isempty(lost) || @warn "OSRIntegrationBase: RUBI rule files not in $root: $(join(lost, ", "))"
        return [path[n] for n in RUBI_LOAD_ORDER if haskey(path, n)]
    end
    lost = filter(n -> !haskey(path, n), names)
    isempty(lost) || throw(ArgumentError("rule files not in $root: $(join(lost, ", "))"))
    [path[n] for n in names]
end
