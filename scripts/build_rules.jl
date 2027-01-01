# Build the osr-rules-condensed artifact from an OpenSymbolicRules Integration checkout.
#
#     julia --project=scripts scripts/build_rules.jl INTEGRATION_DIR OUTDIR
#
# The artifact is the checkout's rules/ tree, in the same layout, with each file written
# without whitespace and without what no loader reads: a file's `$schema` and `semantics`,
# a rule's `provenance` and `references`. It also holds docs/rubi-errata.json, the rules'
# LICENSE, and SOURCE.txt (the checkout's commit). It is added to the local artifact store,
# and OUTDIR gets the tarball and the Artifacts.toml entry for it. To publish: attach the
# tarball to a release tagged rules-<short commit>, and replace the entry in Artifacts.toml.

using JSON, Pkg, Pkg.Artifacts, SHA

const NAME = "osr-rules-condensed"
const REPO = "SymJ-jl/OSRIntegrationBase.jl"
const DROP_FILE = ("\$schema", "semantics")
const DROP_RULE = ("provenance", "references")

_drop(d, ks) = Dict{String,Any}(k => v for (k, v) in d if !(k in ks))

function condense(src, dest)
    root = joinpath(src, "rules")
    n = 0
    for (d, _, fs) in walkdir(root), f in fs
        endswith(f, ".json") || continue
        p = joinpath(d, f)
        out = joinpath(dest, "rules", relpath(p, root))
        mkpath(dirname(out))
        data = JSON.parsefile(p)
        if haskey(data, "rules")
            data = _drop(data, DROP_FILE)
            data["rules"] = [_drop(r, DROP_RULE) for r in data["rules"]]
            n += 1
        end
        write(out, JSON.json(data))
    end
    mkpath(joinpath(dest, "docs"))
    cp(joinpath(src, "docs", "rubi-errata.json"), joinpath(dest, "docs", "rubi-errata.json"))
    cp(joinpath(src, "LICENSE"), joinpath(dest, "LICENSE"))
    n
end

function main(src, outdir)
    sha = readchomp(`git -C $src rev-parse HEAD`)
    isempty(readchomp(`git -C $src status --porcelain rules docs`)) ||
        error("$src has uncommitted changes in rules/ or docs/")
    short = sha[1:7]
    n = 0
    hash = create_artifact() do dir
        n = condense(src, dir)
        write(joinpath(dir, "SOURCE.txt"), """
            OpenSymbolicRules/Integration $sha
            The rule files of that commit, condensed: see scripts/build_rules.jl in $REPO.
            """)
    end
    mkpath(outdir)
    tarball = joinpath(outdir, "$NAME-$short.tar.gz")
    archive_artifact(hash, tarball)
    sha256 = bytes2hex(open(SHA.sha256, tarball))
    url = "https://github.com/$REPO/releases/download/rules-$short/$NAME-$short.tar.gz"
    toml = joinpath(outdir, "Artifacts.toml")
    isfile(toml) && rm(toml)
    bind_artifact!(toml, NAME, hash; download_info = [(url, sha256)])
    println("$n rule files, tree $(bytes2hex(hash.bytes)), $(filesize(tarball)) bytes: $tarball")
end

main(ARGS...)
