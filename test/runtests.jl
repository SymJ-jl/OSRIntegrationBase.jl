# The shared code needs a kernel: its tests are those of SymbolicUtilsOSR and SymJOSR.
using Test, OSRIntegrationBase
@test OSRIntegrationBase.wildcard("b.") == (:b, :optional, nothing)
@test OSRIntegrationBase.wildcard("m_integer") == (:m, :blank, "integer")

@testset "The rules: artifact, directory, load order" begin
    B = OSRIntegrationBase
    d = B.rules_dir()
    @test d == B.condensed_rules_dir() && isfile(joinpath(d, "SOURCE.txt"))
    @test occursin(r"^[0-9a-f]{40}$", B.rules_version().commit)
    # RUBI's order, all of it in the artifact; or the files asked for, in the order asked
    fs = B.rule_files()
    @test length(fs) == length(B.RUBI_LOAD_ORDER) && basename(fs[1]) == "1.1.1.1-(a+b-x)^m.json"
    @test all(isfile, fs) && !isempty(B.JSON.parsefile(fs[1])["rules"])
    two = B.rule_files(; files = ["1.1.1.2 (a+b x)^m (c+d x)^n", "1.1.1.1-(a+b-x)^m.json"])
    @test basename.(two) == ["1.1.1.2-(a+b-x)^m-(c+d-x)^n.json", "1.1.1.1-(a+b-x)^m.json"]
    @test_throws ArgumentError B.rule_files(; files = ["no such file"])
    # a flat directory with an order.txt
    mktempdir() do t
        cp(two[1], joinpath(t, basename(two[1])))
        write(joinpath(t, "order.txt"), basename(two[1]) * "\n")
        @test B.rule_files(t) == [joinpath(t, basename(two[1]))]
        # another directory: by use_rules_dir! or ENV["OSR_RULES_DIR"], which clients hear of
        n = Ref(0)
        B.on_rules_change(() -> n[] += 1)
        B.use_rules_dir!(t)
        @test B.rules_dir() == abspath(t) && n[] == 1 && B.rules_version().commit === nothing
        B.use_rules_dir!(nothing)
        @test B.rules_dir() == d && n[] == 2
        withenv("OSR_RULES_DIR" => t) do
            @test B.rules_dir() == t
        end
        @test_throws ArgumentError B.use_rules_dir!(joinpath(t, "nothing here"))
    end
end
