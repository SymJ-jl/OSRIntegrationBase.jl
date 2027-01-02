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

@testset "Special functions: values to 256 bits" begin
    B = OSRIntegrationBase
    setprecision(BigFloat, 256) do
        C(s) = Complex{BigFloat}(parse(BigFloat, s))
        near(a, b, tol = big(10)^-60) = abs(a - b) < tol
        z1, z = C("1"), Complex{BigFloat}(big"0.7", big"0.4")
        @test near(B._erf(z1), C("0.842700792949714869341220635082609259296066997966302908459937897834717"))
        @test near(B._erfc(z1), 1 - B._erf(z1))
        @test near(B._erfi(z), -im * B._erf(im * z))
        # Float64 values (SpecialFunctions'), and each derivative by a central difference
        @test abs(B._erfi(z1) - 1.6504257587975428) < 1e-15
        @test abs(B._expinti(z1) - 1.8951178163559366) < 1e-15
        @test abs(B._gamma(C("0"), z1) - 0.21938393439552029) < 1e-15
        h = big(10)^-30
        d(f, w) = (f(w + h) - f(w - h)) / 2h
        for f in (:erf, :erfi, :expinti)
            @test near(d(getfield(B, Symbol(:_, f)), z), B.DERIVATIVE[f](z), big(10)^-40)
        end
        a = Complex{BigFloat}(big"1.3", big"-0.2")
        @test near(d(w -> B._gamma(a, w), z), -z^(a - 1) * exp(-z), big(10)^-40)
        # Γ(1/2) = √π, Γ(5) = 24; Γ(1, z) = e^-z; Γ(0, x) = -Re Ei(-x) (Ei on its principal branch); Γ(a + 1, z) = a Γ(a, z) + z^a e^-z
        @test near(B._gamma(C("0.5")), sqrt(Complex{BigFloat}(big(π))))
        @test near(B._gamma(C("5")), C("24"))
        @test near(B._gamma(C("1"), z), exp(-z))
        @test near(B._gamma(C("0"), z1), -real(B._expinti(-z1)))
        @test near(B._gamma(a + 1, z), a * B._gamma(a, z) + z^a * exp(-z))
        @test near(B._gamma(C("-2"), z), (B._gamma(C("-1"), z) - z^-2 * exp(-z)) / -2)
    end
end

@testset "PolyLog and ζ: values to 256 bits" begin
    B = OSRIntegrationBase
    setprecision(BigFloat, 256) do
        C(x) = Complex{BigFloat}(x)
        p, l2 = big(π), log(big(2))
        near(a, b, tol = big(10)^-60) = abs(a - b) < tol
        # known values; the inversion formula; Li_n(-1) = -(1 - 2^(1-n)) ζ(n)
        @test near(B._li(2, C(1 // big(2))), p^2 / 12 - l2^2 / 2)
        @test near(B._li(2, C(-1)), -p^2 / 12)
        @test near(B._li(2, C(-3)) + B._li(2, C(-1 // big(3))), -p^2 / 6 - log(big(3))^2 / 2)
        @test near(B._li(3, C(-1)), -3 * B._zeta_int(3, BigFloat) / 4)
        @test near(B._zeta_c(C(2)), p^2 / 6) && near(B._zeta_c(C(-1)), C(-1 // big(12))) && near(B._zeta_c(C(0)), C(-1 // big(2)))
        # d/dz Li_s(z) = Li_{s-1}(z)/z, for integer and complex orders, in each region (|z| <= 1/2,
        # the expansion in log z, |z| >= 2)
        h = big(10)^-30
        s = Complex{BigFloat}(big"2.3", big"0.4")
        for z in (Complex{BigFloat}(big"0.3", big"0.2"), Complex{BigFloat}(big"0.9", big"-0.6"), Complex{BigFloat}(big"-2.5", big"1.5"))
            for n in 2:4
                @test near((B._li(n, z + h) - B._li(n, z - h)) / 2h, (n == 2 ? -log(1 - z) : B._li(n - 1, z)) / z, big(10)^-40)
            end
            @test near((B._li_general(s, z + h) - B._li_general(s, z - h)) / 2h, B._li_general(s - 1, z) / z, big(10)^-40)
        end
        # continuous across |z| = 1/2 and 2
        for r in (big"0.5", big"2.0")
            w = r * cis(big"0.7")
            @test near(B._li(3, w * (1 + big(10)^-40)), B._li(3, w * (1 - big(10)^-40)), big(10)^-35)
        end
    end
end

@testset "Section 8's functions: values, derivatives" begin
    B = OSRIntegrationBase
    setprecision(BigFloat, 256) do
        C(x) = Complex{BigFloat}(x)
        near(a, b, tol = big(10)^-60) = abs(a - b) < tol
        h = big(10)^-30
        dd(f, z) = (f(z + h) - f(z - h)) / 2h
        z = Complex{BigFloat}(big"0.7", big"0.4")
        # the functions whose derivatives are elementary, at a complex point
        for (f, d) in ((B._fresnels, w -> sin(big(π) * w^2 / 2)), (B._fresnelc, w -> cos(big(π) * w^2 / 2)),
                       (B._sinint, w -> sin(w) / w), (B._cosint, w -> cos(w) / w),
                       (B._sinhint, w -> sinh(w) / w), (B._coshint, w -> cosh(w) / w))
            @test near(dd(f, z), d(z), big(10)^-40)
        end
        w = B._lambertw(z)
        @test near(w * exp(w), z)
        # ζ(2) = π²/6; ζ(s, 1) = ζ(s); ζ(s, a) - ζ(s, a + 1) = a^-s; ψ(1) = -γ; ψ'(1) = π²/6;
        # ψ(z + 1) = ψ(z) + 1/z; ψ^(-1) = log Γ
        @test near(B._zetaval(C(2)), big(π)^2 / 6)
        @test near(B._zetaval(C(big"2.5"), C(1)), B._zetaval(C(big"2.5")))
        @test near(B._zetaval(C(3), z) - B._zetaval(C(3), z + 1), z^-3)
        @test near(B._polygamma(C(0), C(1)), C(-big(Base.MathConstants.eulergamma)))
        @test near(B._polygamma(C(1), C(1)), big(π)^2 / 6)
        @test near(B._polygamma(C(0), z + 1) - B._polygamma(C(0), z), 1 / z)
        @test near(B._polygamma(C(-1), z), log(B._gamma(z)))
        # E_n: E_1 = Γ(0, z); E_n' = -E_(n-1); J_ν: J_(1/2)(z) = sqrt(2/(π z)) sin z; pFq: 1F1(1; 2; z) = (e^z - 1)/z
        @test near(B._expint(C(1), z), B._gamma(C(0), z))
        @test near(dd(w -> B._expint(C(3), w), z), -B._expint(C(2), z), big(10)^-40)
        @test near(B._besselj(C(1 // 2), z), sqrt(2 / (big(π) * z)) * sin(z))
        @test near(B._hypergeometricpfq(C(1), C(1), C(1), C(2), z), (exp(z) - 1) / z)
    end
end
