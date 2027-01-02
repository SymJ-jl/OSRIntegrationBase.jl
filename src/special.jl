# The special functions of RUBI's exponential answers: Erf, Erfc, Erfi, ExpIntegralEi and
# Gamma (Γ(a), and Γ(a, z), the upper incomplete one), as function calls erf, erfc, erfi,
# expinti and gamma; their values at complex points, for isazero and verify, by power series
# in BigFloat, with guard bits for the series' cancellation; and their derivatives.
# (Mathematica's principal branches: log z and z^a principal.)

for (h, f) in ("Erf" => :erf, "Erfc" => :erfc, "Erfi" => :erfi, "ExpIntegralEi" => :expinti, "Gamma" => :gamma)
    FUNCTION_NAMES[h] = f
    FUNCS[h] = (K, as...) -> fncall(K, f, collect(as))
end

# f(z) in BigFloat, extra bits more than T has, as Complex{T}
function _special(f, ::Type{T}, extra, zs...) where {T}
    p = (T === BigFloat ? precision(BigFloat) : 64) + 64 + ceil(Int, extra)
    setprecision(BigFloat, p) do
        Complex{T}(f(map(z -> Complex{BigFloat}(z), zs)...))
    end
end
_eps(z) = eps(real(typeof(z)))

# erf z = 2/√π Σ (-1)^n z^(2n+1)/(n! (2n+1)); erfi z = -i erf(i z), the same without the signs
function _erf_series(z, sgn)
    t, s, w = z, z, sgn * z^2
    for n in 1:100_000
        t *= w / n
        d = t / (2n + 1)
        s += d
        abs(d) < _eps(z) * abs(s) && break
    end
    2 / sqrt(oftype(real(z), π)) * s
end
# Ei z = γ + log z + Σ z^k/(k k!); E1 z = Γ(0, z) = -γ - log z - Σ (-z)^k/(k k!)
function _ei_terms(z)
    t, s = one(z), zero(z)
    for k in 1:100_000
        t *= z / k
        d = t / k
        s += d
        abs(d) < _eps(z) * (abs(s) + 1) && break
    end
    s
end
# (γ in z's precision: -Base.MathConstants.eulergamma is a Float64)
_γ(z) = oftype(real(z), Base.MathConstants.eulergamma)
_ei_series(z) = _γ(z) + log(z) + _ei_terms(z)
# the Bernoulli numbers B_2, B_4, …, B_2n (their recurrence Σ_{j<m} C(m+1, j) B_j = -(m+1) B_m)
const _BERNOULLI = let B = Rational{BigInt}[1]
    for m in 1:120
        push!(B, -sum(binomial(big(m + 1), j) * B[j+1] for j in 0:m-1) / (m + 1))
    end
    [B[2k+1] for k in 1:60]
end
# Γ(a): for Re a < 1/2 by the reflection formula; else a shifted past 60 and Stirling's series
function _gamma1(a)
    real(a) < 1 // 2 && return oftype(a, π) / (sin(oftype(a, π) * a) * _gamma1(1 - a))
    w, q = a, one(a)
    while abs(w) < 60
        q *= w
        w += 1
    end
    s = (w - 1 // 2) * log(w) - w + log(2 * oftype(real(a), π)) / 2
    for (k, b) in enumerate(_BERNOULLI)
        d = b / (2k * (2k - 1) * w^(2k - 1))
        s += d
        abs(d) < _eps(a) * abs(s) && break
    end
    exp(s) / q
end
# Γ(a, z) = Γ(a) - z^a Σ (-z)^n/(n! (a + n)); for a = 0, -1, … E1(z) = Γ(0, z) and
# Γ(a, z) = (Γ(a + 1, z) - z^a e^-z)/a
function _gamma2(a, z)
    if isinteger(a) && real(a) <= 0
        g = -_γ(z) - log(z) - _ei_terms(-z)
        for k in 0:-1:Int(real(a))+1
            g = (g - z^(k - 1) * exp(-z)) / (k - 1)
        end
        return g
    end
    t, s = one(z), 1 / a
    for n in 1:100_000
        t *= -z / n
        d = t / (a + n)
        s += d
        abs(d) < _eps(z) * abs(s) && break
    end
    _gamma1(a) - z^a * s
end

_erf(z::Complex{T}) where {T} = _special(w -> _erf_series(w, -1), T, 1.5abs(z)^2, z)
_erfi(z::Complex{T}) where {T} = _special(w -> _erf_series(w, 1), T, 1.5abs(z)^2, z)
_erfc(z::Complex{T}) where {T} = 1 - _erf(z)
_expinti(z::Complex{T}) where {T} = _special(_ei_series, T, 1.5abs(z), z)
_gamma(a::Complex{T}) where {T} = _special(_gamma1, T, 0, a)
_gamma(a::Complex{T}, z::Complex{T}) where {T} = _special(_gamma2, T, 1.5abs(z) + 8abs(a), a, z)
for f in (:erf, :erfc, :erfi, :expinti, :gamma)
    NUMERIC[f] = getfield(@__MODULE__, Symbol(:_, f))
end
DERIVATIVE[:erf] = z -> 2 / sqrt(oftype(real(z), π)) * exp(-z^2)
DERIVATIVE[:erfc] = z -> -2 / sqrt(oftype(real(z), π)) * exp(-z^2)
DERIVATIVE[:erfi] = z -> 2 / sqrt(oftype(real(z), π)) * exp(z^2)
DERIVATIVE[:expinti] = z -> exp(z) / z
