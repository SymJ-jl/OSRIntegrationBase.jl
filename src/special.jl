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

# ---- PolyLog[n, z], polylog(n, z): for an integer n <= 1 rational in z, as Mathematica has
# it (PolyLog[1, z] = -Log[1 - z], PolyLog[0, z] = z/(1 - z), z d/dz for the others). Its
# values, for n >= 2, in BigFloat: the series for |z| <= 1/2; for |z| >= 2 the inversion
# formula; between, the expansion in μ = log z (|μ| < 2π),
#   Li_n(z) = Σ_{k≠n-1} ζ(n-k) μ^k/k! + μ^(n-1)/(n-1)! (H_{n-1} - log(-μ)),
# with ζ(1 - m) = -B_m/m for m ≥ 1 (ζ(0) = -1/2), ζ of positive integers ≥ 2 by sums.
FUNCTION_NAMES["PolyLog"] = :polylog
FUNCS["PolyLog"] = function (K, n, z)
    (isintnum(n) && -6 <= numval(n) <= 1) || return fncall(K, :polylog, [n, z])
    k = Int(numval(n))
    k == 1 && return neg(K, fncall(K, :log, [sub(K, one_(K), z)]))
    # z d/dz applied -k times to z/(1 - z), in a variable y, then z for y
    y = symbol(K, :𝓎)
    w = mul(K, [y, inv_(K, sub(K, one_(K), y))])
    for _ in 1:-k
        w = cancel(K, mul(K, [y, derivative(K, w, y)]))
    end
    subst(K, w, y, z)
end
# B_0, ..., B_m (B_1 = -1/2), B[m+1] = B_m, made on first use
const _B = Rational{BigInt}[1]
const _B_LOCK = ReentrantLock()
function _bernoulli(m)
    @lock _B_LOCK while length(_B) <= m
        k = length(_B)
        push!(_B, -sum(binomial(big(k + 1), j) * _B[j+1] for j in 0:k-1) / (k + 1))
    end
    _B[m+1]
end
# ζ(s), s an integer ≥ 2: Σ 1/k^s with an Euler–Maclaurin tail
function _zeta_int(s, T)
    N = 40
    z = sum(one(T) / T(k)^s for k in 1:N-1)
    z += one(T) / ((s - 1) * T(N)^(s - 1)) + one(T) / (2 * T(N)^s)
    for j in 1:40
        t = T(_bernoulli(2j)) / factorial(big(2j)) * prod(T(s + i) for i in 0:2j-2) / T(N)^(s + 2j - 1)
        z += t
        abs(t) < eps(T) * abs(z) && break
    end
    z
end
_zeta(m, T) = m == 1 ? nothing : m == 0 ? -one(T) / 2 : m < 0 ? -T(_bernoulli(1 - m)) / (1 - m) : _zeta_int(m, T)
function _li_series(n, z)
    s, t = zero(z), one(z)
    for k in 1:1_000_000
        t *= z
        d = t / oftype(real(z), k)^n
        s += d
        abs(d) < _eps(z) * abs(s) && break
    end
    s
end
function _li_log(n, z)
    T = real(typeof(z))
    μ = log(z)
    s, t = zero(z), one(z)                 # t = μ^k/k!
    H = sum(one(T) / j for j in 1:n-1; init = zero(T))
    for k in 0:100_000
        k > 0 && (t *= μ / k)
        if k == n - 1
            s += t * (H - log(-μ))
        else
            d = _zeta(n - k, T) * t
            s += d
            k > n && !iszero(d) && abs(d) < _eps(z) * abs(s) && break
        end
    end
    s
end
# Bernoulli polynomial B_n(x)
_bpoly(n, x) = sum(binomial(big(n), k) * oftype(x, _bernoulli(k)) * x^(n - k) for k in 0:n)
function _li(n::Integer, z::Complex{T}) where {T}
    n == 1 && return -log(1 - z)
    n == 0 && return z / (1 - z)
    iszero(z) && return z
    abs(z) <= 1 // 2 && return _li_series(n, z)
    if abs(z) >= 2
        # Li_n(z) + (-1)^n Li_n(1/z) = -(2πi)^n/n! B_n(1/2 + log(-z)/(2πi)), z not in (0, 1)
        w = 2 * T(π) * im
        return -w^n / factorial(big(n)) * _bpoly(n, 1 // 2 + log(-z) / w) - (-1)^n * _li(n, 1 / z)
    end
    _li_log(n, z)
end

# ζ(w), w complex, not 1: Euler–Maclaurin for Re w >= 1/2, the functional equation below
# the terms summed before the Euler–Maclaurin tail, for the precision of T: the tail's
# smallest term is about e^(-2πN), and it has to be below eps(T)
_em_terms(T) = 20 + ceil(Int, 0.13 * (T === BigFloat ? precision(BigFloat) : 53))
function _zeta_c(w::Complex{T}) where {T}
    iszero(w) && return -one(w) / 2
    if real(w) < 1 // 2
        p = T(π)
        return 2^w * p^(w - 1) * sin(p * w / 2) * _gamma1(1 - w) * _zeta_c(1 - w)
    end
    N = _em_terms(T) + ceil(Int, abs(w))
    s = sum(T(k)^(-w) for k in 1:N-1)
    s += T(N)^(1 - w) / (w - 1) + T(N)^(-w) / 2
    f = w                                          # (w)_(2j-1) = w (w+1) ... (w+2j-2)
    for j in 1:200
        j > 1 && (f *= (w + 2j - 3) * (w + 2j - 2))
        t = T(_bernoulli(2j)) / factorial(big(2j)) * f * T(N)^(-w - 2j + 1)
        s += t
        abs(t) < eps(T) * abs(s) && break
    end
    s
end

# Li_s(z), s complex not an integer: the series for |z| <= 1/2; else, for |log z| < 2π,
# Γ(1 - s) (-μ)^(s - 1) + Σ_k ζ(s - k) μ^k/k!, μ = log z
function _li_general(s::Complex{T}, z::Complex{T}) where {T}
    if abs(z) <= 1 // 2
        acc, t = zero(z), one(z)
        for k in 1:1_000_000
            t *= z
            d = t / T(k)^s
            acc += d
            abs(d) < eps(T) * abs(acc) && break
        end
        return acc
    end
    μ = log(z)
    abs(μ) < 2 * T(π) || throw(DomainError(z, "PolyLog: |log z| >= 2π"))
    acc = _gamma1(1 - s) * (-μ)^(s - 1)
    t = one(z)
    for k in 0:100_000
        k > 0 && (t *= μ / k)
        d = _zeta_c(s - k) * t
        acc += d
        k > 2 && abs(d) < eps(T) * abs(acc) && break
    end
    acc
end

# Li_n(z): an integer n >= 2 as above, any other n by _li_general (Li_1, Li_0, ... are PolyLog's
# own simplifications)
_polylog(n::Complex{T}, z::Complex{T}) where {T} = isinteger(n) && real(n) >= 2 ?
    _special((m, w) -> _li(Int(real(m)), w), T, 0, n, z) :
    isinteger(n) && real(n) == 1 ? -log(1 - z) : _special(_li_general, T, 0, n, z)
NUMERIC[:polylog] = _polylog

# ---- LogIntegral[z] = Ei(log z), LogGamma[z] = log Γ(z) (principal: for the numeric check)
for (h, f) in ("LogIntegral" => :logint, "LogGamma" => :loggamma)
    FUNCTION_NAMES[h] = f
    FUNCS[h] = (K, as...) -> fncall(K, f, collect(as))
end
_logint(z::Complex{T}) where {T} = _expinti(log(z))
_loggamma(z::Complex{T}) where {T} = log(_gamma(z))
NUMERIC[:logint] = _logint
NUMERIC[:loggamma] = _loggamma
DERIVATIVE[:logint] = z -> 1 / log(z)

# ---- Section 8's functions: FresnelS, FresnelC; SinIntegral, CosIntegral, SinhIntegral,
# CoshIntegral; ProductLog; ExpIntegralE[n, z]; Zeta[s], Zeta[s, a]; PolyGamma[n, z]; BesselJ;
# HypergeometricPFQ[{a...}, {b...}, z] (as hypergeometricpfq(p, q, a..., b..., z)); Factorial
# (as Γ(x + 1)); EulerGamma (the name eulergamma). Values at complex points by series in
# BigFloat, as above; derivatives here or in dvalue.
for (h, f) in ("FresnelS" => :fresnels, "FresnelC" => :fresnelc, "SinIntegral" => :sinint,
               "CosIntegral" => :cosint, "SinhIntegral" => :sinhint, "CoshIntegral" => :coshint,
               "ProductLog" => :lambertw, "PolyGamma" => :polygamma, "BesselJ" => :besselj)
    FUNCTION_NAMES[h] = f
    FUNCS[h] = (K, as...) -> fncall(K, f, collect(as))
end
# ExpIntegralE[-m, z], m = 0, 1, ...: m! e^-z Σ_{k<=m} z^k/k! / z^(m+1), as Mathematica has it
FUNCTION_NAMES["ExpIntegralE"] = :expint
FUNCS["ExpIntegralE"] = function (K, n, z)
    (isintnum(n) && numval(n) <= 0) || return fncall(K, :expint, Any[n, z])
    m = -Int(numval(n))
    s = add(K, [mul(K, [number(K, 1 // factorial(big(k))), pow(K, z, number(K, k))]) for k in 0:m])
    mul(K, [number(K, factorial(big(m))), _f(K, :exp, neg(K, z)), s, pow(K, z, number(K, -(m + 1)))])
end
FUNCTION_NAMES["Zeta"] = :zeta
# Zeta[s, a] for a = 1 is Zeta[s]
FUNCS["Zeta"] = (K, as...) -> length(as) == 2 && isnum(as[2]) && isone(numval(as[2])) ?
    fncall(K, :zeta, Any[as[1]]) : fncall(K, :zeta, collect(as))
FUNCTION_NAMES["Factorial"] = :gamma
FUNCS["Factorial"] = (K, u) -> fncall(K, :gamma, Any[add(K, [u, one_(K)])])
FUNCTION_NAMES["HypergeometricPFQ"] = :hypergeometricpfq
FUNCS["HypergeometricPFQ"] = (K, a, b, z) ->
    fncall(K, :hypergeometricpfq, Any[number(K, length(a)); number(K, length(b)); a; b; z])
NUMERIC_NAMES[:eulergamma] = Base.MathConstants.eulergamma

# S(z) = Σ (-1)^n (π/2)^(2n+1) z^(4n+3)/((2n+1)! (4n+3)), C(z) = Σ (-1)^n (π/2)^(2n) z^(4n+1)/((2n)! (4n+1))
function _fresnel_series(z, s)
    w = oftype(real(z), π) / 2 * z^2
    u = s ? w : one(z)
    acc = u * z / (s ? 3 : 1)
    for n in 1:100_000
        u *= s ? -w^2 / ((2n) * (2n + 1)) : -w^2 / ((2n - 1) * (2n))
        d = u * z / (4n + (s ? 3 : 1))
        acc += d
        abs(d) < _eps(z) * abs(acc) && break
    end
    acc
end
# Si, Shi = Σ (∓1)^n z^(2n+1)/((2n+1)(2n+1)!); Ci, Chi = γ + log z + Σ (∓1)^n z^(2n)/(2n (2n)!)
function _si_series(z, sgn)
    u, acc = z, z
    for n in 1:100_000
        u *= sgn * z^2 / ((2n) * (2n + 1))
        d = u / (2n + 1)
        acc += d
        abs(d) < _eps(z) * abs(acc) && break
    end
    acc
end
function _ci_series(z, sgn)
    u, acc = one(z), zero(z)
    for n in 1:100_000
        u *= sgn * z^2 / ((2n - 1) * (2n))
        d = u / (2n)
        acc += d
        abs(d) < _eps(z) * (abs(acc) + 1) && break
    end
    _γ(z) + log(z) + acc
end
# W(z), the principal branch, by Halley's iteration (generic: also Float64)
function _lambertw(z)
    iszero(z) && return z
    o = one(z)
    p = sqrt(2 * (exp(o) * z + 1))                 # near the branch point -1/e
    w = abs(z + exp(-o)) < 3 // 10 ? -1 + p - p^2 / 3 : abs(z) < 3 ? log(1 + z) : log(z) - log(log(z))
    for _ in 1:200
        ew = exp(w)
        f = w * ew - z
        wn = w - f / (ew * (w + 1) - (w + 2) * f / (2w + 2))
        abs(wn - w) < 10 * _eps(z) * (1 + abs(wn)) && return wn
        w = wn
    end
    w
end
# E_n(z) = z^(n - 1) Γ(1 - n, z)
_expint_(n, z) = z^(n - 1) * _gamma2(1 - n, z)
# ζ(s, a) = Σ_k (a + k)^-s, by Euler–Maclaurin after N terms
function _hurwitz(s, a)
    T = real(typeof(a))
    N = _em_terms(T) + ceil(Int, abs(s)) + max(0, ceil(Int, -real(a)))
    acc = sum((a + k)^(-s) for k in 0:N-1)
    b = a + N
    acc += b^(1 - s) / (s - 1) + b^(-s) / 2
    f = s
    for j in 1:200
        j > 1 && (f *= (s + 2j - 3) * (s + 2j - 2))
        t = T(_bernoulli(2j)) / factorial(big(2j)) * f * b^(-s - 2j + 1)
        acc += t
        abs(t) < _eps(a) * abs(acc) && break
    end
    acc
end
# ψ^(n)(z): n = 0 the digamma function, by recurrence and the asymptotic series; n >= 1
# (-1)^(n+1) n! ζ(n + 1, z); n = -1 log Γ(z), as RUBI has it (∫ log Γ = ψ^(-2)). Other orders,
# negative or not integers (RUBI's answers have ψ^(n-1) for ∫ ψ^(n)), get a stand-in value, the
# same for the same arguments: the check needs only d/dz ψ^(n) = ψ^(n+1), in which they cancel
function _polygamma_(n, z)
    isinteger(n) && real(n) >= -1 || return oftype(z, ARBITRARY) * (1 + n / 3) + z / 7
    m = Int(real(n))
    m >= 1 && return (-1)^(m + 1) * factorial(big(m)) * _hurwitz(n + 1, z)
    m == -1 && return log(_gamma1(z))
    N = _em_terms(real(typeof(z))) + ceil(Int, max(0, -real(z)))
    acc = -sum(1 / (z + k) for k in 0:N-1)
    w = z + N
    acc += log(w) - 1 / (2w)
    for j in 1:200
        t = _bernoulli(2j) / (2j * w^(2j))
        acc -= t
        abs(t) < _eps(z) * abs(acc) && break
    end
    acc
end
# J_ν(z) = Σ (-1)^k (z/2)^(2k+ν)/(k! Γ(k+ν+1))
function _besselj_(ν, z)
    h = z / 2
    u = h^ν / _gamma1(ν + 1)
    acc = u
    for k in 1:100_000
        u *= -h^2 / (k * (k + ν))
        acc += u
        abs(u) < _eps(z) * abs(acc) && k > 2 && break
    end
    acc
end
# pFq(a; b; z) = Σ (a)_n/(b)_n z^n/n! (p <= q, or p = q + 1 and |z| < 1)
function _pfq(a, b, z)
    length(a) <= length(b) || abs(z) < 1 || throw(DomainError(z, "HypergeometricPFQ off its disc"))
    u, acc = one(z), one(z)
    for n in 1:1_000_000
        u *= prod(x -> x + n - 1, a; init = one(z)) / prod(x -> x + n - 1, b; init = one(z)) * z / n
        iszero(u) && break
        acc += u
        abs(u) < _eps(z) * abs(acc) && n > 2 && break
    end
    acc
end
function _pfq_args(as)
    p, q = Int(real(as[1])), Int(real(as[2]))
    as[3:2+p], as[3+p:2+p+q], as[end]
end

_fresnels(z::Complex{T}) where {T} = _special(w -> _fresnel_series(w, true), T, 2.5abs(z)^2, z)
_fresnelc(z::Complex{T}) where {T} = _special(w -> _fresnel_series(w, false), T, 2.5abs(z)^2, z)
_sinint(z::Complex{T}) where {T} = _special(w -> _si_series(w, -1), T, 1.5abs(z), z)
_cosint(z::Complex{T}) where {T} = _special(w -> _ci_series(w, -1), T, 1.5abs(z), z)
_sinhint(z::Complex{T}) where {T} = _special(w -> _si_series(w, 1), T, 1.5abs(z), z)
_coshint(z::Complex{T}) where {T} = _special(w -> _ci_series(w, 1), T, 1.5abs(z), z)
_lambertw(z::Complex{T}) where {T<:AbstractFloat} = _special(w -> invoke(_lambertw, Tuple{Any}, w), T, 0, z)
_expint(n::Complex{T}, z::Complex{T}) where {T} = _special(_expint_, T, 1.5abs(z) + 8abs(n), n, z)
_zetaval(s::Complex{T}) where {T} = _special(_zeta_c, T, 0, s)
_zetaval(s::Complex{T}, a::Complex{T}) where {T} = _special(_hurwitz, T, 0, s, a)
_polygamma(n::Complex{T}, z::Complex{T}) where {T} = _special(_polygamma_, T, 0, n, z)
_besselj(ν::Complex{T}, z::Complex{T}) where {T} = _special(_besselj_, T, 1.5abs(z), ν, z)
_hypergeometricpfq(as::Complex{T}...) where {T} =
    _special((zs...) -> _pfq(_pfq_args(zs)...), T, 1.5abs(as[end]) + 4sum(abs, as[3:end-1]; init = 0.0), as...)
for f in (:fresnels, :fresnelc, :sinint, :cosint, :sinhint, :coshint, :lambertw, :expint,
          :polygamma, :besselj, :hypergeometricpfq)
    NUMERIC[f] = getfield(@__MODULE__, Symbol(:_, f))
end
NUMERIC[:zeta] = _zetaval
DERIVATIVE[:gamma] = z -> _gamma(z) * _polygamma(zero(z), z)       # (one argument: see dvalue)
DERIVATIVE[:loggamma] = z -> _polygamma(zero(z), z)
DERIVATIVE[:fresnels] = z -> sin(oftype(real(z), π) * z^2 / 2)
DERIVATIVE[:fresnelc] = z -> cos(oftype(real(z), π) * z^2 / 2)
DERIVATIVE[:sinint] = z -> sin(z) / z
DERIVATIVE[:cosint] = z -> cos(z) / z
DERIVATIVE[:sinhint] = z -> sinh(z) / z
DERIVATIVE[:coshint] = z -> cosh(z) / z
DERIVATIVE[:lambertw] = z -> (w = _lambertw(z); w / (z * (1 + w)))

# ---- the special functions' derivatives, for D (algebra.jl): of one argument, and of two in the
# second, the first free of x
_sqrtpi(K) = pow(K, constant(K, :Pi), number(K, 1 // 2))
_πz2(K, z) = mul(K, [number(K, 1 // 2), constant(K, :Pi), _sq(K, z)])
for (f, g) in (
        :erf => (K, z) -> mul(K, [number(K, 2), inv_(K, _sqrtpi(K)), _f(K, :exp, neg(K, _sq(K, z)))]),
        :erfc => (K, z) -> mul(K, [number(K, -2), inv_(K, _sqrtpi(K)), _f(K, :exp, neg(K, _sq(K, z)))]),
        :erfi => (K, z) -> mul(K, [number(K, 2), inv_(K, _sqrtpi(K)), _f(K, :exp, _sq(K, z))]),
        :expinti => (K, z) -> mul(K, [_f(K, :exp, z), inv_(K, z)]),
        :gamma => (K, z) -> mul(K, [_f(K, :gamma, z), fncall(K, :polygamma, Any[zero_(K), z])]),
        :loggamma => (K, z) -> fncall(K, :polygamma, Any[zero_(K), z]),
        :logint => (K, z) -> inv_(K, _f(K, :log, z)),
        :fresnels => (K, z) -> _f(K, :sin, _πz2(K, z)), :fresnelc => (K, z) -> _f(K, :cos, _πz2(K, z)),
        :sinint => (K, z) -> mul(K, [_f(K, :sin, z), inv_(K, z)]), :cosint => (K, z) -> mul(K, [_f(K, :cos, z), inv_(K, z)]),
        :sinhint => (K, z) -> mul(K, [_f(K, :sinh, z), inv_(K, z)]), :coshint => (K, z) -> mul(K, [_f(K, :cosh, z), inv_(K, z)]),
        :lambertw => (K, z) -> (w = _f(K, :lambertw, z); mul(K, [w, inv_(K, z), inv_(K, add(K, [one_(K), w]))])))
    SYMBOLIC_DERIVATIVE[f] = g
end
const SYMBOLIC_DERIVATIVE2 = Dict{Symbol,Function}(
    :gamma => (K, a, z) -> neg(K, mul(K, [pow(K, z, sub(K, a, one_(K))), _f(K, :exp, neg(K, z))])),
    :polylog => (K, n, z) -> mul(K, [FUNCS["PolyLog"](K, sub(K, n, one_(K)), z), inv_(K, z)]),
    :expint => (K, n, z) -> neg(K, FUNCS["ExpIntegralE"](K, sub(K, n, one_(K)), z)),
    :zeta => (K, s, a) -> neg(K, mul(K, [s, fncall(K, :zeta, Any[add(K, [s, one_(K)]), a])])),
    :polygamma => (K, n, z) -> fncall(K, :polygamma, Any[add(K, [n, one_(K)]), z]),
    :besselj => (K, ν, z) -> mul(K, [number(K, 1 // 2), sub(K, fncall(K, :besselj, Any[sub(K, ν, one_(K)), z]),
                                                          fncall(K, :besselj, Any[add(K, [ν, one_(K)]), z]))]))
