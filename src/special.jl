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
function _zeta_c(w::Complex{T}) where {T}
    iszero(w) && return -one(w) / 2
    if real(w) < 1 // 2
        p = T(π)
        return 2^w * p^(w - 1) * sin(p * w / 2) * _gamma1(1 - w) * _zeta_c(1 - w)
    end
    N = 30 + ceil(Int, abs(w))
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
