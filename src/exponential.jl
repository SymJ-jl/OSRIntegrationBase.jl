# What RUBI's exponential rules (2.1–2.3) use, after SymJOSR's (structure.jl, utilities.jl,
# predicates.jl): FunctionOfExponentialQ, FunctionOfExponential and
# FunctionOfExponentialFunction (2.3 #103's substitution v = F^(b x)); PowerOfLinearQ,
# PowerOfLinearMatchQ and NormalizePowerOfLinear; ExpandLinearProduct; Exponent;
# FullSimplify; PowerQ.

# log B, with log E = 1 and log b^k = k log b for an integer b^k (so that 4^x and 2^-x are
# powers of one exponential: 2.3 #479)
function _log(K, B)
    isequal(B, constant(K, :E)) && return one_(K)
    if isintnum(B) && numval(B) > 1
        n = BigInt(numval(B))
        for k in 6:-1:2
            r = round(BigInt, Float64(n)^(1 / k))
            for b in r-1:r+1
                b > 1 && b^k == n && return mul(K, [number(K, k), _log(K, number(K, b))])
            end
        end
    end
    fncall(K, :log, [B])
end

# ---- functions of exponentials. u is a function of F^v, v linear in x, when x is only in
# exponentials F^(a + b x) whose exponents are rational multiples of one another; then v =
# F^(b x/D) for one of them, and each exponential is a constant times a power of v. (Not
# through hyperbolic functions, as SymJOSR's also does.)

# the exponentials of u, (base, exponent) pairs; false when x is elsewhere. flag: there is one
function _foe_collect!(acc, K, u, x, flag)
    has(u, x) || return true
    isequal(u, x) && return false
    if isfn(u)
        fnname(u) === :exp && return _foe_power!(acc, K, constant(K, :E), fnargs(u)[1], x, flag)
        return all(a -> _foe_collect!(acc, K, a, x, flag), fnargs(u))
    elseif ispow(u)
        b, e = base_exp(K, u)
        has(b, x) || return _foe_power!(acc, K, b, e, x, flag)
        has(e, x) && return false
        return _foe_collect!(acc, K, b, x, flag)
    elseif isprod(u)
        for (b, e) in factorpairs(u)
            if !has(b, x) && has(e, x)
                _foe_power!(acc, K, b, e, x, flag) || return false
            else
                has(e, x) && return false
                _foe_collect!(acc, K, b, x, flag) || return false
            end
        end
        return true
    elseif issum(u)
        return all(t -> _foe_collect!(acc, K, t, x, flag), terms(K, u))
    end
    false
end
# B^e, B free of x: a sum e as a product of powers, and into an exponent that is not linear
# (E^(x + E^x) is E^x E^(E^x), a function of E^x)
function _foe_power!(acc, K, B, e, x, flag)
    for t in (linearq(K, e, x) || !issum(e) ? [e] : terms(K, e))
        has(t, x) || continue
        if linearq(K, t, x)
            flag[] = true
            push!(acc, (B, t))
        else
            _foe_collect!(acc, K, t, x, flag) || return false
        end
    end
    true
end
# (base, v's exponent, D), or nothing
function _foe(K, u, x)
    acc, flag = Tuple{Any,Any}[], Ref(false)
    _foe_collect!(acc, K, u, x, flag) || return nothing
    (flag[] && !isempty(acc)) || return nothing
    B0, w0 = acc[1]
    e1 = coefficient(K, w0, x)
    unit = mul(K, [_log(K, B0), e1])
    D = 1
    for (B, w) in acc
        r = cancel(K, mul(K, [_log(K, B), coefficient(K, w, x), inv_(K, unit)]))
        isexactnum(r) || return nothing
        D = lcm(D, Int(denominator(numval(r))))
    end
    (B0, mul(K, [e1, x, number(K, 1 // D)]), D)
end
@osrfunc FunctionOfExponentialQ(K, u, x) = _foe(K, u, x) !== nothing
@osrfunc function FunctionOfExponential(K, u, x)
    s = _foe(K, u, x)
    s === nothing && throw(OSRError("FunctionOfExponential"))
    pow(K, s[1], s[2])
end
# u with each exponential a constant times a power of x (standing for v)
function _foe_replace(K, u, x, unit)
    has(u, x) || return u
    pw1(B, e) = mul(K, [pow(K, B, coefficient(K, e, x, zero_(K))),
        pow(K, x, cancel(K, mul(K, [_log(K, B), coefficient(K, e, x), inv_(K, unit)])))])
    pw(B, e) = linearq(K, e, x) ? pw1(B, e) :
        mul(K, Any[linearq(K, t, x) ? pw1(B, t) : pow(K, B, _foe_replace(K, t, x, unit)) for t in terms(K, e)])
    isfn(u) && fnname(u) === :exp && return pw(constant(K, :E), fnargs(u)[1])
    if ispow(u)
        b, e = base_exp(K, u)
        has(b, x) || return pw(b, e)
    end
    if isprod(u)
        return mul(K, Any[number(K, coef(u));
            [(!has(b, x) && has(e, x)) ? pw(b, e) : pow(K, _foe_replace(K, b, x, unit), e) for (b, e) in factorpairs(u)]])
    end
    _map_parts(K, a -> _foe_replace(K, a, x, unit), u)
end
@osrfunc function FunctionOfExponentialFunction(K, u, x)
    s = _foe(K, u, x)
    s === nothing && throw(OSRError("FunctionOfExponentialFunction"))
    unit = mul(K, [_log(K, s[1]), coefficient(K, s[2], x)])
    simplify_integrand(K, _foe_replace(K, u, x, unit), x)
end

# ---- powers of linear functions (2.1 #11, #14; 2.3 #4, #5, #30, #107): v = g l^n with l
# linear in x, written out or not

# (g, l, n), n >= 2, or nothing
function _linear_power(K, v, x)
    has(v, x) || return nothing
    fs = filter(f -> has(f, x), factors(K, v))
    if length(fs) == 1 && ispow(fs[1])
        b, e = base_exp(K, fs[1])
        linearq(K, b, x) && isintnum(e) && numval(e) >= 2 &&
            return (mul(K, [v, pow(K, fs[1], number(K, -1))]), b, e)
    end
    cs = polycoeffs(K, v, x)
    (cs === nothing || length(cs) < 3) && return nothing
    n = length(cs) - 1
    # (a + b x)^n has 2 n c[n] c[n-2] = (n - 1) c[n-1]^2: most polynomials stop here
    isazero(K, sub(K, mul(K, [number(K, 2n), cs[n+1], cs[n-1]]), mul(K, [number(K, n - 1), pow(K, cs[n], number(K, 2))]))) || return nothing
    l = add(K, [x, mul(K, [cs[n], inv_(K, mul(K, [number(K, n), cs[n+1]]))])])
    isazero(K, sub(K, v, mul(K, [cs[n+1], pow(K, l, number(K, n))]))) || return nothing
    (cs[n+1], l, number(K, n))
end
@osrfunc PowerOfLinearQ(K, v, x) = linearq(K, v, x) || _linear_power(K, v, x) !== nothing
@osrfunc function NormalizePowerOfLinear(K, v, x)
    p = _linear_power(K, v, x)
    p === nothing ? v : mul(K, [p[1], pow(K, p[2], p[3])])
end
# already (a + b x)^m, up to a constant factor
@osrfunc function PowerOfLinearMatchQ(K, v, x)
    fs = filter(f -> has(f, x), factors(K, v))
    length(fs) == 1 || return false
    t = only(fs)
    linearq(K, t, x) || (ispow(t) && linearq(K, base_exp(K, t)[1], x) && !has(base_exp(K, t)[2], x))
end
@osrfunc PowerQ(K, u) = ispow(u)

# ExpandLinearProduct[v, u, a, b, x], u a polynomial: v u as Σ v p_k (a + b x)^k, p_k the
# coefficients of u in powers of a + b x (2.3 #29)
@osrfunc function ExpandLinearProduct(K, v, u, a, b, x)
    (polyq(K, u, x) && !has(a, x) && !has(b, x) && !isazero(K, b)) || return mul(K, [v, u])
    y = symbol(K, :𝓎)
    ps = polycoeffs(K, expand(K, subst(K, u, x, mul(K, [sub(K, y, a), inv_(K, b)]))), y)
    (ps === nothing || any(p -> has(p, y) || has(p, x), ps)) && return mul(K, [v, u])
    l = add(K, [a, mul(K, [b, x])])
    add(K, Any[mul(K, [v, simplify(K, p), pow(K, l, number(K, k - 1))]) for (k, p) in enumerate(ps) if !isazero(K, p)])
end

# Exponent[u, x]: the highest power of x in u, a polynomial or a sum of terms c x^k
function _exponent_in(K, t, x)
    has(t, x) || return 0
    isequal(t, x) && return 1
    if ispow(t)
        b, e = base_exp(K, t)
        isequal(b, x) && isexactnum(e) && return numval(e)
        return nothing
    end
    isprod(t) || return nothing
    k = 0
    for (b, e) in factorpairs(t)
        has(b, x) || has(e, x) || continue
        (isequal(b, x) && isexactnum(e)) || return nothing
        k += numval(e)
    end
    k
end
@osrfunc function Exponent(K, u, x)
    cs = polycoeffs(K, u, x)
    cs === nothing || return number(K, length(cs) - 1)
    ks = [_exponent_in(K, t, x) for t in terms(K, expand(K, u))]
    any(isnothing, ks) && throw(OSRError("Exponent"))
    number(K, maximum(ks))
end

# FullSimplify: Simplify's, with the log of an integer power a multiple of its base's (log 4 is
# 2 log 2, so that 2.3 #95's log 4/log 2 is 2: #477)
_log_powers(K, u) = isfn(u) && fnname(u) === :log && isintnum(fnargs(u)[1]) ? _log(K, fnargs(u)[1]) :
    _map_parts(K, a -> _log_powers(K, a), u)
@osrfunc FullSimplify(K, u) = simplify(K, _log_powers(K, u))
