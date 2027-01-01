# RationalFunctionExpand and RationalFunctionQ (IntegrationUtilityFunctions.m), after
# SymJOSR's (structure.jl, utilities.jl). SymJOSR puts rational functions in partial
# fractions with SymJ's apart, which factors; here they are split over the factors the
# denominator already has (1/(x (a + b (c + d x)^3)): over x and a + b (c + d x)^3), which
# needs no factoring, with coefficients that are rational functions of the other symbols.

# ---- polynomials as coefficient vectors, lowest degree first, each coefficient cancelled

_c(K, u) = cancel(K, u)
_deg(K, p) = (p = _trim(K, copy(p)); length(p) == 1 && isazero(K, p[1]) ? -1 : length(p) - 1)
_polyadd(K, p, q) = _trim(K, [_c(K, add(K, [get(p, i, zero_(K)), get(q, i, zero_(K))])) for i in 1:max(length(p), length(q))])
_polyneg(K, p) = [neg(K, c) for c in p]
_pmul(K, p, q) = _trim(K, [_c(K, c) for c in _polymul(K, p, q)])
_polyscale(K, p, c) = _trim(K, [_c(K, mul(K, [a, c])) for a in p])
# quotient and remainder of p by q (q not zero)
function _pdivrem(K, p, q)
    r, dq = copy(p), _deg(K, q)
    lead = inv_(K, q[dq+1])
    dr = _deg(K, r)
    dr < dq && return Any[zero_(K)], r
    quo = Any[zero_(K) for _ in 0:dr-dq]
    for i in dr:-1:dq
        check_deadline()
        c = _c(K, mul(K, [r[i+1], lead]))
        quo[i-dq+1] = c
        isazero(K, c) && continue
        for j in 0:dq
            r[i-dq+j+1] = _c(K, sub(K, r[i-dq+j+1], mul(K, [c, q[j+1]])))
        end
    end
    _trim(K, quo), _trim(K, r[1:max(dq, 1)])
end
# s with s p = 1 mod q, for p and q coprime; nothing when they aren't (or it can't be told)
function _pinvmod(K, p, q)
    r0, r1 = _pdivrem(K, p, q)[2], q
    s0, s1 = Any[one_(K)], Any[zero_(K)]
    while _deg(K, r1) >= 0
        quo, r = _pdivrem(K, r0, r1)
        r0, r1 = r1, r
        s0, s1 = s1, _polyadd(K, s0, _polyneg(K, _pmul(K, quo, s1)))
    end
    _deg(K, r0) == 0 || return nothing                     # gcd not a constant
    _pdivrem(K, _polyscale(K, s0, inv_(K, r0[1])), q)[2]
end

# ---- partial fractions over given factors

# N/(c ∏ f_i^k_i) for the polynomial N (coefficients), c free of x and the polynomials f_i
# (coefficients) pairwise coprime: the polynomial part and, for each i and j = 1..k_i, the
# numerator of 1/f_i^j (degree less than f_i's); nothing if a pair is not coprime
function _apart_given(K, N, c, fs)
    D = Any[one_(K)]
    for (f, k) in fs, _ in 1:k
        D = _pmul(K, D, f)
    end
    Q, R = _pdivrem(K, N, D)
    parts = Tuple{Any,Int,Any}[]                           # (f, j, numerator)
    for (i, (f, k)) in enumerate(fs)
        P = Any[one_(K)]
        for _ in 1:k; P = _pmul(K, P, f); end
        O = Any[one_(K)]
        for (i2, (f2, k2)) in enumerate(fs), _ in 1:k2
            i2 == i || (O = _pmul(K, O, f2))
        end
        s = _pinvmod(K, O, P)
        s === nothing && return nothing
        A = _pdivrem(K, _pmul(K, R, s), P)[2]             # R/(O P) = A/P + ...
        # A in powers of f: A = Σ b_j f^j, so A/f^k = Σ b_j/f^(k - j)
        for j in k:-1:1
            A, b = _pdivrem(K, A, f)
            _deg(K, b) >= 0 && push!(parts, (f, j, b))
        end
    end
    ic = inv_(K, c)
    _polyscale(K, Q, ic), [(f, j, _polyscale(K, b, ic)) for (f, j, b) in parts]
end

# u rational in x: a sum, product or power of polynomials in x, integer powers of those with x
function rational_in_x(K, u, x)
    has(u, x) || return true
    isequal(u, x) && return true
    issum(u) && return all(t -> rational_in_x(K, t, x), terms(K, u))
    if isprod(u) || ispow(u)
        for (b, e) in (isprod(u) ? factorpairs(u) : (base_exp(K, u),))
            has(b, x) || (has(e, x) ? (return false) : continue)
            (isintnum(e) && rational_in_x(K, b, x)) || return false
        end
        return true
    end
    false
end
@osrfunc RationalFunctionQ(K, u, x) = rational_in_x(K, u, x)

# u, rational in x, in partial fractions over its denominator's own factors; nothing when
# that gives no sum, or a factor is not a polynomial in x, or the factors aren't coprime. The
# sum is checked against u numerically.
function apart_given(K, u, x; maxdeg = 24, maxsize = 400)
    # (cancel on large coefficients runs GCDs that aren't interrupted: 1.3.1 #295's path through
    # 1.3.1 #4's cube roots, where this took gigabytes past the time limit)
    treesize(K, u, maxsize) > maxsize && return nothing
    # and only for coefficients that are rational functions of their symbols (powers of numbers
    # aside): with radicals of symbols in them, cancel's GCDs are the slow ones
    _rational_coefficients(K, u) || return nothing
    n, d = numer_denom(K, u)
    has(d, x) || return nothing
    N = polycoeffs(K, expand(K, n), x)
    (N === nothing || any(c -> has(c, x), N)) && return nothing
    c, fs = Any[one_(K)], Tuple{Any,Int}[]
    for (b, e) in (isprod(d) ? factorpairs(d) : (base_exp(K, d),))
        if !has(b, x)
            push!(c, pow(K, b, e))
            continue
        end
        (isintnum(e) && numval(e) > 0) || return nothing
        f = polycoeffs(K, expand(K, b), x)
        (f === nothing || any(a -> has(a, x), f) || length(f) < 2) && return nothing
        push!(fs, ([_c(K, a) for a in f], Int(numval(e))))
    end
    isprod(d) && push!(c, number(K, coef(d)))
    sum(((f, k),) -> (length(f) - 1) * k, fs) <= maxdeg || return nothing
    r = _apart_given(K, N, mul(K, c), fs)
    r === nothing && return nothing
    Q, parts = r
    ts = Any[]
    _deg(K, Q) >= 0 && append!(ts, terms_of(K, _poly(K, Q, x)))
    for (f, j, b) in parts
        push!(ts, mul(K, [_poly(K, b, x), pow(K, _poly(K, f, x), number(K, -j))]))
    end
    length(ts) >= 2 || return nothing
    v = add(K, ts)
    _same_values(K, u, v, x) ? v : nothing
end
terms_of(K, u) = issum(u) ? terms(K, u) : Any[u]
# u has a power with an exponent not an integer, or a function
function _has_radical(K, u)
    isnum(u) && return false
    isfn(u) && return true
    issum(u) && return any(t -> _has_radical(K, t), terms(K, u))
    if isprod(u) || ispow(u)
        return any(isprod(u) ? factorpairs(u) : (base_exp(K, u),)) do (b, e)
            !isintnum(e) || _has_radical(K, b)
        end
    end
    false
end
# u is a rational function of all its symbols: no functions, and no powers but integer ones,
# except of numbers
function _rational_coefficients(K, u)
    isnum(u) && return true
    isfn(u) && return false
    issum(u) && return all(t -> _rational_coefficients(K, t), terms(K, u))
    if isprod(u) || ispow(u)
        return all(isprod(u) ? factorpairs(u) : (base_exp(K, u),)) do (b, e)
            isnum(b) ? isnum(e) : (isintnum(e) && _rational_coefficients(K, b))
        end
    end
    true
end
# u and v agree at two generic points
function _same_values(K, u, v, x)
    names = push!(union!(leaves!(Set{Symbol}(), K, u), leaves!(Set{Symbol}(), K, v)), symname(x))
    all(1:2) do j
        p = _point(names, j)
        a, b = value(K, u, p, Float64), value(K, v, p, Float64)
        isfinite(a) && isfinite(b) && abs(a - b) <= 1e-8 * (1 + abs(a))
    end
end

# ---- RationalFunctionExpand

# N/(a + b x^n), n ≥ 2 and N of degree less than n, over the binomial's roots, as RUBI's
# ExpandBinomial (SymJOSR's _binomial_over_roots): with q = Rt[-a/b, n] the roots are r =
# (-1)^(2k/n) q, and the coefficient of 1/(x - r) is N(r)/(n b r^(n-1)) = -r N(r)/(n a). The
# terms, or nothing.
function _binomial_over_roots(K, v, x)
    nu, de = numer_denom(K, v)
    cs, cn = polycoeffs(K, expand(K, de), x), polycoeffs(K, expand(K, nu), x)
    (cs === nothing || cn === nothing || any(c -> has(c, x), vcat(cs, cn))) && return nothing
    n = length(cs) - 1
    (n >= 2 && length(cn) <= n && !isazero(K, cs[1]) && all(c -> isazero(K, c), cs[2:n])) || return nothing
    a, b = cs[1], cs[n+1]
    q = rt(K, neg(K, mul(K, [a, inv_(K, b)])), n)
    # r^j for the k-th root, with q^n = -a/b
    rpow(k, j) = mul(K, [pow(K, number(K, -1), number(K, mod(2k * j, 2n) // n)),
                         j >= n ? mul(K, [neg(K, a), inv_(K, b), pow(K, q, number(K, j - n))]) : pow(K, q, number(K, j))])
    map(1:n) do k
        c = add(K, Any[mul(K, [cn[j+1], rpow(k, j + 1)]) for j in 0:length(cn)-1])
        mul(K, [neg(K, c), inv_(K, mul(K, [number(K, n), a])), inv_(K, sub(K, x, rpow(k, 1)))])
    end
end
# the same times symbolic powers of linears, (e + f x)^p (p not a number: each (e + f x)^p/(x -
# r) has a rule, 1.3.1 #163-#172). The sum, or nothing.
function _split_binomial_by_power(K, u, x)
    fs = filter(f -> has(f, x), factors(K, u))
    ps = filter(f -> !rational_in_x(K, f, x), fs)
    isempty(ps) && return nothing
    all(ps) do f
        ispow(f) || return false
        b, e = base_exp(K, f)
        !has(e, x) && !isnum(e) && linearq(K, b, x)
    end || return nothing
    rest = mul(K, ps)
    ts = _binomial_over_roots(K, mul(K, [u, inv_(K, rest)]), x)
    ts === nothing ? nothing : add(K, [mul(K, [t, rest]) for t in ts])
end
# u's factors rational in x in partial fractions, each term times the others (RUBI's
# ExpandExpression: SmartApart of the rational factors); the sum, or nothing
function _expand_rational_factors(K, u, x)
    isprod(u) || return nothing
    fs = factors(K, u)
    r = mul(K, filter(f -> rational_in_x(K, f, x), fs))
    w = mul(K, filter(f -> !rational_in_x(K, f, x), fs))
    (has(r, x) && has(w, x)) || return nothing
    v = apart_given(K, r, x)
    v === nothing ? nothing : add(K, [mul(K, [t, w]) for t in terms(K, v)])
end
# RationalFunctionExpand[u, x]: u in partial fractions (its rational factors, each term times
# the rest), over a binomial's roots when the rest is a power of a linear function, or as
# ExpandIntegrand gives it; u itself when none gives a sum (9.3 #43, #46 ask for a sum)
@osrfunc function RationalFunctionExpand(K, u, x)
    if rational_in_x(K, u, x)
        v = apart_given(K, u, x)
        v === nothing || return v
    else
        v = _expand_rational_factors(K, u, x)
        v === nothing || return v
        v = _split_binomial_by_power(K, u, x)
        v === nothing || return v
    end
    v = try expand_integrand(K, u, x) catch err; err isa OSRError || rethrow(); u end
    issum(v) ? v : u
end

# u, rational in x, in partial fractions as apart_given, with each radical in its coefficients
# (a root or a function of the symbols, free of x) a new symbol: the partial fractions are an
# identity in that symbol, so also for its value. At most 3 radicals; nothing when it can't be
# done. (1.3.2 #2's factors of a + b x + c x^2 + b x^3 + a x^4 have sqrt(8a^2 + b^2 - 4a c).)
function apart_symbolic_radicals(K, u, x; maxrad = 3)
    rads = Tuple{Any,Int}[]                      # (b, q): b^(1/q), or (f, 0): f
    w = _rad_symbols(K, u, x, rads)
    (w === nothing || isempty(rads) || length(rads) > maxrad) && return nothing
    v = apart_given(K, w, x)
    v === nothing && return nothing
    for (i, (b, q)) in enumerate(rads)
        v = subst(K, v, _rad_symbol(K, i), q == 0 ? b : pow(K, b, number(K, 1 // q)))
    end
    _same_values(K, u, v, x) ? v : nothing
end
_rad_symbol(K, i) = symbol(K, Symbol("𝓇", i))
function _rad_index!(rads, key)
    i = findfirst(r -> isequal(r, key), rads)
    i === nothing ? (push!(rads, key); length(rads)) : i
end
# u with its radicals free of x as symbols (rads: what they stand for); nothing for a radical
# with x in it
function _rad_symbols(K, u, x, rads)
    isnum(u) && return u
    if isfn(u)
        has(u, x) && return nothing
        return _rad_symbol(K, _rad_index!(rads, (u, 0)))
    end
    s(w) = _rad_symbols(K, w, x, rads)
    if issum(u)
        ts = map(s, terms(K, u))
        return any(isnothing, ts) ? nothing : add(K, ts)
    end
    if isprod(u) || ispow(u)
        out = Any[isprod(u) ? number(K, coef(u)) : one_(K)]
        for (b, e) in (isprod(u) ? factorpairs(u) : (base_exp(K, u),))
            if isintnum(e)
                c = s(b)
                c === nothing && return nothing
                push!(out, pow(K, c, e))
            elseif isnum(e) && numval(e) isa Rational && !has(b, x)
                isnum(b) && (push!(out, pow(K, b, e)); continue)    # (a root of a number: as is)
                r = numval(e)
                σ = _rad_symbol(K, _rad_index!(rads, (b, Int(denominator(r)))))
                push!(out, pow(K, σ, number(K, numerator(r))))
            else
                return nothing
            end
        end
        return mul(K, out)
    end
    u
end
