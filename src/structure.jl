# RUBI's structural predicates on binomials, trinomials and their generalized forms, which
# 1.4.2 (algebraic function normalization) uses, after SymJOSR's (structure.jl).
#
# The *MatchQ predicates are syntactic in RUBI (MatchQ on the expression as it stands), so
# here they read the kernel's form of u: a sum of monomials c x^k. When u is not written
# that way, 1.4.2 rewrites u^p as ExpandToSum[u, x]^p.

_eqk(K, u, v) = isazero(K, sub(K, u, v))

# u = c x^k with c free of x: (c, k), or nothing. (x alone: (1, 1); free of x: (u, 0).)
function monomial(K, u, x)
    isfree(u, x) && return (u, zero_(K))
    isequal(u, x) && return (one_(K), one_(K))
    if ispow(u)
        b, e = base_exp(K, u)
        return isequal(b, x) && isfree(e, x) ? (one_(K), e) : nothing
    end
    isprod(u) || return nothing
    c, w = free_factors(K, u, x), nonfree_factors(K, u, x)
    isprod(w) && return nothing                       # two factors with x: not c x^k
    m = monomial(K, w, x)
    m === nothing ? nothing : (mul(K, [c, m[1]]), m[2])
end

# the terms of u as monomials in x, [(k, c)] with distinct k, or nothing when one is not
function monomials(K, u, x)
    out = Tuple{Any,Any}[]
    for t in terms(K, u)
        m = monomial(K, t, x)
        m === nothing && return nothing
        c, k = m
        i = findfirst(p -> _eqk(K, p[1], k), out)
        i === nothing ? push!(out, (k, c)) : (out[i] = (out[i][1], add(K, [out[i][2], c])))
    end
    out
end
_nonzero_ks(K, ms) = [k for (k, _) in ms if !isazero(K, k)]
_coef_of(K, ms, k) = (i = findfirst(p -> _eqk(K, p[1], k), ms); i === nothing ? zero_(K) : ms[i][2])

# QuadraticMatchQ[u, x]: a. + b. x + c. x^2 with c. x^2 present
function quadratic_match(K, u, x)
    ms = monomials(K, u, x)
    ms === nothing && return false
    ks = [k for (k, _) in ms]
    any(k -> _eqk(K, k, number(K, 2)), ks) && all(k -> isintnum(k) && 0 <= numval(k) <= 2, ks)
end
@osrfunc QuadraticMatchQ(K, u, x) = _all(v -> quadratic_match(K, v, x), u)

# BinomialParts[u, x]: (a, b, n) with u = a + b x^n, n ≠ 0, a and b free of x; or nothing
function binomial_parts(K, u, x)
    isfree(u, x) && return nothing
    ms = monomials(K, u, x)
    ms === nothing && return nothing
    ks = _nonzero_ks(K, ms)
    length(ks) == 1 || return nothing
    (_coef_of(K, ms, zero_(K)), _coef_of(K, ms, ks[1]), ks[1])
end
@osrfunc BinomialQ(K, u, x, n = nothing) = _all(u) do v
    p = binomial_parts(K, v, x)
    p !== nothing && (n === nothing || _eqk(K, p[3], n))
end
@osrfunc BinomialMatchQ(K, u, x) = _all(u) do v
    ms = monomials(K, v, x)
    ms !== nothing && length(_nonzero_ks(K, ms)) == 1
end
@osrfunc BinomialDegree(K, u, x) = (p = binomial_parts(K, u, x);
    p === nothing ? throw(OSRError("BinomialDegree")) : p[3])

# TrinomialParts[u, x]: (a, b, c, n) with u = a + b x^n + c x^(2n), or nothing
function trinomial_parts(K, u, x)
    if polyq(K, u, x)
        cs = polycoeffs(K, u, x)
        L = length(cs)
        (L < 3 || iseven(L) || isazero(K, cs[(L+1)÷2])) && return nothing
        all(i -> i in (1, (L + 1) ÷ 2, L) || isazero(K, cs[i]), 1:L) || return nothing
        return (cs[1], cs[(L+1)÷2], cs[L], number(K, (L - 1) ÷ 2))
    end
    if ispow(u)
        b, e = base_exp(K, u)
        isintnum(e) && numval(e) == 2 || return nothing
        p = binomial_parts(K, b, x)
        (p === nothing || isazero(K, p[1])) && return nothing
        a, c, n = p
        return (mul(K, [a, a]), mul(K, [number(K, 2), a, c]), mul(K, [c, c]), n)
    end
    if isprod(u)
        c = free_factors(K, u, x)
        if !isonenum(c)
            t = trinomial_parts(K, nonfree_factors(K, u, x), x)
            return t === nothing ? nothing : (mul(K, [c, t[1]]), mul(K, [c, t[2]]), mul(K, [c, t[3]]), t[4])
        end
        fs = factors(K, u)
        length(fs) == 2 || return nothing
        p, q = binomial_parts(K, fs[1], x), binomial_parts(K, fs[2], x)
        (p === nothing || q === nothing) && return nothing
        (a, b, m), (c2, d, n) = p, q
        mid = add(K, [mul(K, [a, d]), mul(K, [b, c2])])
        (_eqk(K, m, n) && !isazero(K, mid)) || return nothing
        return (mul(K, [a, c2]), mid, mul(K, [b, d]), m)
    end
    if issum(u)
        ts = terms(K, u)
        f = add(K, [t for t in ts if isfree(t, x)])
        if !isazero(K, f)
            t = trinomial_parts(K, add(K, [t for t in ts if !isfree(t, x)]), x)
            return t === nothing ? nothing : (add(K, [f, t[1]]), t[2], t[3], t[4])
        end
        ms = monomials(K, u, x)
        ms === nothing && return nothing
        ks = _nonzero_ks(K, ms)
        length(ks) == 2 || return nothing
        two(k) = mul(K, [number(K, 2), k])
        n, j = _eqk(K, ks[2], two(ks[1])) ? (ks[1], ks[2]) : _eqk(K, ks[1], two(ks[2])) ? (ks[2], ks[1]) : (nothing, nothing)
        n === nothing && return nothing
        return (_coef_of(K, ms, zero_(K)), _coef_of(K, ms, n), _coef_of(K, ms, j), n)
    end
    nothing
end
@osrfunc TrinomialQ(K, u, x) = _all(u) do v
    trinomial_parts(K, v, x) !== nothing && !polyq(K, v, x, number(K, 2)) &&
        !(ispow(v) && (be = base_exp(K, v); isintnum(be[2]) && numval(be[2]) == 2 && binomial_parts(K, be[1], x) !== nothing))
end
# TrinomialMatchQ[u, x]: a. + b. x^n. + c. x^j. with j = 2 n (syntactic)
@osrfunc TrinomialMatchQ(K, u, x) = _all(u) do v
    ms = monomials(K, v, x)
    ms === nothing && return false
    ks = _nonzero_ks(K, ms)
    two(k) = mul(K, [number(K, 2), k])
    length(ks) == 2 && (_eqk(K, ks[2], two(ks[1])) || _eqk(K, ks[1], two(ks[2])))
end

# the product of u's factors but the i-th
_others(K, fs, i) = mul(K, [g for (j, g) in enumerate(fs) if j != i])

# GeneralizedBinomialParts[u, x]: (a, b, n, q) with u = a x^q + b x^n, n - q > 0 (every term
# has a power of x, unlike a binomial)
function gen_binomial_parts(K, u, x)
    ms = monomials(K, u, x)
    if ms !== nothing && length(ms) == 2 && !any(p -> isazero(K, p[1]), ms)
        (q, a), (n, b) = ms
        posq(K, sub(K, n, q)) || ((q, a, n, b) = (n, b, q, a))
        posq(K, sub(K, n, q)) && return (a, b, n, q)
    end
    if isprod(u)
        c = free_factors(K, u, x)
        if !isonenum(c)
            t = gen_binomial_parts(K, nonfree_factors(K, u, x), x)
            return t === nothing ? nothing : (mul(K, [c, t[1]]), mul(K, [c, t[2]]), t[3], t[4])
        end
        fs = factors(K, u)
        for (i, f) in enumerate(fs)
            m = monomial(K, f, x)
            (m === nothing || !isonenum(m[1])) && continue
            rest = _others(K, fs, i)
            t = gen_binomial_parts(K, rest, x)
            if t !== nothing
                n, q = add(K, [m[2], t[3]]), add(K, [m[2], t[4]])
                isazero(K, n) || isazero(K, q) || return (t[1], t[2], n, q)
            end
            p = binomial_parts(K, rest, x)
            if p !== nothing
                n = add(K, [m[2], p[3]])
                isazero(K, n) || return (p[1], p[2], n, m[2])
            end
        end
    end
    nothing
end
@osrfunc GeneralizedBinomialQ(K, u, x) = _all(v -> gen_binomial_parts(K, v, x) !== nothing, u)
@osrfunc GeneralizedBinomialMatchQ(K, u, x) = _all(u) do v
    ms = monomials(K, v, x)
    ms !== nothing && length(ms) == 2 && !any(p -> isazero(K, p[1]), ms)
end

# GeneralizedTrinomialParts[u, x]: (a, b, c, n, q) with u = a x^q + b x^n + c x^(2n - q)
function _gen_trinomial_ks(K, ms)
    ks = [k for (k, _) in ms]
    for q in ks, n in ks, r in ks
        (q === n || n === r || q === r) && continue
        _eqk(K, r, sub(K, mul(K, [number(K, 2), n]), q)) && posq(K, sub(K, n, q)) && return (q, n, r)
    end
    nothing
end
function gen_trinomial_parts(K, u, x)
    ms = monomials(K, u, x)
    # a polynomial not written as a sum of monomials, such as 1 - (1 - x^2)^3: RUBI reads its
    # exponents from the expanded form (GeneralizedTrinomialMatchQ stays literal, so 1.4.2
    # #26 then rewrites u^p as ExpandToSum[u, x]^p)
    ms === nothing && !isprod(u) && polyq(K, u, x) && (ms = monomials(K, expand(K, u), x))
    if ms !== nothing && length(ms) == 3 && !any(p -> isazero(K, p[1]), ms)
        qnr = _gen_trinomial_ks(K, ms)
        if qnr !== nothing
            q, n, r = qnr
            return (_coef_of(K, ms, q), _coef_of(K, ms, n), _coef_of(K, ms, r), n, q)
        end
    end
    if isprod(u)
        c = free_factors(K, u, x)
        if !isonenum(c)
            t = gen_trinomial_parts(K, nonfree_factors(K, u, x), x)
            return t === nothing ? nothing : (mul(K, [c, t[1]]), mul(K, [c, t[2]]), mul(K, [c, t[3]]), t[4], t[5])
        end
        fs = factors(K, u)
        for (i, f) in enumerate(fs)
            m = monomial(K, f, x)
            (m === nothing || !isonenum(m[1])) && continue
            rest = _others(K, fs, i)
            t = gen_trinomial_parts(K, rest, x)
            if t !== nothing
                n, q = add(K, [m[2], t[4]]), add(K, [m[2], t[5]])
                isazero(K, n) || isazero(K, q) || return (t[1], t[2], t[3], n, q)
            end
            p = trinomial_parts(K, rest, x)
            if p !== nothing
                n = add(K, [m[2], p[4]])
                isazero(K, n) || return (p[1], p[2], p[3], n, m[2])
            end
        end
    end
    nothing
end
@osrfunc GeneralizedTrinomialQ(K, u, x) = _all(v -> gen_trinomial_parts(K, v, x) !== nothing, u)
@osrfunc GeneralizedTrinomialMatchQ(K, u, x) = _all(u) do v
    ms = monomials(K, v, x)
    ms !== nothing && length(ms) == 3 && !any(p -> isazero(K, p[1]), ms) && _gen_trinomial_ks(K, ms) !== nothing
end
@osrfunc GeneralizedTrinomialDegree(K, u, x) = (t = gen_trinomial_parts(K, u, x);
    t === nothing ? throw(OSRError("GeneralizedTrinomialDegree")) : sub(K, t[4], t[5]))

# ExpandToSum[u, x]: a polynomial in x with its coefficients simplified; anything else expanded,
# with like powers of x collected (a x^n + b x^n = (a + b) x^n), as 1.4.2 needs to rewrite
# (a + b x^3)/x^2 as a x^-2 + b x; u expanded when its terms are not all monomials
function expand_to_sum(K, u, x)
    polyq(K, u, x) && return simp(K, u, x)
    v = expand(K, u)
    ms = monomials(K, v, x)
    ms === nothing && return v
    add(K, [mul(K, [c, pow(K, x, k)]) for (k, c) in ms if !isazero(K, c)])
end
