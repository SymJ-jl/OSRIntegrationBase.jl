# NormalizeIntegrand (IntegrationUtilityFunctions.m, RUBI 4.16.1), after SymJOSR's
# (normalize.jl): u in the form RUBI's rules expect, for 9.3 #67,
# Int[u, x] := With[{v = NormalizeIntegrand[u, x]}, Int[v, x] /; UnsameQ[v, u]].
# It collects like powers of x (a x^n + b x^n is (a + b) x^n), takes the least power of x out
# of a sum of monomials (a x^2 + b x^3 is x^2 (a + b x)), merges powers of proportional linear
# factors, and simplifies sums that are not polynomials.

_productq(K, u) = isprod(u) && length(factors(K, u)) > 1
# x, or x^e with e free of x
_xpower(K, u, x) = isequal(u, x) || ispow(u) && ((b, e) = base_exp(K, u); isequal(b, x) && isfree(e, x))

# MonomialQ[u, x]: u is c x^k, c and k free of x, k not 0
_monomialq(K, u, x) = (m = monomial(K, u, x); m !== nothing && !isazero(K, m[2]))
# MinimumMonomialExponent[u, x], u a sum of monomials
function _min_monomial_exponent(K, u, x)
    es = [monomial(K, t, x)[2] for t in terms(K, u)]
    n = es[1]
    for e in es[2:end]
        posq(K, sub(K, n, e)) && (n = e)
    end
    n
end

# u expanded, with like powers of x collected (a x^n + b x^n = (a + b) x^n); u expanded when
# its terms are not all monomials
function _collect_powers(K, u, x)
    v = expand(K, u)
    ms = monomials(K, v, x)
    ms === nothing && return v
    add(K, [isazero(K, k) ? c : mul(K, [c, pow(K, x, k)]) for (k, c) in ms if !isazero(K, c)])
end
# BinomialMatchQ and TrinomialMatchQ are syntactic in Mathematica: each power of x in one term
# (a x^n + b x^n is a binomial, but does not match a. + b. x^n.)
_distinct_powers(K, u, x) = (ms = monomials(K, u, x); ms !== nothing && length(ms) == length(terms(K, u)))

# TogetherSimplify[u]. Mathematica's Simplify also tries the factored form, and keeps it when
# it is no larger; so does this, for a kernel with a factor of its own, on small sums
function _together_simplify(K, u)
    v = cancel(K, simplify(K, cancel(K, u)))
    (issum(v) && leafcount(K, v) <= 40) || return v
    f = try factor(K, v) catch; v end
    leafcount(K, f) <= leafcount(K, v) ? f : v
end

# UnifySum[u, x]: the terms of the sum u whose ratio is free of x combined
function _unify_sum(K, u, x)
    ts = Any[]
    for t in reverse(terms(K, u))                # (UnifyTerms works from the last term)
        i = findfirst(s -> isfree(simplify(K, mul(K, [s, inv_(K, t)])), x), ts)
        if i === nothing
            pushfirst!(ts, t)
        else
            r = simplify(K, mul(K, [ts[i], inv_(K, t)]))
            ts[i] = mul(K, [add(K, [one_(K), r]), t])
        end
    end
    add(K, ts)
end

# MergeMonomials[u, x]: powers of proportional linear factors merged, (a + b x)^m (c + d x)^n
# = b^m/d^m (c + d x)^(m + n) for m an integer and b c = a d; a linear u cancelled
function _merge_monomials(K, u, x)
    if isprod(u)
        fs = factors(K, u)
        C(v, k) = coefficient(K, v, x, number(K, k))
        for i in eachindex(fs), j in eachindex(fs)
            i == j && continue
            (l1, m), (l2, n) = base_exp(K, fs[i]), base_exp(K, fs[j])
            (isintnum(m) && isfree(n, x) && has(l1, x) && has(l2, x)) || continue
            (linearq(K, l1, x) && linearq(K, l2, x)) || continue
            a, b, c, d = C(l1, 0), C(l1, 1), C(l2, 0), C(l2, 1)
            isazero(K, sub(K, mul(K, [b, c]), mul(K, [a, d]))) || continue
            rest = [fs[k] for k in eachindex(fs) if k != i && k != j]
            return mul(K, [rest; pow(K, mul(K, [b, inv_(K, d)]), m); pow(K, l2, add(K, [m, n]))])
        end
        return u
    end
    linearq(K, u, x) ? cancel(K, u) : u
end

# NormalizeIntegrandFactorBase[u, x]
function _nif_base(K, u, x)
    # x^m (a + b + ...): x^m distributed over the sum
    if isprod(u)
        fs = factors(K, u)
        if length(fs) == 2
            for (p, s) in ((fs[1], fs[2]), (fs[2], fs[1]))
                issum(s) && _xpower(K, p, x) &&
                    return _nif_base(K, add(K, [mul(K, [p, t]) for t in terms(K, s)]), x)
            end
        end
    end
    if FUNCS["BinomialQ"](K, u, x) || FUNCS["TrinomialQ"](K, u, x)
        return _distinct_powers(K, u, x) ? u : _collect_powers(K, u, x)
    end
    _productq(K, u) && return mul(K, [_nif(K, f, x) for f in factors(K, u)])
    if polyq(K, u, x) && (cs = polycoeffs(K, u, x); cs !== nothing && length(cs) <= 5)
        return _collect_powers(K, u, x)
    end
    if issum(u)
        v = _together_simplify(K, u)
        # MatchQ[v, x^m_. w_ /; FreeQ[m, x] && SumQ[w]]: v is a power of x times a sum
        fs = factors(K, v)
        xm = length(fs) == 2 && any(issum, fs) && any(f -> _xpower(K, f, x), fs)
        (issum(v) || xm || leafcount(K, v) > leafcount(K, u) + 2) && return _unify_sum(K, u, x)
        return _nif_base(K, v, x)
    end
    if ispow(u)
        b, e = base_exp(K, u)
        return pow(K, _nif(K, b, x), _nif(K, e, x))
    end
    isfn(u) ? fncall(K, fnname(u), [_nif(K, a, x) for a in fnargs(u)]) : u
end

# NormalizeIntegrandFactor[u, x]
function _nif(K, u, x)
    monos(b) = issum(b) && all(t -> _monomialq(K, t, x), terms(K, b))
    if ispow(u)
        b, e = base_exp(K, u)
        if isfree(e, x)
            bas = _nif_base(K, b, x)
            if isintnum(e) && monos(bas)
                m = _min_monomial_exponent(K, bas, x)
                xm = inv_(K, pow(K, x, m))
                return mul(K, [pow(K, x, mul(K, [m, e])),
                               pow(K, add(K, [simplify(K, mul(K, [t, xm])) for t in terms(K, bas)]), e)])
            end
            return pow(K, bas, e)
        end
        isfree(b, x) && return pow(K, b, _nif_base(K, e, x))
    end
    bas = _nif_base(K, u, x)
    if monos(bas)
        m = _min_monomial_exponent(K, bas, x)
        xm = inv_(K, pow(K, x, m))
        return mul(K, [pow(K, x, m), add(K, [mul(K, [t, xm]) for t in terms(K, bas)])])
    end
    bas
end

# NormalizeIntegrandAux[u, x]
function _ni_aux(K, u, x)
    issum(u) && return add(K, [_ni_aux(K, t, x) for t in terms(K, u)])
    v = _merge_monomials(K, u, x)
    _productq(K, v) ? mul(K, [_nif(K, f, x) for f in factors(K, v)]) : _nif(K, v, x)
end

# SignOfFactor[u]: (n, v), n = ±1, n v = u, the lead terms of v's sum factors (raised to integer
# powers) positive. Mathematica's first term of a sum is its constant term, if any.
_negnum(t) = isnum(t) && (v = numval(t); v isa Real && v < 0)
function _lead_negative(K, s)
    ts = terms(K, s)
    i = findfirst(isnum, ts)
    t = i === nothing ? firstterm(K, s) : ts[i]
    c = isnum(t) ? numval(t) : isprod(t) ? coef(t) : 1
    c isa Real && c < 0
end
function _sign_of_factor(K, u)
    _negnum(u) && return (-1, neg(K, u))
    issum(u) && _lead_negative(K, u) && return (-1, neg(K, u))
    if ispow(u)
        b, e = base_exp(K, u)
        if isintnum(e) && issum(b) && _lead_negative(K, b)
            return (isodd(numval(e)) ? -1 : 1, pow(K, neg(K, b), e))
        end
    end
    if _productq(K, u)
        n, vs = 1, Any[]
        for f in factors(K, u)
            s, w = _sign_of_factor(K, f)
            n *= s
            push!(vs, w)
        end
        return (n, mul(K, vs))
    end
    (1, u)
end
# AbsorbMinusSign[u]: -u, with the sign taken into a sum factor (raised to an odd power)
function _absorb_minus_sign(K, u)
    fs = factors(K, u)
    for (i, f) in enumerate(fs)
        b, e = base_exp(K, f)
        if issum(f) || ispow(f) && issum(b) && isintnum(e) && isodd(numval(e))
            return mul(K, [fs[1:i-1]; pow(K, neg(K, b), e); fs[i+1:end]])
        end
    end
    neg(K, u)
end
function _normalize_lead_term_signs(K, u)
    n, v = _sign_of_factor(K, u)
    n == 1 ? v : _absorb_minus_sign(K, v)
end

# NormalizeIntegrand[u, x]: u itself when only the signs of its lead terms change
function normalize_integrand(K, u, x)
    v = _normalize_lead_term_signs(K, _ni_aux(K, u, x))
    isequal(v, _normalize_lead_term_signs(K, u)) ? u : v
end
@osrfunc NormalizeIntegrand(K, u, x) = normalize_integrand(K, u, x)
@osrfunc SameQ(K, u, v) = isequal(u, v)
@osrfunc UnsameQ(K, u, v) = !isequal(u, v)
