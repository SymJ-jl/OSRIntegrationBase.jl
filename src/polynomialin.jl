# PolynomialInQ and PolynomialInSubst (RUBI's IntegrationUtilityFunctions.m), after SymJOSR's
# (powervariable.jl), for 9.3 #58: Int[v/(a + b u^n), x] for v a polynomial in u.

_free_terms(K, u, x) = add(K, Any[t for t in terms_of(K, u) if !has(t, x)])
_nonfree_terms(K, u, x) = add(K, Any[t for t in terms_of(K, u) if has(t, x)])
_integer_ratio(K, e, f) = isnum(e) && isnum(f) && (r = numval(e) // numval(f); isinteger(r) && r > 0)

# u is a polynomial in v
function _poly_in_q(K, u, v, x)
    isequal(u, v) && return true
    (isnum(u) || isleaf(u)) && return !isequal(u, x)
    if ispow(u)
        b, e = base_exp(K, u)
        ispow(v) && isequal(b, base_exp(K, v)[1]) && return _integer_ratio(K, e, base_exp(K, v)[2])
        return isintnum(e) && numval(e) > 0 && _poly_in_q(K, b, v, x)
    end
    (issum(u) || isprod(u)) && return all(p -> _poly_in_q(K, p, v, x), _parts(K, u))
    false
end
# PolynomialInQ[u, v, x]: u is a polynomial in v, taken without its terms and factors free of x
@osrfunc PolynomialInQ(K, u, v, x) = _poly_in_q(K, u, nonfree_factors(K, _nonfree_terms(K, v, x), x), x)

function _poly_in_subst(K, u, v, x)
    isequal(u, v) && return x
    (isnum(u) || isleaf(u)) && return u
    if ispow(u)
        b, e = base_exp(K, u)
        ispow(v) && isequal(b, base_exp(K, v)[1]) && return pow(K, x, number(K, numval(e) // numval(base_exp(K, v)[2])))
        return pow(K, _poly_in_subst(K, b, v, x), e)
    end
    _map_parts(K, p -> _poly_in_subst(K, p, v, x), u)
end
# PolynomialInSubst[u, v, x]: the polynomial in x that u is in v, with v = c + d w: u with w
# as x, then x as (x - c)/d
@osrfunc function PolynomialInSubst(K, u, v, x)
    w = _nonfree_terms(K, v, x)
    r = _poly_in_subst(K, u, nonfree_factors(K, w, x), x)
    y = mul(K, [sub(K, x, _free_terms(K, v, x)), inv_(K, free_factors(K, w, x))])
    expand(K, subst(K, r, x, y))
end

# ExpandOverRoots[v, x], in place of ExpandIntegrand in 9.3 #58 (HOST_EDITS): N(x)/(a + b x^n),
# n > 2, split over the binomial's roots; ExpandIntegrand leaves it whole or in terms that the
# rules for x^m/(a + b x^n) take, and with u back in place of x no rule does (1.3.1 #387-#392,
# x^2/(2 - (1 + x^2)^4)). Otherwise ExpandIntegrand. (SymJOSR's, structure.jl.)
@osrfunc function ExpandOverRoots(K, v, x)
    cs = polycoeffs(K, expand(K, numer_denom(K, v)[2]), x)
    ts = cs !== nothing && length(cs) > 3 ? _binomial_over_roots(K, v, x) : nothing
    ts === nothing ? expand_integrand(K, v, x) : add(K, ts)
end
