# PseudoBinomialPairQ[u, v, x] and NormalizePseudoBinomial[u, x] (IntegrationUtilityFunctions.m),
# after SymJOSR's (structure.jl): a polynomial of degree n > 2 that is a + (c + d x)^n, for
# 1.1.3.3 #54 and #55, which write a product of two such with the same c, d and n as one in
# (c + d x)^n.

# PseudoBinomialParts[u, x]: (a, c, d, n) with u = a + (c + d x)^n, n > 2 and a free of x, not 0
function _pseudo_binomial_parts(K, u, x)
    cs = polycoeffs(K, u, x)
    (cs === nothing || any(c -> has(c, x), cs)) && return nothing
    n = length(cs) - 1
    n > 2 || return nothing
    d = rt(K, cs[n+1], n)
    c = cancel(K, mul(K, [cs[n], inv_(K, mul(K, [number(K, n), pow(K, d, number(K, n - 1))]))]))
    a = cancel(K, expand(K, sub(K, u, pow(K, add(K, [c, mul(K, [d, x])]), number(K, n)))))
    (has(a, x) || isazero(K, a)) && return nothing
    (a, c, d, n)
end

# (u and v must be polynomials of the same degree n > 2 first: the parts take an nth root and
# an expansion, and 1.1.3.3 #54 asks this of every pair of factors of an integrand, almost
# never true)
@osrfunc function PseudoBinomialPairQ(K, u, v, x)
    cu = polycoeffs(K, u, x); cu === nothing && return false
    cv = polycoeffs(K, v, x); cv === nothing && return false
    (length(cu) == length(cv) && length(cu) > 3) || return false
    p = _pseudo_binomial_parts(K, u, x); p === nothing && return false
    q = _pseudo_binomial_parts(K, v, x); q === nothing && return false
    p[4] == q[4] && all(i -> isequal(p[i], q[i]) || isazero(K, sub(K, p[i], q[i])), 2:3)
end

@osrfunc function NormalizePseudoBinomial(K, u, x)
    p = _pseudo_binomial_parts(K, u, x)
    p === nothing && throw(OSRError("NormalizePseudoBinomial: not a + (c + d x)^n"))
    a, c, d, n = p
    add(K, [a, pow(K, add(K, [c, mul(K, [d, x])]), number(K, n))])
end
