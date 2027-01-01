# SimplerIntegrandQ[u, v, x] (IntegrationUtilityFunctions.m), after SymJOSR's (simpler.jl),
# for 9.3 #10: Int[u, x] := With[{v = SimplifyIntegrand[u, x]}, Int[v, x] /;
# SimplerIntegrandQ[v, u, x]]. u is simpler than v as an integrand: with their common
# factors cancelled, u's leaf count is under 6/10 of v's, or u is a rational function of x
# and v is not, or both are and the degrees of u's numerator and denominator add up to less
# than v's.

# CancelCommonFactors[u, v]: the factors u and v share removed from both (once each)
function _cancel_common_factors(K, u, v)
    us, vs = factors(K, u), Any[factors(K, v)...]
    rest = Any[]
    for f in us
        i = findfirst(g -> isequal(g, f), vs)
        i === nothing ? push!(rest, f) : deleteat!(vs, i)
    end
    mul(K, rest), mul(K, vs)
end

# RationalFunctionExponents[u, x]: (the degree of u's numerator, of its denominator)
function _rational_function_exponents(K, u, x)
    if polyq(K, u, x)
        cs = polycoeffs(K, u, x)
        return (cs === nothing ? 0 : length(cs) - 1, 0)
    end
    if ispow(u)
        b, e = base_exp(K, u)
        if isintnum(e)
            k = Int(numval(e))
            n, d = _rational_function_exponents(K, b, x)
            return k > 0 ? (k * n, k * d) : (-k * d, -k * n)
        end
    end
    if isprod(u)
        n, d = 0, 0
        for f in factors(K, u)
            a, b = _rational_function_exponents(K, f, x)
            n += a; d += b
        end
        return (n, d)
    end
    if issum(u)
        v = cancel(K, u)
        issum(v) || return _rational_function_exponents(K, v, x)
        ts = terms(K, u)
        n, d = _rational_function_exponents(K, ts[1], x)
        for t in ts[2:end]
            a, b = _rational_function_exponents(K, t, x)
            n, d = max(n + b, a + d), d + b
        end
        return (n, d)
    end
    (0, 0)
end

function simpler_integrand(K, u, v, x)
    u1, v1 = _cancel_common_factors(K, u, v)
    leafcount(K, u1) < 6 // 10 * leafcount(K, v1) && return true
    rational_in_x(K, u1, x) || return false
    rational_in_x(K, v1, x) || return true
    sum(_rational_function_exponents(K, u1, x)) < sum(_rational_function_exponents(K, v1, x))
end
@osrfunc SimplerIntegrandQ(K, u, v, x) = simpler_integrand(K, u, v, x)
