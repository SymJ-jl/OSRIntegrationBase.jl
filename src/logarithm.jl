# What RUBI's logarithm rules (3.1–3.5) use, after SymJOSR's (structure.jl, utilities.jl,
# sums.jl): InverseFunctionFreeQ, MemberQ, ProductQ, FunctionOfLog.

# InverseFunctionFreeQ[u, x]: x is not inside an inverse function (a log, an inverse trig or
# hyperbolic function, a polylog) or a ₂F₁
const _INVERSE_OR_SPECIAL = (INVERSE_FUNCTIONS..., :polylog, :_₂F₁)
function _inverse_function_free(K, u, x)
    has(u, x) || return true
    isfn(u) && fnname(u) in _INVERSE_OR_SPECIAL && return false
    isleaf(u) && return true
    all(a -> _inverse_function_free(K, a, x), _parts(K, u))
end
@osrfunc InverseFunctionFreeQ(K, u, x) = _inverse_function_free(K, u, x)

@osrfunc ProductQ(K, u) = isprod(u)

# MemberQ[list, u]: u is in the list. A function's name (a head slot's value, or a head such as
# Asin in the list) is compared by its Julia name: MemberQ[{Asin, Acos, ...}, F] for 3.1.5's F[x]
_fname(K, u) = u isa FuncName ? get(FUNCTION_NAMES, u.name, nothing) : u isa Symbol ? u : nothing
@osrfunc function MemberQ(K, l, u)
    l isa AbstractVector || return false
    n = _fname(K, u)
    any(a -> n !== nothing ? _fname(K, a) === n : (_isexpr(K, a) && _isexpr(K, u) && isequal(a, u)), l)
end

# FunctionOfLog[u, x]: {f(x), a x^n, n} when u is f(log(a x^n)), every log in u of the one
# a x^n and x nowhere else; else False. 3.5 #44 then substitutes log(a x^n) for x:
# Int[log(d + e log(x))/x] (by parts in 3.1.5 #51, for 3.1.5 #173).
struct _NotLog <: Exception end
@osrfunc function FunctionOfLog(K, u, x)
    t = symbol(K, :𝓁)
    v = Ref{Any}(nothing)
    function rec(e)
        has(e, x) || return e
        isequal(e, x) && throw(_NotLog())
        if isfn(e)
            fnname(e) === :Int && throw(_NotLog())
            if fnname(e) === :log && length(fnargs(e)) == 1
                a = fnargs(e)[1]
                m = nonfree_factors(K, a, x)
                if isequal(m, x) || (ispow(m) && isequal(base_exp(K, m)[1], x) && !has(base_exp(K, m)[2], x))
                    v[] === nothing ? (v[] = a) : (isequal(v[], a) || throw(_NotLog()))
                    return t
                end
            end
        end
        isleaf(e) && throw(_NotLog())
        _map_parts(K, rec, e)
    end
    f = try
        rec(u)
    catch err
        err isa _NotLog || rethrow()
        return false
    end
    v[] === nothing && return false
    m = nonfree_factors(K, v[], x)
    Any[subst(K, f, t, x), v[], isequal(m, x) ? one_(K) : base_exp(K, m)[2]]
end

# RationalFunctionExponents[u, x]: {the degree of u's numerator, of its denominator}
@osrfunc RationalFunctionExponents(K, u, x) = Any[number(K, d) for d in _rational_function_exponents(K, u, x)]
