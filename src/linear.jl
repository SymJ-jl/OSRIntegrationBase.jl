# FunctionOfLinear (IntegrationUtilityFunctions.m, RUBI 4.16.1, after SymJOSR's linear.jl),
# for 9.3's general substitution Int[f(a + b x)] = 1/b Subst[Int[f(x)], x, a + b x]; and
# FalseQ and Part, which RUBI's With rules use to read what such functions give.

@osrfunc FalseQ(K, u) = u === false
# Part[list, i]: 1-based, a negative i from the end
@osrfunc function Part(K, l, i)
    (l isa AbstractVector && isintnum(i)) || throw(OSRError("Part: not a list and an integer"))
    k = Int(numval(i))
    l[k < 0 ? length(l) + 1 + k : k]
end

# u is an unevaluated integral or derivative (CalculusQ)
_calculusq(u) = isfn(u) && fnname(u) in (:Int, :Integrate, :D, :Dif, :Derivative, :Subst, :Unintegrable, :CannotIntegrate)

# u's parts, as FunctionOfLinear walks them: a sum's terms, a product's factors, a power's
# base and exponent, a function's arguments
function _parts(K, u)
    issum(u) && return terms(K, u)
    isprod(u) && return factors(K, u)
    ispow(u) && return collect(base_exp(K, u))
    isfn(u) && return collect(fnargs(u))
    Any[]
end

# MonomialFactor[u, x][[1]]: the degree k of the factor x^k of u (0 when there is none)
function _monomial_degree(K, u, x)
    isequal(u, x) && return 1 // 1
    if ispow(u)
        b, e = base_exp(K, u)
        isintnum(e) && return _monomial_degree(K, b, x) * numval(e)
        return isequal(b, x) && isnum(e) && numval(e) isa Union{Integer,Rational} ? Rational(numval(e)) : 0 // 1
    end
    isprod(u) && return sum(((b, e),) -> _monomial_degree(K, pow(K, b, e), x), factorpairs(u); init = 0 // 1)
    if issum(u)
        ds = [_monomial_degree(K, t, x) for t in terms(K, u)]
        d = minimum(ds)
        return d <= 0 ? 0 // 1 : d
    end
    0 // 1
end

# CommonFactors[{b, c}][[1 : 2]], in part: the common factor g of b and c (the gcd of their
# rational numbers times their common factors, each to its lower power), and b/g
function _common_factor(K, b, c)
    function split(u)
        isnum(u) && return (numval(u), Dict{Any,Any}())
        isprod(u) && return (coef(u), Dict{Any,Any}(f => e for (f, e) in factorpairs(u)))
        ispow(u) && return ((bb, e) = base_exp(K, u); (1, Dict{Any,Any}(bb => e)))
        (1, Dict{Any,Any}(u => one_(K)))
    end
    (kb, fb), (kc, fc) = split(b), split(c)
    rat(v) = v isa Union{Integer,Rational}
    gs = Any[number(K, rat(kb) && rat(kc) ? Base.gcd(Rational(kb), Rational(kc)) : 1)]
    for (f, e) in fb
        g = get(fc, f, nothing)
        (g !== nothing && isnum(e) && isnum(g) && rat(numval(e)) && rat(numval(g))) || continue
        m = min(numval(e), numval(g))
        m > 0 && push!(gs, pow(K, f, number(K, m)))
    end
    g = mul(K, gs)
    g, mul(K, [b, inv_(K, g)])
end

# FunctionOfLinear[u, a, b, x, flag]: (a, b) for u a function of a + b x (a and b false while
# unknown), or false
function _function_of_linear(K, u, a, b, x, flag::Bool)
    has(u, x) || return (a, b)
    _calculusq(u) && return false
    if linearq(K, u, x)
        c0, c1 = coefficient(K, u, x, number(K, 0)), coefficient(K, u, x, number(K, 1))
        a === false && return (c0, c1)
        g, bq = _common_factor(K, b, c1)
        isazero(K, c0) && !flag && return (zero_(K), g)
        isazero(K, sub(K, mul(K, [b, c0]), mul(K, [a, c1]))) && return (mul(K, [a, inv_(K, bq)]), g)
        return (zero_(K), one_(K))
    end
    if ispow(u)
        bb, e = base_exp(K, u)
        has(bb, x) || return _function_of_linear(K, mul(K, [fncall(K, :log, [bb]), e]), a, b, x, false)
    end
    isfn(u, :exp) && return _function_of_linear(K, only(fnargs(u)), a, b, x, false)
    isprod(u) && !iszero(_monomial_degree(K, u, x)) && return false
    lst = (a, b)
    for p in _parts(K, u)
        lst = _function_of_linear(K, p, lst..., x, issum(u))
        lst === false && return false
    end
    lst
end

# FunctionOfLinearSubst[u, a, b, x]: u with a + b x as x
function _function_of_linear_subst(K, u, a, b, x)
    has(u, x) || return u
    if linearq(K, u, x)
        c0, c1 = coefficient(K, u, x, number(K, 0)), coefficient(K, u, x, number(K, 1))
        t = isequal(c1, b) ? one_(K) : mul(K, [c1, inv_(K, b)])
        return add(K, [c0, neg(K, mul(K, [a, t])), mul(K, [t, x])])
    end
    s(w) = _function_of_linear_subst(K, w, a, b, x)
    if ispow(u)
        bb, e = base_exp(K, u)
        has(bb, x) || return fncall(K, :exp, [simplify(K, s(mul(K, [fncall(K, :log, [bb]), e])))])
        return pow(K, s(bb), s(e))
    end
    isfn(u, :exp) && return fncall(K, :exp, [s(only(fnargs(u)))])
    issum(u) && return add(K, map(s, terms(K, u)))
    isprod(u) && return mul(K, map(s, factors(K, u)))
    isfn(u) && return fncall(K, fnname(u), map(s, fnargs(u)))
    u
end

# FunctionOfLinear[u, x]: {f(x), a, b} for u = f(a + b x), but not a = 0 and b = 1; else False
@osrfunc function FunctionOfLinear(K, u, x)
    lst = _function_of_linear(K, u, false, false, x, false)
    (lst === false || lst[1] === false || (isazero(K, lst[1]) && isazero(K, sub(K, lst[2], one_(K))))) &&
        return false
    a, b = lst
    Any[_function_of_linear_subst(K, u, a, b, x), a, b]
end
