# RUBI's predicates and utilities, for any kernel: what rule file 1.1.1.1 uses, and the
# simple ones like them.

# ---- arithmetic and functions

@osrfunc Add(K, as...) = add(K, collect(as))
@osrfunc Multiply(K, as...) = mul(K, collect(as))
@osrfunc Power(K, a, b) = pow(K, a, b)
@osrfunc Rational(K, a, b) = mul(K, [a, inv_(K, b)])
@osrfunc Sqrt(K, a) = pow(K, a, number(K, 1 // 2))
@osrfunc Exp(K, a) = pow(K, constant(K, :E), a)
@osrfunc List(K, as...) = Any[as...]

# OSR's function heads => Julia's names
const FUNCTION_NAMES = Dict{String,Symbol}("Log" => :log,
    ("$(uppercasefirst(string(f)))" => f for f in (:sin, :cos, :tan, :cot, :sec, :csc, :sinh, :cosh, :tanh, :coth, :sech, :csch))...,
    ("$f" => f for f in (:sin, :cos, :tan, :cot, :sec, :csc))...,
    ("A$(f)" => Symbol(:a, f) for f in (:sin, :cos, :tan, :cot, :sec, :csc, :sinh, :cosh, :tanh, :coth, :sech, :csch))...)
for (h, f) in FUNCTION_NAMES
    FUNCS[h] = (K, as...) -> fncall(K, f, collect(as))
end

# ---- structure and value

_all(f, u::AbstractVector) = all(f, u)
_all(f, u) = f(u)
isfree(u, x) = !has(u, x)

@osrfunc FreeQ(K, u, x) = _all(t -> isfree(t, x), u)
@osrfunc TrueQ(K, u) = u === true
@osrfunc EqQ(K, u, v) = isequalvalue(K, u, v)
@osrfunc NeQ(K, u, v) = !isequalvalue(K, u, v)
@osrfunc IntegerQ(K, u) = isintnum(u)
@osrfunc IntegersQ(K, us...) = all(isintnum, us)
@osrfunc RationalQ(K, us...) = all(isexactnum, us)
@osrfunc FractionQ(K, us...) = all(u -> isexactnum(u) && !isintnum(u), us)
@osrfunc IGtQ(K, u, n) = isintnum(u) && numval(u) > numval(n)
@osrfunc ILtQ(K, u, n) = isintnum(u) && numval(u) < numval(n)
# (as RUBI's GtQ, false when one is not a real constant)
function _ordered(K, op, us)
    vs = map(u -> realvalue(K, u), us)
    !any(isnothing, vs) && all(i -> op(vs[i], vs[i+1]), 1:length(vs)-1)
end
@osrfunc GtQ(K, us...) = _ordered(K, >, us)
@osrfunc LtQ(K, us...) = _ordered(K, <, us)
@osrfunc GeQ(K, us...) = _ordered(K, >=, us)
@osrfunc LeQ(K, us...) = _ordered(K, <=, us)
@osrfunc Not(K, b) = b !== true
SPECIAL["And"] = (as, c) -> all(a -> ev(a, c) === true, as)
SPECIAL["Or"] = (as, c) -> any(a -> ev(a, c) === true, as)
SPECIAL["If"] = (as, c) -> ev(as[1], c) === true ? ev(as[2], c) : ev(as[3], c)

# ---- polynomials

function linearq(K, u, x)
    cs = polycoeffs(K, u, x)
    cs !== nothing && length(cs) == 2 && all(c -> isfree(c, x), cs)
end
@osrfunc LinearQ(K, u, x) = _all(v -> linearq(K, v, x), u)
# (Coeff[u, x^v, k]: in powers of x^v, as PolyQ[u, x^v] reads them; 1.1.3.7 #47, 1.4.1)
function coefficient(K, u, x, n = one_(K))
    cs = ispow(x) ? powercoeffs(K, u, x) : polycoeffs(K, u, x)
    cs === nothing && throw(OSRError("Coefficient: not a polynomial"))
    k = Int(numval(n))
    0 <= k < length(cs) ? cs[k+1] : zero_(K)
end
FUNCS["Coefficient"] = coefficient
# LinearPairQ[u, v, x]: u and v linear in x and proportional, u not c x (1.1.3.2 #86 and the
# like substitute v for x in u^m F[v])
@osrfunc function LinearPairQ(K, u, v, x)
    linearq(K, u, x) && linearq(K, v, x) || return false
    u0, u1, v0, v1 = coefficient(K, u, x, zero_(K)), coefficient(K, u, x), coefficient(K, v, x, zero_(K)), coefficient(K, v, x)
    !isazero(K, u0) && isazero(K, sub(K, mul(K, [u0, v1]), mul(K, [u1, v0])))
end

# ---- parts, substitution

free_factors(K, u, x) = mul(K, [f for f in factors(K, u) if isfree(f, x)])
nonfree_factors(K, u, x) = mul(K, [f for f in factors(K, u) if !isfree(f, x)])
@osrfunc FreeFactors(K, u, x) = free_factors(K, u, x)
@osrfunc NonfreeFactors(K, u, x) = nonfree_factors(K, u, x)
# (of a sum, RUBI also takes out a common factor and a sign: not done here. The answer
# differs by a constant.)
@osrfunc RemoveContent(K, u, x) = isprod(u) ? nonfree_factors(K, u, x) : u
# Subst[u, x, v]; for an expression x, as RUBI's 3.3 #50 has (Subst[Int[...], c d^n (e + f x)^(m
# n), c (d (e + f x)^m)^n]), also each part of u equal to x in another form: the integral may have
# written e + f x otherwise, and a log left of the one form and one of the other differ by 2πik
# (3.3 #489-#495: (a + b log(...))^2 answers wrong)
@osrfunc Subst(K, u, x, v) = isleaf(x) ? subst(K, u, x, v) : _subst_equal(K, subst(K, u, x, v), x, v)
function _subst_equal(K, u, a, v)
    names = leaves!(Set{Symbol}(), K, a)
    n = treesize(K, a, 10^6)
    function rec(w)
        isleaf(w) && return w
        ns = leaves!(Set{Symbol}(), K, w)
        if names ⊆ ns && treesize(K, w, 4n) <= 4n && isazero(K, sub(K, w, a))
            return v
        end
        _map_parts(K, rec, w)
    end
    rec(u)
end
# Rule[a, b], a -> b, and ReplaceAll[u, rules], u /. rules: substitution, as 1.3.4 and others
# use it to shift x (Px /. x -> x - S). With a list the rules apply at once, as in Mathematica:
# each a goes to a symbol of its own first.
# InverseFunctionQ[u]: u is a log, an inverse trig or hyperbolic function (RUBI's polylogs
# too, which are not functions here)
const INVERSE_FUNCTIONS = (:log, :asin, :acos, :atan, :acot, :asec, :acsc, :asinh, :acosh,
                           :atanh, :acoth, :asech, :acsch)
@osrfunc InverseFunctionQ(K, u) = isfn(u) && fnname(u) in INVERSE_FUNCTIONS
@osrfunc Rule(K, a, b) = a => b
@osrfunc function ReplaceAll(K, u, rules)
    rules isa Pair && return subst(K, u, rules.first, rules.second)
    ts = [symbol(K, Symbol("ReplaceAll#", i)) for i in eachindex(rules)]
    for (t, r) in zip(ts, rules)
        u = subst(K, u, r.first, t)
    end
    for (t, r) in zip(ts, rules)
        u = subst(K, u, t, r.second)
    end
    u
end

SPECIAL["Int"] = function (as, c::Ctx)
    isequal(ev(as[2], c), intvar(c.K)) ||        # (== can build an equation)
        throw(OSRError("Int in a variable other than x"))
    _integral(c, expr(c.K, ev(as[1], c)))
end
