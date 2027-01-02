# RUBI's predicates and utilities that 1.1.1.2 and the files its results lead to use, after
# SymJOSR's (predicates.jl, structure.jl, utilities.jl), where the choices are explained.

# ---- order and sign

@osrfunc ILeQ(K, u, n) = isintnum(u) && numval(u) <= numval(n)
@osrfunc IGeQ(K, u, n) = isintnum(u) && numval(u) >= numval(n)
@osrfunc AtomQ(K, u) = u isa Bool || !(u isa AbstractVector) && !(issum(u) || isprod(u) || ispow(u) || isfn(u))
@osrfunc SumQ(K, u) = issum(u)
# SumBaseQ[u]: u is a sum, or a sum to an odd power (as SymJOSR's)
function sumbaseq(K, u)
    issum(u) && return true
    ispow(u) || return false
    b, e = base_exp(K, u)
    isintnum(e) && isodd(numval(e)) && sumbaseq(K, b)
end
@osrfunc SumBaseQ(K, u) = sumbaseq(K, u)
# SplitProduct[f, u]: {v, u/v} for the first factor v of u with f[v], else False; {u, 1} when
# u is no product and f[u]. 1.1.3.1 #53 and 1.1.3.2 #89 (1/(a + b x^4) and x^2/(a + b x^4) with
# a/b positive) want no sum among the factors of a and b: AtomQ[SplitProduct[SumBaseQ, a]].
@osrfunc function SplitProduct(K, f, u)
    fs = factors(K, u)
    i = findfirst(v -> apply_head(K, f, Any[v]) === true, fs)
    i === nothing && return false
    Any[fs[i], length(fs) == 1 ? one_(K) : mul(K, fs[[1:i-1; i+1:end]])]
end

function posq(K, u)
    if isempty(leaves!(Set{Symbol}(), K, u))
        v = value(K, u, Dict{Symbol,Any}(), Float64)
        return abs(real(v)) <= 1e-12 * max(1, abs(imag(v))) ? imag(v) > 0 : real(v) > 0
    end
    if ispow(u)
        b, e = base_exp(K, u)
        return isintnum(e) && isodd(numval(e)) ? posq(K, b) : true
    elseif isprod(u)
        fs = sort!([pow(K, b, e) for (b, e) in factorpairs(u)]; by = f -> _termkey(K, f))
        return isodd(count(f -> !posq(K, f), fs)) == (coef(u) isa Real && coef(u) < 0)
    elseif issum(u)
        ts = terms(K, u)
        i = findfirst(isnum, ts)
        return posq(K, i === nothing ? firstterm(K, u) : ts[i])
    end
    true
end
@osrfunc PosQ(K, u) = posq(K, u)
@osrfunc NegQ(K, u) = !isazero(K, u) && !posq(K, u)

function simplerq(K, u, v)
    isintnum(u) && isintnum(v) && return ((a, b) = (numval(u), numval(v)); abs(a) == abs(b) ? b < 0 : abs(a) < abs(b))
    isintnum(u) && return true
    isintnum(v) && return false
    if isexactnum(u) && isexactnum(v)
        a, b = numval(u), numval(v)
        return denominator(a) == denominator(b) ? abs(numerator(a)) < abs(numerator(b)) : denominator(a) < denominator(b)
    end
    isnum(u) || (!isnum(v) && leafcount(K, u) < leafcount(K, v))
end
@osrfunc SimplerQ(K, u, v) = simplerq(K, u, v)
function sumsimplerq(K, u, v)
    if isexactnum(u) && isexactnum(v)
        a, b = numval(u), numval(v)
        return b == 0 ? false : b > 0 ? a < -1 : a >= -b
    end
    ts, ws = terms(K, expand(K, u)), terms(K, expand(K, v))
    cancels(t, w) = begin
        r = iszeronum(w) ? w : mul(K, [t, inv_(K, w)])
        isexactnum(r) || return false
        q = numval(r)
        q < -1 // 2 || (q == -1 // 2 && (isnum(t) ? numval(t) < 0 : isprod(t) && coef(t) < 0))
    end
    all(w -> (length(ws) > 1 && isexactnum(w)) || any(t -> cancels(t, w), ts), ws)
end
@osrfunc SumSimplerQ(K, u, v) = sumsimplerq(K, u, v)

# (a + b x)^m (c + d x)^n is integrable without hypergeometric functions
_ints(ks...) = all(isinteger, ks)
function intlinearq(m, n)
    isintnum(m) && numval(m) > 0 && return true
    isintnum(n) && numval(n) > 0 && return true
    isexactnum(m) && isexactnum(n) || return false
    p, q = numval(m), numval(n)
    _ints(3p, 3q) || _ints(4p, 4q) || _ints(2p, 6q) || _ints(6p, 2q) || isinteger(p + q)
end
@osrfunc IntLinearQ(K, a, b, c, d, m, n, x) = intlinearq(m, n) ||
    (s = add(K, [m, n]); isintnum(s) && numval(s) < -1)

# ---- numbers

_number(u, what) = isexactnum(u) ? numval(u) : throw(OSRError("$what: not a number"))
# Numerator and Denominator of any expression, as Mathematica's: the factors with a negative
# exponent go to the denominator, and an exact rational, or a power of one, is split:
# Numerator[Sqrt[2/3]] is Sqrt[2], Denominator[3 x/y^2] is y^2. (Rules such as 1.1.3.1 #54,
# 1/(a + b x^4), take Numerator[Rt[-a/b, 2]]: with numbers only, they failed on every a/b
# that is not a square, and 1.1.3.1 #42 gave a hypergeometric answer.)
_negexp(e) = (isnum(e) && real(numval(e)) < 0) || (isprod(e) && real(coef(e)) < 0)
function numer_denom(K, u)
    isexactnum(u) && return (number(K, numerator(numval(u))), number(K, denominator(numval(u))))
    num, den = Any[], Any[]
    if isprod(u)
        c = coef(u)
        c isa Union{Integer,Rational} ? (push!(num, number(K, numerator(c))); push!(den, number(K, denominator(c)))) :
            push!(num, number(K, c))
    end
    for (b, e) in (isprod(u) ? factorpairs(u) : (base_exp(K, u),))
        ps = isexactnum(b) && !isintnum(b) ?
            ((number(K, numerator(numval(b))), e), (number(K, denominator(numval(b))), neg(K, e))) : ((b, e),)
        for (b1, e1) in ps
            _negexp(e1) ? push!(den, pow(K, b1, neg(K, e1))) : push!(num, pow(K, b1, e1))
        end
    end
    (mul(K, num), mul(K, den))
end
@osrfunc Numerator(K, u) = numer_denom(K, u)[1]
@osrfunc Denominator(K, u) = numer_denom(K, u)[2]
# of exact rationals, as Mathematica's: GCD[1/2, 1/3] is 1/6. (Without it, 1.1.3.2 #87,
# x^m (a + b x^n)^p with GCD[m + 1, n] > 1 to a power of x^k, does not load, and later
# rules meant for the other cases take those integrals: x/(a + b x^6) went wrong.)
@osrfunc GCD(K, us...) = number(K, reduce(Base.gcd, (_number(u, "GCD") for u in us)))
# IntPart + FracPart is u; of a sum, term by term, of anything not a number, 0 and itself
intpart(K, u) = isexactnum(u) ? number(K, trunc(BigInt, numval(u))) :
    issum(u) ? add(K, [intpart(K, t) for t in terms(K, u)]) : zero_(K)
@osrfunc IntPart(K, u) = intpart(K, u)
@osrfunc IntegerPart(K, u) = intpart(K, u)
@osrfunc FractionalPart(K, u) = sub(K, u, intpart(K, u))
@osrfunc FracPart(K, u) = sub(K, u, intpart(K, u))
# Floor[u] of a real number (1.2.3.5 #24, 1.1.3.8 #32: Floor[(q - 1)/2]); Floor[u, n], n Floor[u/n]
@osrfunc function Floor(K, u, n = nothing)
    n === nothing || return mul(K, [n, FUNCS["Floor"](K, mul(K, [u, inv_(K, n)]))])
    (isnum(u) && numval(u) isa Real) || throw(OSRError("Floor: not a real number"))
    number(K, floor(BigInt, numval(u)))
end

# Rt[u, n]: an nth root of u. As RUBI's, the factors known to be positive (a positive number,
# a power of one) come out one by one, and so does the sign for an odd n; the rest stays under
# one root: Rt[-a/c, 2] is Sqrt[-a/c], not I Sqrt[a]/Sqrt[c], which holds only for c > 0 and
# puts I in what the rules build from it (1.1.3.1 #56, then #53, #54 and 1.1.2.1 #14). The
# rules need q^n = u, and the same root for the same u in another form (1.1.1.3 #39), so u is
# simplified first.
function rt(K, u, n)
    u = simplify(K, u)
    r = number(K, 1 // n)
    # (a number is a product without factors: Rt[-1, 3] is -1, as 1.1.3.1 #12 needs for
    # 1/(1 - x^3), and not (-1)^(1/3))
    isnum(u) || isprod(u) || return pow(K, u, r)
    c = isnum(u) ? numval(u) : coef(u)
    out, rest = Any[], Any[]
    if c isa Real
        s = c < 0 && isodd(n) ? -1 : 1
        push!(out, number(K, s), pow(K, number(K, abs(c)), r))
        c < 0 && iseven(n) && push!(rest, number(K, -1))
    else
        push!(rest, number(K, c))
    end
    for (b, e) in (isnum(u) ? () : factorpairs(u))
        isnum(b) && real(numval(b)) > 0 && imag(numval(b)) == 0 ?
            push!(out, pow(K, b, mul(K, [e, r]))) : push!(rest, pow(K, b, e))
    end
    isempty(rest) || push!(out, pow(K, mul(K, rest), r))
    mul(K, out)
end
@osrfunc Rt(K, u, n) = rt(K, u, Int(_number(n, "Rt")))

# ---- form

@osrfunc Simp(K, u, x = intvar(K)) = simp(K, u, x)
@osrfunc Together(K, u) = (check_deadline(); cancel(K, u))
@osrfunc Cancel(K, u) = (check_deadline(); cancel(K, u))
@osrfunc Simplify(K, u) = simplify(K, u)
@osrfunc Expand(K, u, x...) = expand(K, u)
@osrfunc ExpandToSum(K, us...) = expand_to_sum(K, length(us) == 3 ? mul(K, [us[1], us[2]]) : us[1], us[end])
# (ExpandIntegrand[u, v, x]: v expanded and each term times u; v over its binomial's or
# quadratic's roots when it is not a sum and u has x in an exponent or a function, as
# SymJOSR's: F^(a + b x)/(c + d x^2) is a sum of F^(a + b x)/(x - r), each with its rule, 2.3
# #62-#65)
@osrfunc function ExpandIntegrand(K, u, x, y = nothing)
    y === nothing && return expand_integrand(K, u, x)
    u, v, x = u, x, y
    w = try
        expand_integrand(K, v, x)
    catch err
        (err isa OSRError && _transcendental_in(K, u, x)) || rethrow()
        v
    end
    if !issum(w) && _transcendental_in(K, u, x)
        ts = _over_roots(K, v, x)
        ts === nothing || (w = add(K, ts))
    end
    add(K, [mul(K, [u, t]) for t in terms(K, w)])
end
_transcendental_in(K, u, x) = has(u, x) && ((isfn(u) && fnname(u) !== :sqrt) ||
    (ispow(u) && has(base_exp(K, u)[2], x)) || (isprod(u) && any(((b, e),) -> has(e, x), factorpairs(u))) ||
    ((issum(u) || isprod(u) || ispow(u) || isfn(u)) && any(a -> _transcendental_in(K, a, x), _parts(K, u))))
# N(x)/B, B a binomial a + b x^n or a quadratic a + b x + c x^2 with distinct roots, N of lower
# degree: the terms over x - r for B's roots r, or nothing
function _over_roots(K, v, x)
    nu, de = numer_denom(K, v)
    cs, cn = polycoeffs(K, expand(K, de), x), polycoeffs(K, expand(K, nu), x)
    (cs === nothing || cn === nothing || any(c -> has(c, x), vcat(cs, cn))) && return nothing
    length(cs) - 1 == 2 || return _binomial_over_roots(K, v, x)
    length(cn) <= 2 || return nothing
    a, b, c = cs
    disc = sub(K, pow(K, b, number(K, 2)), mul(K, [number(K, 4), a, c]))
    isazero(K, disc) && return nothing
    isazero(K, b) && return _binomial_over_roots(K, v, x)
    q = rt(K, disc, 2)
    r1 = mul(K, [sub(K, neg(K, b), q), inv_(K, mul(K, [number(K, 2), c]))])
    r2 = mul(K, [sub(K, q, b), inv_(K, mul(K, [number(K, 2), c]))])
    N(r) = length(cn) == 1 ? cn[1] : add(K, [cn[1], mul(K, [cn[2], r])])
    # N/(c (x - r1)(x - r2)) = N(r1)/(c (r1 - r2)(x - r1)) + N(r2)/(c (r2 - r1)(x - r2)), c (r1 - r2) = -q
    [mul(K, [neg(K, N(r1)), inv_(K, q), inv_(K, sub(K, x, r1))]),
     mul(K, [N(r2), inv_(K, q), inv_(K, sub(K, x, r2))])]
end

# ---- polynomials

function polyq(K, u, x, n = nothing)
    ispow(x) && return polyq_power(K, u, x, n)
    cs = polycoeffs(K, u, x)
    (cs === nothing || any(c -> has(c, x), cs)) && return false
    n === nothing || length(cs) - 1 == numval(n)
end
FUNCS["PolyQ"] = FUNCS["PolynomialQ"] = polyq
# PolyQ[u, x^v]: u is a polynomial in x^v, each term c x^k with k/v a nonnegative integer (of
# degree n in x^v, if given); 1.1.3.8 #14 and 26 other rules of the P(x) files ask it
# u's coefficients by degree in x^v, [c0, c1, ...] (each c free of x), or nothing when u is no
# polynomial in x^v: each term c x^k with k/v a nonnegative integer. u is taken as it stands,
# not expanded: the rules ask PolyQ[Pq, x^n] of every Pq they bind, (a x^3 + b x^40)^12 among
# them, and expanding those cost more than the rest of section 1.1.
function powercoeffs(K, u, xv)
    x, v = base_exp(K, xv)
    has(v, x) && return nothing
    ms = monomials(K, u, x)
    ms === nothing && return _product_powercoeffs(K, u, xv)
    cs = Any[]
    for (k, c) in ms
        d = simplify(K, mul(K, [k, inv_(K, v)]))
        (isintnum(d) && numval(d) >= 0 && !has(c, x)) || return nothing
        i = Int(numval(d)) + 1
        while length(cs) < i
            push!(cs, zero_(K))
        end
        cs[i] = add(K, [cs[i], c])
    end
    isempty(cs) ? Any[zero_(K)] : cs
end
# a product or natural power of polynomials in x^v, as one: (a e + c d x^2)(d + e x^2) in x^2
# (1.4.3 #62), its factors' coefficients multiplied, up to degree 64
function _product_powercoeffs(K, u, xv)
    ps = if isprod(u)
        [(f, 1) for f in factors(K, u)]
    elseif ispow(u) && (be = base_exp(K, u); isintnum(be[2]) && numval(be[2]) > 0)
        [(be[1], Int(numval(be[2])))]
    else
        return nothing
    end
    cs = Any[one_(K)]
    for (f, k) in ps
        f === u && return nothing
        g = powercoeffs(K, f, xv)
        g === nothing && return nothing
        length(cs) - 1 + k * (length(g) - 1) > 64 && return nothing
        for _ in 1:k
            cs = [expand(K, q) for q in _polymul(K, cs, g)]
        end
    end
    cs
end
# PolyQ[u, x^v] (of degree n in x^v, if given): 1.1.3.8 #14 and 26 other rules of the P(x) files
function polyq_power(K, u, xv, n = nothing)
    cs = powercoeffs(K, u, xv)
    cs !== nothing && (n === nothing || length(cs) - 1 == numval(n))
end
FUNCS["Coeff"] = coefficient
@osrfunc PolynomialQuotient(K, u, v, x) = divrem(K, u, v, x)[1]
@osrfunc PolynomialRemainder(K, u, v, x) = divrem(K, u, v, x)[2]
@osrfunc D(K, u, x) = derivative(K, u, x)
@osrfunc QuadraticQ(K, u, x) = _all(v -> polyq(K, v, x, number(K, 2)), u)
@osrfunc Expon(K, u, x) = polyq(K, u, x) ? number(K, length(ispow(x) ? powercoeffs(K, u, x) : polycoeffs(K, u, x)) - 1) : throw(OSRError("Expon"))

# u written as a + b x, a and b x once each (LinearMatchQ)
function linearmatchq(K, u, x)
    ts = terms(K, u)
    nf = filter(t -> has(t, x), ts)
    length(nf) == 1 && isequal(nonfree_factors(K, nf[1], x), x)
end
@osrfunc LinearMatchQ(K, u, x) = _all(v -> linearmatchq(K, v, x), u)

# ---- special functions

FUNCTION_NAMES["Hypergeometric2F1"] = :_₂F₁
FUNCS["Hypergeometric2F1"] = (K, as...) -> fncall(K, :_₂F₁, collect(as))

for f in (:EllipticF, :EllipticE, :EllipticPi)
    FUNCTION_NAMES[String(f)] = f
    FUNCS[String(f)] = (K, as...) -> fncall(K, f, collect(as))
end
FUNCTION_NAMES["AppellF1"] = :appellf1
FUNCS["AppellF1"] = (K, as...) -> fncall(K, :appellf1, collect(as))

# ---- local values: With[{v = e, ...}, body], Module, and Condition[value, test] in a body

# A rule's result whose condition fails: a value, not an exception, for rules that try it for
# every way of matching their pattern (9.3 #9).
struct RuleFailed end

const _LOCALS = Threads.Atomic{Int}(0)
"a new variable, as Mathematica's x\$123"
fresh(K, n) = symbol(K, Symbol(n, "\$", Threads.atomic_add!(_LOCALS, 1) + 1))
function _with(as, c::Ctx, bare::Bool)
    env = copy(c.env)
    fq = _freeq_locals(as[2])
    for b in args(as[1])            # the values see the rule's names, not each other
        if bare && b isa AbstractString
            env[Symbol(b)] = fresh(c.K, b)
            continue
        end
        (isapp(b) && head(b) == "Set" && b[2] isa AbstractString) || throw(OSRError("With: a local without a value"))
        n, e = b[2], b[3]
        # c = Simplify[e] with FreeQ[c, x] in the body's condition: not simplified when e's
        # values show that it is not (9.3 #26, for every way of matching its pattern)
        if n in fq && isapp(e) && head(e) == "Simplify" && length(e) == 2
            v = ev(e[2], c)
            surely_has(c.K, v, intvar(c.K)) && return RuleFailed()
            env[Symbol(n)] = head_function(c.K, "Simplify")(c.K, v)
        else
            env[Symbol(n)] = ev(e, c)
        end
    end
    ev(as[2], Ctx(c.K, env, c.state, c.depth, c.free))
end
"u's value depends on x, seen quickly; false when that takes work"
surely_has(K::Kernel, u, x) = false
# the names n with FreeQ[n, x] in the condition of body = Condition[v, cond]
function _freeq_locals(body)
    (isapp(body) && head(body) == "Condition" && length(body) == 3) || return String[]
    cs = isapp(body[3]) && head(body[3]) == "And" ? args(body[3]) : Any[body[3]]
    String[g[2] for g in cs if isapp(g) && head(g) == "FreeQ" && length(g) == 3 && g[2] isa AbstractString && g[3] == "x"]
end
SPECIAL["With"] = (as, c) -> _with(as, c, false)
SPECIAL["Module"] = (as, c) -> _with(as, c, true)
SPECIAL["Condition"] = (as, c) -> guards_hold(Any[as[2]], c) ? ev(as[1], c) : RuleFailed()
# in a Module's body: u = e; ...; v
SPECIAL["Set"] = (as, c) -> c.env[Symbol(as[1])] = ev(as[2], c)
SPECIAL["CompoundExpression"] = (as, c) -> (v = nothing; for a in as; v = ev(a, c); end; v)
# Sum[u, {k, lo, hi}], lo and hi integers. k may be a Module local, a variable already in values
# computed with it: it is replaced there too.
SPECIAL["Sum"] = function (as, c::Ctx)
    K, k = c.K, Symbol(as[2][2])
    lo, hi = ev(as[2][3], c), ev(as[2][4], c)
    (isintnum(lo) && isintnum(hi)) || throw(OSRError("Sum: bounds that are not integers"))
    old = get(c.env, k, nothing)
    add(K, map(Int(numval(lo)):Int(numval(hi))) do i
        v = ev(as[1], Ctx(K, merge(c.env, Dict{Symbol,Any}(k => number(K, i))), c.state, c.depth, c.free))
        old !== nothing && _isexpr(K, old) && isleaf(old) ? subst(K, v, old, number(K, i)) : v
    end)
end

# ---- integrals in results

# no antiderivative: this rule does not lead to one, and the next is tried
FUNCS["CannotIntegrate"] = FUNCS["Unintegrable"] = (K, u, x) -> throw(NotIntegrated())
SPECIAL["IntHide"] = SPECIAL["Int"]
# whether an integral, IntHide[u, x], was found
SPECIAL["IntegralFreeQ"] = (as, c) -> try
    !has_int(c.K, ev(as[1], c))
catch err
    err isa NotIntegrated || rethrow()
    false
end
SPECIAL["IntSum"] = SPECIAL["IntTerm"] = (as, c) ->
    add(c.K, map(t -> _integral(c, t), terms(c.K, ev(as[1], c))))
function _integral(c::Ctx, u)
    w = int(c.state, u, c.depth + 1)
    w === nothing || return w
    keeps_partial(c.K) && !c.state.cycled || throw(NotIntegrated())
    x = intvar(c.K)                              # (partial results are of u without its constants)
    mul(c.K, [free_factors(c.K, u, x), inert_int(c.K, normal_integrand(c.K, nonfree_factors(c.K, u, x)))])
end

# Block[{$ShowSteps = False, ...}, body]: the body. RUBI has it in 4.7.5 #72 alone, to try an
# integral. The trials of one integration have BLOCK_TIME seconds between them; one that runs
# past what is left fails, and so do those after it.
const BLOCK_TIME = Ref(5.0)
SPECIAL["Block"] = function (as, c::Ctx)
    st = c.state
    st === nothing && return ev(as[2], c)
    st.block_left > 0 || throw(NotIntegrated())
    old, t0, known = st.deadline, time(), copy(st.done)
    st.deadline = min(old, t0 + st.block_left)
    try
        time_limited(() -> ev(as[2], c), c.K, st.block_left)
    catch err
        timed_out(c.K, err) && time() < old || rethrow()
        st.done = known                          # (failures of an integral cut off are not failures)
        throw(NotIntegrated())
    finally
        st.deadline = old
        st.block_left -= time() - t0
    end
end

# MatchQ[u, pattern] and MatchQ[u, Condition[pattern, test]]. A name in the pattern that the
# rule binds stands for its value, put in the pattern before it is compiled.
const _MATCHQ = IdDict{Any,Dict{Any,Any}}()
const _MATCHQ_LOCK = ReentrantLock()
_matchq_parts(p) = isapp(p) && head(p) == "Condition" ? (p[2], p[3]) : (p, nothing)
SPECIAL["MatchQ"] = function (as, c::Ctx)
    K = c.K
    p, test = _matchq_parts(as[2])
    vals = Dict{String,Any}(n => ev(n, c) for n in _outer_names(K, p))
    P = @lock _MATCHQ_LOCK begin
        ps = get!(() -> Dict{Any,Any}(), _MATCHQ, p)
        length(ps) > 1000 && empty!(ps)
        get!(() -> compile_pattern(K, pattern_form(K, _with_values(p, vals)), Set{Symbol}()), ps, (K, sort!(collect(vals); by = first)))
    end
    foreachmatch(K, P, prepare(K, expr(K, ev(as[1], c)))) do env
        (test === nothing || guards_hold(Any[test], Ctx(K, merge(c.env, env), c.state, c.depth, c.free))) || nothing
    end === true
end

# ---- other names for the same, and simple ones that the quadratic and binomial files use

for (a, b) in ("Greater" => "GtQ", "Less" => "LtQ", "GreaterEqual" => "GeQ", "LessEqual" => "LeQ", "Equal" => "EqQ",
               "Unequal" => "NeQ", "Numer" => "Numerator", "Denom" => "Denominator")
    FUNCS[a] = FUNCS[b]
end
@osrfunc Star(K, u, v) = mul(K, [u, v])
@osrfunc Dist(K, u, v, x...) = mul(K, [u, v])
@osrfunc OddQ(K, u) = isintnum(u) && isodd(numval(u))
@osrfunc EvenQ(K, u) = isintnum(u) && iseven(numval(u))

# Integrable without hypergeometric (Appell) functions, after SymJOSR's (structure.jl):
#    7 arguments, a, b, c, n, m, p, x:          (c x)^m (a + b x^n)^p (1.1.3.2)
#    8 arguments, a, b, c, d, n, p, q, x:       (a + b x^n)^p (c + d x^n)^q (1.1.2.3, 1.1.3.3)
#   10 arguments, a, b, c, d, e, m, n, p, q, x: (e x)^m (a + b x^n)^p (c + d x^n)^q (1.1.2.4, 1.1.3.4)
# An exponent that is no exact number is `missing` below, and no test on it holds.
_rq(u) = isexactnum(u) ? Rational{BigInt}(numval(u)) : missing
_IQ(ks...) = all(k -> !ismissing(k) && isinteger(k), ks)
_IGt0(k) = _IQ(k) && k > 0
@osrfunc function IntBinomialQ(K, as...)
    if length(as) == 7
        n, m, p = as[4:6]
        isintnum(p) && numval(p) > 0 && return true
        isexactnum(n) && isexactnum(m) && isexactnum(p) || return false
        n, m, p = numval(n), numval(m), numval(p)
        return _ints(n, 2p) || isinteger((m + 1) // n + p) || ((n == 2 || n == 4) && _ints(2m, 4p)) ||
            (n == 2 && isinteger(6p) && (isinteger(m) || isinteger(m - p)))
    end
    length(as) in (8, 10) || throw(OSRError("IntBinomialQ with $(length(as)) arguments"))
    a, b, c, d = as[1:4]
    # i (b c)^2 + j (b c)(a d) + k (a d)^2 is 0 (i = 0: j b c + k a d)
    bc, ad = mul(K, [b, c]), mul(K, [a, d])
    Z(j, k) = isazero(K, add(K, [mul(K, [number(K, j), bc]), mul(K, [number(K, k), ad])]))
    Z(i, j, k) = isazero(K, add(K, [mul(K, [number(K, i), bc, bc]), mul(K, [number(K, j), bc, ad]), mul(K, [number(K, k), ad, ad])]))
    if length(as) == 8
        n, p, q = map(_rq, as[5:7])
        return _IQ(p, q) || _IGt0(p) || _IGt0(q) ||
            (isequal(n, 2) || isequal(n, 4)) && (_IQ(p, 4q) || _IQ(4p, q)) ||
            isequal(n, 2) && (_IQ(2p, 2q) || _IQ(3p, q) && Z(1, 3) || _IQ(p, 3q) && Z(3, 1)) ||
            isequal(n, 3) && (_IQ(p + 1 // 3, q) || _IQ(q + 1 // 3, p)) ||
            isequal(n, 3) && (_IQ(p + 2 // 3, q) || _IQ(q + 2 // 3, p)) && Z(1, 1)
    end
    m, n, p, q = map(_rq, as[6:9])
    _IQ(p, q) || _IGt0(p) || _IGt0(q) ||
        isequal(n, 2) && (_IQ(m, 2p, 2q) || _IQ(2m, p, 2q) || _IQ(2m, 2p, q)) ||
        isequal(n, 4) && (_IQ(m, p, 2q) || _IQ(m, 2p, q)) ||
        isequal(n, 2) && _IQ(m / 2, p + 1 // 3, q) && (Z(1, 3) || Z(1, -9)) ||
        isequal(n, 2) && _IQ(m / 2, q + 1 // 3, p) && (Z(3, 1) || Z(-9, 1)) ||
        isequal(n, 3) && _IQ((m - 1) / 3, q, p - 1 // 2) && (Z(1, -4) || Z(1, 8) || Z(1, -20, -8)) ||
        isequal(n, 3) && _IQ((m - 1) / 3, p, q - 1 // 2) && (Z(4, -1) || Z(8, 1) || Z(8, 20, -1)) ||
        isequal(n, 3) && (_IQ(m, q, 3p) || _IQ(m, p, 3q)) && Z(1, 1) ||
        isequal(n, 3) && (_IQ((m + 2) / 3, p + 2 // 3, q) || _IQ((m + 2) / 3, q + 2 // 3, p)) ||
        isequal(n, 3) && (_IQ(m / 3, p + 1 // 3, q) || _IQ(m / 3, q + 1 // 3, p))
end

# ---- how simple a square root is (the elliptic integrals choose a form by it)

fractionalfactor(K, u) = isnum(u) ? !(numval(u) isa Real) : (isprod(u) || ispow(u)) &&
    any(((b, e),) -> (isexactnum(e) && !isintnum(e)) || fractionalfactor(K, b), isprod(u) ? factorpairs(u) : (base_exp(K, u),))
@osrfunc FractionalPowerFactorQ(K, u) = fractionalfactor(K, u)
@osrfunc NiceSqrtQ(K, u) = isexactnum(u) ? numval(u) > 0 : !fractionalfactor(K, rt(K, u, 2))
function simplersqrtq(K, u, v)
    neg0(a) = (r = realvalue(K, a); r !== nothing && r < 0)
    neg0(u) == neg0(v) || return neg0(v)
    su, sv = rt(K, u, 2), rt(K, v, 2)
    for simple in (isintnum, isexactnum)
        simple(su) && return !simple(sv) || numval(su) < numval(sv)
        simple(sv) && return false
    end
    posq(K, u) == posq(K, v) || return posq(K, u)
    a, b = leafcount(K, su), leafcount(K, sv)
    a == b ? isless(_termkey(K, su), _termkey(K, sv)) : a < b    # (Mathematica: its order of expressions)
end
@osrfunc SimplerSqrtQ(K, u, v) = simplersqrtq(K, u, v)
@osrfunc LeafCount(K, u) = number(K, leafcount(K, u))

# (d + e x)^m (a + b x + c x^2)^p is integrable without Appell functions
@osrfunc function IntQuadraticQ(K, a, b, c, d, e, m, p, x)
    (isintnum(p) || (isintnum(m) && numval(m) > 0)) && return true
    isexactnum(m) && isexactnum(p) || return false
    m, p = numval(m), numval(p)
    (_ints(2m, 2p) || _ints(m, 4p)) && return true
    _ints(m, p + 1 // 3) || return false
    n(k, us...) = mul(K, [number(K, k), us...])
    q = add(K, [n(1, c, c, d, d), n(-1, b, c, d, e)])
    isazero(K, add(K, [q, n(1, b, b, e, e), n(-3, a, c, e, e)])) ||
        isazero(K, add(K, [q, n(-2, b, b, e, e), n(9, a, c, e, e)]))
end
# quotient + remainder/v
@osrfunc PolynomialDivide(K, u, v, x) = ((q, r) = divrem(K, u, v, x); add(K, [q, mul(K, [r, inv_(K, v)])]))
function monomialq(K, u, x)
    has(u, x) || return false
    w = nonfree_factors(K, u, x)
    isequal(w, x) || (ispow(w) && ((b, e) = base_exp(K, w); isequal(b, x) && !has(e, x)))
end
@osrfunc MonomialQ(K, u, x) = _all(v -> monomialq(K, v, x), u)
