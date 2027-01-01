# Partial fractions with roots of numbers in the coefficients, as 1.3.3 #14's quadratics have:
# 648 + 324·12^(1/3)(-1)^(k/3) x + 108 x^2 (1.3.1 #151-#157). The coefficients are computed in
# the field the roots generate, Q(g_1, ..., g_k), each number a vector of rationals over the
# products of powers of the g_i, so that each is in one form and a zero is seen as zero, as
# SymJ's apart does; cancel on such coefficients ran past the time limit.
#
# The generators: b^(1/q) for a rational b > 0 that is not a q-th power, with g^q = b, and
# the root of unity (-1)^(1/q), with i^2 = -1 (q = 2) or ω^2 = ω - 1 (q = 3, ω = e^(iπ/3)). A
# root of a negative number is (-1)^(1/q) |b|^(1/q), as the principal root is. Only q = 2
# and 3. The products of the generators' powers are a basis when the field has the degree
# their product has; when it does not (the roots are dependent), an inverse fails and
# nothing is done.

struct RadField{KT<:Kernel}
    K::KT
    gens::Vector{Any}                     # the generators, as the kernel's expressions
    keys::Vector{Tuple{Rational{BigInt},Int}}   # (b, q): b^(1/q), b = -1 for a root of unity
    degs::Vector{Int}
    # g_i^e for e in 0:2(deg - 1), over 1, g_i, ..., g_i^(deg - 1)
    pows::Vector{Vector{Vector{Rational{BigInt}}}}
end

# the generator for a number b^(1/q): its key, degree and g^deg over the lower powers
function _rad_gen(b::Rational{BigInt}, q::Int)
    if b == -1
        q == 2 && return (b, q), 2, Rational{BigInt}[-1, 0]       # i^2 = -1
        q == 3 && return (b, q), 2, Rational{BigInt}[-1, 1]       # ω^2 = -1 + ω
    elseif b > 0 && q in (2, 3)
        r = _rational_root(b, q)
        r === nothing || return nothing                           # (a q-th power)
        return (b, q), q, Rational{BigInt}[i == 1 ? b : 0 for i in 1:q]
    end
    nothing
end
function _rational_root(b::Rational{BigInt}, q)
    n, d = numerator(b), denominator(b)
    rn, rd = round(BigInt, BigFloat(n)^(1 / q)), round(BigInt, BigFloat(d)^(1 / q))
    rn^q == n && rd^q == d ? rn // rd : nothing
end

# u's roots of numbers, b^(p/q), as (b, q) with b > 0 or b = -1; false when u has a number
# this can't represent, a symbol other than x or a function
function _rad_collect!(out, K, u, x)
    if isnum(u)
        return numval(u) isa Union{Integer,Rational}
    elseif isequal(u, x)
        return true
    elseif issum(u)
        return all(t -> _rad_collect!(out, K, t, x), terms(K, u))
    elseif isprod(u) || ispow(u)
        isprod(u) && !(coef(u) isa Union{Integer,Rational}) && return false
        return all(isprod(u) ? factorpairs(u) : (base_exp(K, u),)) do (b, e)
            isexactnum(e) || return false
            isintnum(e) && return _rad_collect!(out, K, b, x)
            (isexactnum(b) && !has(b, x)) || return false
            q = denominator(numval(e))
            c = Rational{BigInt}(numval(b))
            c < 0 && push!(out, (Rational{BigInt}(-1), q))
            c == -1 || push!(out, (abs(c), q))
            true
        end
    end
    false
end

function RadField(K::Kernel, ks)
    keys, degs, gens, pows = Tuple{Rational{BigInt},Int}[], Int[], Any[], Vector{Vector{Rational{BigInt}}}[]
    for k in unique(ks)
        g = _rad_gen(k...)
        g === nothing && return nothing
        (key, d, top) = g
        push!(keys, key); push!(degs, d)
        push!(gens, pow(K, number(K, key[1]), number(K, 1 // key[2])))
        # powers 0 .. 2d - 2, each reduced with g^d = top
        ps = Vector{Rational{BigInt}}[]
        for e in 0:2d-2
            if e < d
                push!(ps, Rational{BigInt}[i == e + 1 ? 1 : 0 for i in 1:d])
            else
                prev = ps[end]                                    # g^(e-1); times g:
                v = vcat(Rational{BigInt}[0], prev[1:d-1])
                v .+= prev[d] .* top
                push!(ps, v)
            end
        end
        push!(pows, ps)
    end
    # (a number is a vector of this length, a product costs its cube)
    prod(degs; init = 1) <= 24 || return nothing
    RadField(K, gens, keys, degs, pows)
end

_rdim(F::RadField) = prod(F.degs; init = 1)
# the position of the basis element ∏ g_i^e_i (0-based exponents)
_ridx(F::RadField, es) = (i = 0; for (e, d) in zip(es, F.degs); i = i * d + e; end; i + 1)
function _rexps(F::RadField, i)
    es, i = zeros(Int, length(F.degs)), i - 1
    for j in length(F.degs):-1:1
        es[j] = i % F.degs[j]; i ÷= F.degs[j]
    end
    es
end

# the field's numbers, and the operations the partial fractions use (apart.jl)
struct RadNum
    v::Vector{Rational{BigInt}}
end
number(F::RadField, c) = RadNum(Rational{BigInt}[i == 1 ? Rational{BigInt}(c) : 0 for i in 1:_rdim(F)])
isazero(::RadField, a::RadNum) = all(iszero, a.v)
add(F::RadField, xs) = RadNum(reduce(+, (a.v for a in xs); init = zeros(Rational{BigInt}, _rdim(F))))
mul(F::RadField, xs) = foldl((a, b) -> _rmul(F, a, b), xs; init = number(F, 1))
function _rmul(F::RadField, a::RadNum, b::RadNum)
    out = zeros(Rational{BigInt}, _rdim(F))
    for i in eachindex(a.v), j in eachindex(b.v)
        (iszero(a.v[i]) || iszero(b.v[j])) && continue
        c = a.v[i] * b.v[j]
        ea, eb = _rexps(F, i), _rexps(F, j)
        # the product's power of each generator, over that generator's basis
        vs = [F.pows[k][ea[k]+eb[k]+1] for k in eachindex(F.degs)]
        for t in 1:_rdim(F)
            es = _rexps(F, t)
            w = c
            for k in eachindex(es)
                w *= vs[k][es[k]+1]
                iszero(w) && break
            end
            iszero(w) || (out[t] += w)
        end
    end
    RadNum(out)
end
function pow(F::RadField, a::RadNum, e::RadNum)
    n = Int(e.v[1])
    n < 0 && return pow(F, _rinv(F, a), number(F, -n))
    foldl((u, _) -> _rmul(F, u, a), 1:n; init = number(F, 1))
end
# the inverse, by solving a y = 1; throws when a is a zero divisor (the roots are dependent)
function _rinv(F::RadField, a::RadNum)
    n = _rdim(F)
    M = zeros(Rational{BigInt}, n, n)
    for j in 1:n
        M[:, j] = _rmul(F, a, RadNum(Rational{BigInt}[i == j ? 1 : 0 for i in 1:n])).v
    end
    RadNum(_rsolve(M, Rational{BigInt}[i == 1 ? 1 : 0 for i in 1:n]))
end
# y with M y = b, by Gaussian elimination; an OSRError when M is singular
function _rsolve(M, b)
    M, b, n = copy(M), copy(b), length(b)
    for j in 1:n
        p = findfirst(i -> !iszero(M[i, j]), j:n)
        p === nothing && throw(OSRError("radicals: dependent roots"))
        p += j - 1
        M[j, :], M[p, :] = M[p, :], M[j, :]
        b[j], b[p] = b[p], b[j]
        for i in 1:n
            (i == j || iszero(M[i, j])) && continue
            f = M[i, j] / M[j, j]
            M[i, :] .-= f .* M[j, :]
            b[i] -= f * b[j]
        end
    end
    [b[i] / M[i, i] for i in 1:n]
end
_c(::RadField, a::RadNum) = a

# u, with its roots those of F, as a number of F
function _to_rad(F::RadField, u)
    K = F.K
    isnum(u) && return number(F, numval(u))
    issum(u) && return add(F, [_to_rad(F, t) for t in terms(K, u)])
    ps = isprod(u) ? factorpairs(u) : (base_exp(K, u),)
    r = isprod(u) ? number(F, coef(u)) : number(F, 1)
    for (b, e) in ps
        if isintnum(e)
            r = _rmul(F, r, pow(F, _to_rad(F, b), number(F, numval(e))))
        else
            c, q = Rational{BigInt}(numval(b)), denominator(numval(e))
            p = numerator(numval(e))
            g = c == -1 ? _rgen(F, (c, q)) : _rgen(F, (abs(c), q))
            c < 0 && c != -1 && (g = _rmul(F, g, _rgen(F, (Rational{BigInt}(-1), q))))
            r = _rmul(F, r, pow(F, g, number(F, p)))
        end
    end
    r
end
function _rgen(F::RadField, key)
    k = findfirst(==(key), F.keys)
    es = zeros(Int, length(F.degs)); es[k] = 1
    v = zeros(Rational{BigInt}, _rdim(F)); v[_ridx(F, es)] = 1
    RadNum(v)
end
# a number of F as the kernel's expression: Σ c ∏ g_i^e_i
function _from_rad(F::RadField, a::RadNum)
    K = F.K
    ts = Any[]
    for i in eachindex(a.v)
        iszero(a.v[i]) && continue
        es = _rexps(F, i)
        push!(ts, mul(K, Any[number(K, a.v[i]), (pow(K, F.gens[k], number(K, e)) for (k, e) in enumerate(es) if e > 0)...]))
    end
    isempty(ts) ? zero_(K) : add(K, ts)
end

# u, rational in x with roots of numbers in its coefficients and no other symbol, in partial
# fractions over its denominator's own factors, as apart_given; nothing when that can't be done
function apart_radical(K, u, x; maxdeg = 24, maxsize = 400)
    treesize(K, u, maxsize) > maxsize && return nothing
    ks = Tuple{Rational{BigInt},Int}[]
    _rad_collect!(ks, K, u, x) || return nothing
    isempty(ks) && return nothing
    F = RadField(K, ks)
    F === nothing && return nothing
    n, d = numer_denom(K, u)
    has(d, x) || return nothing
    try
        cn = polycoeffs(K, expand(K, n), x)
        (cn === nothing || any(c -> has(c, x), cn)) && return nothing
        N = Any[_to_rad(F, c) for c in cn]
        c, fs = Any[number(F, 1)], Tuple{Any,Int}[]
        for (b, e) in (isprod(d) ? factorpairs(d) : (base_exp(K, d),))
            if !has(b, x)
                push!(c, _to_rad(F, pow(K, b, e)))
                continue
            end
            (isintnum(e) && numval(e) > 0) || return nothing
            f = polycoeffs(K, expand(K, b), x)
            (f === nothing || any(a -> has(a, x), f) || length(f) < 2) && return nothing
            push!(fs, (Any[_to_rad(F, a) for a in f], Int(numval(e))))
        end
        isprod(d) && push!(c, number(F, coef(d)))
        sum(((f, k),) -> (length(f) - 1) * k, fs) <= maxdeg || return nothing
        r = _apart_given(F, N, mul(F, c), fs)
        r === nothing && return nothing
        Q, parts = r
        back(p) = _poly(K, [_from_rad(F, a) for a in p], x)
        ts = Any[]
        _deg(F, Q) >= 0 && append!(ts, terms_of(K, back(Q)))
        for (f, j, b) in parts
            push!(ts, mul(K, [back(b), pow(K, back(f), number(K, -j))]))
        end
        length(ts) >= 2 || return nothing
        v = add(K, ts)
        _same_values(K, u, v, x) ? v : nothing
    catch err
        err isa OSRError || rethrow()
        nothing
    end
end
