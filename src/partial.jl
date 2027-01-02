# Integrals that cancel. A sum's terms may have no elementary antiderivative and the sum have
# one: RUBI integrates x/cosh(x)^(3/2) and x sqrt(cosh(x)) by parts (6.2.1 #71), keeps what it
# can't integrate as an inert integral, and the two cancel. So, for a kernel with keeps_partial,
# an integrand that no rule integrates gives Int(u), and the first rule result that left an
# integral in it is kept as its partial result. A rule result with integrals in it has them
# replaced by their partial results, up to 8 rounds. It is taken only if none is left, or if
# those left have coefficient zero.

inert_int(K, u) = fncall(K, :Int, [u, intvar(K)])
function _ints!(out, K, u)
    if isfn(u, :Int)
        any(v -> isequal(v, u), out) || push!(out, u)
    elseif isfn(u)
        foreach(a -> _ints!(out, K, a), fnargs(u))
    elseif issum(u)
        foreach(t -> _ints!(out, K, t), terms(K, u))
    elseif isprod(u) || ispow(u)
        foreach(((b, e),) -> (_ints!(out, K, b); _ints!(out, K, e)), isprod(u) ? factorpairs(u) : (base_exp(K, u),))
    end
    out
end
has_int(K, u) = _isexpr(K, u) && !isempty(_ints!([], K, u))

# u with each integral replaced by f(integral)
function _map_ints(f, K, u)
    isfn(u, :Int) && return f(u)
    has_int(K, u) || return u
    g(w) = _map_ints(f, K, w)
    issum(u) && return add(K, map(g, terms(K, u)))
    isprod(u) && return mul(K, [number(K, coef(u)); [pow(K, g(b), g(e)) for (b, e) in factorpairs(u)]])
    ispow(u) && return ((b, e) = base_exp(K, u); pow(K, g(b), g(e)))
    fncall(K, fnname(u), map(g, fnargs(u)))
end

function fill_partials(st, v)
    K = st.rules.K
    isempty(st.partial) && return nothing
    for _ in 1:8
        any(n -> haskey(st.partial, fnargs(n)[1]), _ints!([], K, v)) || return _zero_ints(K, v)
        v = _map_ints(n -> get(st.partial, fnargs(n)[1], n), K, v)
        has_int(K, v) || return v
    end
end
# v without its integrals when each one's coefficient is zero, which its form need not show
function _zero_ints(K, v)
    ns = _ints!([], K, v)
    ts = [fresh(K, "I") for _ in ns]
    w = _map_ints(n -> ts[findfirst(m -> isequal(m, n), ns)], K, v)
    for t in ts
        c = derivative(K, w, t)
        !has(c, t) && isazero(K, c) || return nothing
    end
    foldl((w, t) -> subst(K, w, t, zero_(K)), ts; init = w)
end

# A sum whose terms share a radical factor, f^p with p not an integer and f a sum, as the
# factor, to its least power in the terms, times the sum of the rest: no rule integrates
# 1/sqrt(E^x + x) or E^x/sqrt(E^x + x), and 9.3 #8 integrates (1 + E^x) (E^x + x)^(-1/2)
# (2.3 #744-#756; SymJOSR's partial integrals cancel). For a kernel's after_rules: the
# antiderivative, or nothing.
function common_radical_int(K, st, u, depth)
    issum(u) || return nothing
    x = intvar(K)
    ts = terms(K, u)
    pairs(t) = isprod(t) ? factorpairs(t) : ispow(t) ? [base_exp(K, t)] : Any[]
    # the radical bases of the first term, with the least power of each in all the terms
    cands = [(b, numval(e)) for (b, e) in pairs(ts[1]) if issum(b) && has(b, x) && isexactnum(e) && !isinteger(numval(e))]
    common = Any[]
    for (b, p) in cands
        ok = true
        for t in ts[2:end]
            k = findfirst(((c, e),) -> isequal(c, b) && isexactnum(e) && isinteger(numval(e) - p), pairs(t))
            k === nothing && (ok = false; break)
            p = min(p, numval(pairs(t)[k][2]))
        end
        ok && push!(common, pow(K, b, number(K, p)))
    end
    isempty(common) && return nothing
    f = mul(K, common)
    rest = cancel(K, add(K, [mul(K, [t, inv_(K, f)]) for t in ts]))
    (issum(rest) || issum(numer_denom(K, rest)[1])) || return nothing
    int(st, mul(K, [rest, f]), depth + 1)
end
