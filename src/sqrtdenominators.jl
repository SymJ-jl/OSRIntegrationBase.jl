# ExpandIntegrand of an integrand with a sum with a square root in its denominator, after
# SymJOSR's (utilities.jl): RUBI's rule for 1/(a x^n + b Sqrt[c + d x^(2n)]), and SymJOSR's
# for N/(A + β Sqrt[Q]) with A free of x and Q quadratic (1.3.2 #649, #721, ...).

# u has a function of x, or a power with x in its exponent
transcendental_in_x(K, u, x) =
    isfn(u) ? has(u, x) :
    issum(u) ? any(t -> transcendental_in_x(K, t, x), terms(K, u)) :
    (isprod(u) || ispow(u)) ? any(((b, e),) -> has(e, x) || transcendental_in_x(K, b, x),
                                  isprod(u) ? factorpairs(u) : (base_exp(K, u),)) : false

# u's factors as (base, exponent) pairs, and its number
_pairs(K, u) = isprod(u) ? (coef(u), collect(factorpairs(u))) : ispow(u) ? (1, [base_exp(K, u)]) : nothing
_negint(e) = isintnum(e) && numval(e) < 0
# r = Q^(1/2): Q, else nothing
_sqrt_base(K, r) = ispow(r) && ((b, e) = base_exp(K, r); isnum(e) && numval(e) == 1 // 2) ? b : nothing

# b = a x^n + β sqrt(c + d x^(2n)) (a, β, c, d, n free of x, c and n not 0): 1/b rationalized,
# (a x^n - β sqrt(c + d x^(2n)))/(-β^2 c + (a^2 - β^2 d) x^(2n)); else nothing
function _sqrt_binomial_inverse(K, b, x)
    ts = terms(K, b)
    length(ts) == 2 || return nothing
    for (t1, t2) in ((ts[1], ts[2]), (ts[2], ts[1]))
        m = monomial(K, t1, x)
        (m === nothing || isazero(K, m[2])) && continue
        a, n = m
        β, r = free_factors(K, t2, x), nonfree_factors(K, t2, x)
        q = _sqrt_base(K, r)
        q === nothing && continue
        ms = issum(q) ? monomials(K, q, x) : nothing
        (ms === nothing || length(ms) != 2) && continue
        i0 = findfirst(p -> isazero(K, p[1]), ms)
        i0 === nothing && continue
        c, (j, d) = ms[i0][2], ms[3-i0]
        isazero(K, sub(K, j, mul(K, [number(K, 2), n]))) || continue
        xn, x2n = pow(K, x, n), pow(K, x, j)
        num = sub(K, mul(K, [a, xn]), mul(K, [β, r]))
        den = add(K, [neg(K, mul(K, [β, β, c])), mul(K, [sub(K, mul(K, [a, a]), mul(K, [β, β, d])), x2n])])
        return mul(K, [num, inv_(K, den)])
    end
    nothing
end
# RUBI's ExpandIntegrand[u_./(a_.*x_^n_ + b_.*Sqrt[c_ + d_.*x_^j_]), x] (EqQ[j, 2n]), and the
# result expanded again; a negative integer power of such a sum is rationalized factor by
# factor (1/(2x + sqrt(x^2 + 1))^2 is (2x - sqrt(x^2 + 1))^2/(3x^2 - 1)^2). u with each such
# factor rationalized, or nothing.
function rationalize_sqrt_denominator(K, u, x)
    p = _pairs(K, u)
    p === nothing && return nothing
    c, ps = p
    changed, out = false, Any[number(K, c)]
    for (b, e) in ps
        r = issum(b) && _negint(e) ? _sqrt_binomial_inverse(K, b, x) : nothing
        if r === nothing
            push!(out, pow(K, b, e))
        else
            changed = true
            push!(out, pow(K, r, neg(K, e)))
        end
    end
    changed ? mul(K, out) : nothing
end

# u = N/b^k (k = 1, 2, ...) with one factor b = A + β sqrt(Q), A and β free of x and A not 0,
# Q quadratic in x: (N/b^(k-1), b, A, β, Q), or nothing
function _root_denominator(K, u, x)
    p = _pairs(K, u)
    p === nothing && return nothing
    found = nothing
    for (b, e) in p[2]
        (issum(b) && _negint(e)) || continue
        xs = [t for t in terms(K, b) if has(t, x)]
        length(xs) == 1 || continue
        t = only(xs)
        β, r = free_factors(K, t, x), nonfree_factors(K, t, x)
        Q = _sqrt_base(K, r)
        Q === nothing && continue
        cs = polycoeffs(K, Q, x)
        (cs !== nothing && length(cs) == 3 && all(c -> isfree(c, x), cs)) || continue
        found === nothing || return nothing
        found = (b, sub(K, b, t), β, Q)
    end
    found === nothing ? nothing : (mul(K, [u, found[1]]), found...)
end
# x0 when A^2 - β^2 Q = -β^2 d (x - x0)^2, else nothing
function _double_root(K, A, β, Q, x)
    c0, c1, c2 = polycoeffs(K, Q, x)
    x0 = mul(K, [neg(K, c1), inv_(K, mul(K, [number(K, 2), c2]))])
    isazero(K, sub(K, mul(K, [A, A]), mul(K, [β, β, subst(K, Q, x, x0)]))) ? x0 : nothing
end
# SymJOSR's N/(A + β sqrt(Q)): first the numerator's terms, each over the denominator (x/(1 +
# sqrt(1 - x^2)) has a substitution; rationalized it gives log(x) + atanh(sqrt(1 - x^2)), which
# jumps by πi at 0); else the denominator rationalized, (A - β sqrt(Q))/(A^2 - β^2 Q), but not
# when A^2 - β^2 Q is a square, or N an odd power of x and Q even. The expansion, or nothing.
function expand_root_denominator(K, u, x)
    d = _root_denominator(K, u, x)
    (d === nothing || transcendental_in_x(K, u, x)) && return nothing
    N, b, A, β, Q = d
    M = expand(K, N)
    issum(M) && return add(K, [mul(K, [t, inv_(K, b)]) for t in terms(K, M)])
    has(N, x) || _double_root(K, A, β, Q, x) === nothing || return nothing
    m = monomial(K, N, x)
    m !== nothing && isintnum(m[2]) && numval(m[2]) > 0 && isodd(numval(m[2])) &&
        isazero(K, polycoeffs(K, Q, x)[2]) && return nothing
    de = expand(K, sub(K, mul(K, [A, A]), mul(K, [β, β, Q])))
    isazero(K, de) && return nothing
    v = mul(K, [N, sub(K, A, mul(K, [β, pow(K, Q, number(K, 1 // 2))])), inv_(K, de)])
    w = try expand_integrand(K, v, x) catch err; err isa OSRError || rethrow(); v end
    w
end

# Not a rule of RUBI's but SymJOSR's (integration.jl), for a kernel's after_rules: for b = A +
# β sqrt(Q), Q quadratic, with A^2 - β^2 Q = -β^2 d (x - x0)^2, ∫ dx/b = (1/β) ∫ dx/sqrt(Q) -
# (x - x0)/b, with no pole at x0 where 1/b has none (rationalized, 1/(1 + sqrt(1 - x^2)) gives
# sqrt(1 - x^2)/x - 1/x; expand_root_denominator leaves these here). Only c/b, c free of x:
# SymJOSR's f/b by parts, for f = asin(x) and the like, needs derivatives the base does not
# take. The antiderivative, or nothing.
function root_denominator_int(K, st, u, depth)
    x = intvar(K)
    d = _root_denominator(K, u, x)
    d === nothing && return nothing
    f, b, A, β, Q = d
    has(f, x) && return nothing
    x0 = _double_root(K, A, β, Q, x)
    x0 === nothing && return nothing
    w = int(st, inv_(K, pow(K, Q, number(K, 1 // 2))), depth + 1)
    w === nothing && return nothing
    mul(K, [f, sub(K, mul(K, [w, inv_(K, β)]), mul(K, [sub(K, x, x0), inv_(K, b)]))])
end
