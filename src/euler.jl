# Not a rule of RUBI's but SymJOSR's (euler.jl), for a kernel's after_rules: u rational in x
# and sqrt(Q), Q quadratic, with C + D sqrt(Q) in its denominator (C, D polynomials), when no
# rule integrates it (1.3.2 #650, #858): u is (A C - B D Q)/N + (B C - A D) Q/(N sqrt(Q)), N =
# C^2 - D^2 Q, with the conjugate; or one of the Euler substitutions (RUBI's
# EulerIntegrandQ/FunctionOfSquareRootOfQuadratic, IntegrationUtilityFunctions.m) makes it a
# rational function. Both give functions with the right derivative that can jump where u is
# regular: the conjugate's N can have a real zero that C + D sqrt(Q) has not (1/(1 + x +
# sqrt(1 + x^2)) gets log(x) + atanh(sqrt(1 + x^2)), off by πi/2 across 0). So the conjugate
# is for when it adds no such zero, as in RUBI's answers, and the substitution otherwise.

_halfint(e) = isnum(e) && (v = numval(e); v isa Rational && denominator(v) == 2)
# the radicands, with x, of the half-integer powers in u
function _sqrt_radicands!(out, K, u, x)
    has(u, x) || return out
    if issum(u)
        foreach(t -> _sqrt_radicands!(out, K, t, x), terms(K, u))
    elseif isprod(u) || ispow(u)
        for (b, e) in (isprod(u) ? factorpairs(u) : (base_exp(K, u),))
            _halfint(e) && has(b, x) && push!(out, b)
            _sqrt_radicands!(out, K, b, x)
        end
    elseif isfn(u)
        isfn(u, :sqrt) && push!(out, only(fnargs(u)))
        foreach(a -> _sqrt_radicands!(out, K, a, x), fnargs(u))
    end
    out
end
# SquareRootOfQuadraticSubst[u, vv, xx, x]: u with Q^(k/2) as vv^k, and x as xx
function _srq_subst(K, u, Q, vv, xx, x)
    has(u, x) || return u
    isequal(u, x) && return xx
    s(w) = _srq_subst(K, w, Q, vv, xx, x)
    p(b, e) = isequal(b, Q) && _halfint(e) ? pow(K, vv, number(K, 2numval(e))) : pow(K, s(b), e)
    issum(u) && return add(K, map(s, terms(K, u)))
    isprod(u) && return mul(K, vcat([number(K, coef(u))], [p(b, e) for (b, e) in factorpairs(u)]))
    ispow(u) && return p(base_exp(K, u)...)
    isfn(u, :sqrt) && isequal(only(fnargs(u)), Q) && return vv
    isfn(u) && return fncall(K, fnname(u), map(s, fnargs(u)))
    u
end

# (A, B, C, D, N, Q): u = (A + B sqrt(Q))/(C + D sqrt(Q)), N = C^2 - D^2 Q; or nothing
function _mixed_root_parts(K, u, x)
    (isprod(u) || ispow(u)) && leafcount(K, u) <= 150 || return nothing
    qs = unique(_sqrt_radicands!(Any[], K, u, x))
    length(qs) == 1 || return nothing
    Q = only(qs)
    cs = polycoeffs(K, Q, x)
    (cs !== nothing && length(cs) == 3 && all(c -> !has(c, x), cs)) || return nothing
    c0, c1, c2 = cs
    isazero(K, expand(K, sub(K, mul(K, [c1, c1]), mul(K, [number(K, 4), c0, c2])))) && return nothing
    s = symbol(K, Symbol("Euler#s"))
    v = _srq_subst(K, u, Q, s, x, x)
    isempty(_sqrt_radicands!(Any[], K, v, x)) || return nothing
    n, d = numer_denom(K, cancel(K, v))
    (has(d, s) && has(d, x) && polycoeffs(K, n, x) !== nothing && polycoeffs(K, d, x) !== nothing) ||
        return nothing
    # a polynomial in s as (even part, odd part/s), with s^2 = Q
    function parts(p)
        cs = polycoeffs(K, expand(K, p), s)
        cs === nothing && return nothing
        part(i0) = expand(K, add(K, Any[mul(K, [cs[i], pow(K, Q, number(K, (i - i0) ÷ 2))])
                                         for i in i0:2:length(cs)]))
        part(1), part(2)
    end
    ab, cd = parts(n), parts(d)
    (ab === nothing || cd === nothing || any(t -> isazero(K, t), cd)) && return nothing
    N = expand(K, sub(K, mul(K, [cd[1], cd[1]]), mul(K, [cd[2], cd[2], Q])))
    isazero(K, N) ? nothing : (ab..., cd..., N, Q)
end

# the roots of a polynomial without multiple roots (coefficients from the lowest degree), by
# the Durand-Kerner iteration; nothing if it doesn't converge
function _poly_roots(cs::Vector{Float64})
    cs = cs ./ cs[end]
    n = length(cs) - 1
    n == 0 && return ComplexF64[]
    ρ = 1 + maximum(abs, cs[1:n])^(1 / n)
    z = [ρ * (0.4 + 0.9im)^k for k in 0:n-1]
    for _ in 1:500
        δ = 0.0
        for i in 1:n
            h = evalpoly(z[i], cs) / prod(z[i] - z[j] for j in 1:n if j != i; init = 1.0 + 0im)
            isfinite(h) || return nothing
            z[i] -= h
            δ = max(δ, abs(h) / (1 + abs(z[i])))
        end
        δ < 1e-13 && return z
    end
    nothing
end
# every real zero of N = C^2 - D^2 Q with Q > 0 is one of C + D sqrt(Q); false too if that
# can't be told: with symbols other than x, or if the roots aren't found (N is not factored
# here, so a multiple root is one not found)
function _conjugate_is_regular(K, C, D, N, Q, x)
    n = symname(x)
    all(p -> leaves!(Set{Symbol}(), K, p) ⊆ Set([n]), (C, D, Q)) || return false
    val(p, z) = real(value(K, p, Dict(n => z), Float64))
    cs = polycoeffs(K, N, x)
    cs === nothing && return false
    fs = Float64[val(c, 0.0) for c in cs]
    all(isfinite, fs) || return false
    zs = _poly_roots(fs)
    zs === nothing && return false
    for z in zs
        abs(imag(z)) < 1e-7 * (1 + abs(z)) || continue
        q = val(Q, real(z))
        q > 1e-9 || continue
        c, d = val(C, real(z)), val(D, real(z)) * sqrt(q)
        abs(c + d) < 1e-5 * (abs(c) + abs(d)) || return false
    end
    true
end

# The Euler substitution for Q = a + b x + c x^2: (sqrt(Q) and x in terms of t, written x;
# dx/dt/2; t in terms of x)
function _euler_substitution(K, Q, x)
    a, b, c = polycoeffs(K, Q, x)
    n2, sq = number(K, 2), pow(K, Q, number(K, 1 // 2))
    x2 = pow(K, x, n2)
    if posq(K, c)
        s = rt(K, c, 2)
        n = add(K, [mul(K, [a, s]), mul(K, [b, x]), mul(K, [s, x2])])
        r = add(K, [b, mul(K, [n2, s, x])])
        return (mul(K, [n, inv_(K, r)]), mul(K, [sub(K, x2, a), inv_(K, r)]),
                mul(K, [n, pow(K, r, number(K, -2))]), add(K, [mul(K, [s, x]), sq]))
    end
    if posq(K, a)
        s = rt(K, a, 2)
        n = add(K, [mul(K, [c, s]), neg(K, mul(K, [b, x])), mul(K, [s, x2])])
        r = sub(K, c, x2)
        return (mul(K, [n, inv_(K, r)]), mul(K, [sub(K, mul(K, [n2, s, x]), b), inv_(K, r)]),
                mul(K, [n, pow(K, r, number(K, -2))]), mul(K, [sub(K, sq, s), inv_(K, x)]))
    end
    s = rt(K, sub(K, mul(K, [b, b]), mul(K, [number(K, 4), a, c])), 2)
    r = sub(K, c, x2)
    (neg(K, mul(K, [s, x, inv_(K, r)])),
     neg(K, mul(K, [add(K, [mul(K, [b, c]), mul(K, [c, s]), mul(K, [sub(K, s, b), x2])]), inv_(K, mul(K, [n2, c, r]))])),
     neg(K, mul(K, [s, x, pow(K, r, number(K, -2))])),
     mul(K, [n2, c, sq, inv_(K, add(K, [b, neg(K, s), mul(K, [n2, c, x])]))]))
end
# (v, t): ∫ u dx = ∫ v dt, with v written in x. The powers in a denominator are kept, for the
# rules for (a + b x + c x^2)^p (SymJOSR: 1.3.2 #598's cube multiplied out is not integrated).
function _euler_rational(K, u, Q, x)
    vv, xx, J, t = _euler_substitution(K, Q, x)
    num, den = Any[number(K, 2), J], Any[one_(K)]
    c, ps = isprod(u) ? (coef(u), factorpairs(u)) : (1, (base_exp(K, u),))
    push!(num, number(K, c))
    for (b, e) in ps
        if issum(b) && isintnum(e) && numval(e) < -1
            n, d = numer_denom(K, cancel(K, _srq_subst(K, b, Q, vv, xx, x)))
            push!(num, pow(K, d, neg(K, e)))
            push!(den, pow(K, n, neg(K, e)))
        else
            push!(num, _srq_subst(K, pow(K, b, e), Q, vv, xx, x))
        end
    end
    mul(K, [cancel(K, mul(K, num)), inv_(K, mul(K, den))]), t
end

# the antiderivative, or nothing
function mixed_root_int(K, st, u, depth)
    x = intvar(K)
    p = _mixed_root_parts(K, u, x)
    p === nothing && return nothing
    A, B, C, D, N, Q = p
    if _conjugate_is_regular(K, C, D, N, Q, x)
        iN = inv_(K, N)
        r = int(st, cancel(K, mul(K, [expand(K, sub(K, mul(K, [A, C]), mul(K, [B, D, Q]))), iN])), depth + 1)
        r === nothing && return nothing
        w = int(st, mul(K, [cancel(K, mul(K, [expand(K, mul(K, [sub(K, mul(K, [B, C]), mul(K, [A, D])), Q])), iN])),
                            pow(K, Q, number(K, -1 // 2))]), depth + 1)
        return w === nothing ? nothing : add(K, [r, w])
    end
    v, t = _euler_rational(K, u, Q, x)
    w = int(st, v, depth + 1)
    w === nothing ? nothing : subst(K, w, x, t)
end
