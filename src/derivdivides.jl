# DerivativeDivides, Divides and EasyDQ (IntegrationUtilityFunctions.m, after SymJOSR's
# utilities.jl and structure.jl): 9.3's substitutions Int[u y' f(y)] = Subst[Int[f(x)], x, y]
# ask whether u/y' is free of x.

# q's values at two points (x and the other symbols generic), or nothing if one can't be had
function _two_values(K, q, x)
    n = symname(x)
    names = push!(leaves!(Set{Symbol}(), K, q), n)
    env = Dict{Symbol,Any}(k => ComplexF64(v) for (k, v) in _point(names, 1))
    vs = ComplexF64[]
    for z in (0.43 + 0.29im, 0.71 - 0.13im)
        env[n] = z
        v = try value(K, q, env, Float64) catch err; err isa InterruptException && rethrow(); return nothing end
        isfinite(v) || return nothing
        push!(vs, v)
    end
    vs
end
# q is (numerically) not free of x: a quick test before cancel, which is slow on trig and
# algebraic expressions; inconclusive (false) when a value can't be had
_numerically_nonfree(K, q, x) = (vs = _two_values(K, q, x); vs !== nothing && abs(vs[1] - vs[2]) > 1e-6 * (1 + abs(vs[1])))
# q's values agree, small ones too: worth a simplify, which is slow, to show it is free of x
_numerically_constant(K, q, x) = (vs = _two_values(K, q, x); vs !== nothing && abs(vs[1] - vs[2]) <= 1e-6 * maximum(abs, vs))
# q, with no symbol but x, as the rational number it equals: its values at two points, in
# 256 bits, agree with one of denominator at most 10^4 to 50 digits; else nothing. (For what
# simplify can't show constant: 1.3.2 #876's quotient of sums of radicals is 2.)
function _rational_value(K, q, x)
    n = symname(x)
    leaves!(Set{Symbol}(), K, q) ⊆ Set([n]) || return nothing
    setprecision(BigFloat, 256) do
        r = nothing
        for z in (big(43) // 100 + big(29) // 100 * im, big(71) // 100 - big(13) // 100 * im)
            v = try value(K, q, Dict(n => Complex{BigFloat}(z)), BigFloat) catch err
                err isa InterruptException && rethrow(); return nothing end
            (isfinite(v) && abs(imag(v)) < big(10)^-50) || return nothing
            w = rationalize(BigInt, real(v); tol = big(10)^-40)
            (denominator(w) <= 10^4 && abs(real(v) - w) < big(10)^-50 * (1 + abs(w))) || return nothing
            r === nothing || r == w || return nothing
            r = w
        end
        number(K, numerator(r) // denominator(r))
    end
end

# EasyDQ[u, x]: u is easy to differentiate (RUBI's test before DerivativeDivides tries u as
# the y of u' y^m; without it the 9.3 rules differentiate and simplify every way of splitting
# a product). Its RationalFunctionExponents case is left out.
function easydq(K, u, x)
    (isfree(u, x) || isequal(u, x)) && return true
    binomial_parts(K, u, x) === nothing || return true
    if isprod(u)
        # (EasyDQ[u_.*x_^m_., x] is EasyDQ[u, x]: a power of x aside)
        nf = filter(f -> has(f, x) && !_xpower(K, f, x), factors(K, u))
        isempty(nf) && return true
        length(nf) == 1 && return easydq(K, only(nf), x)
        # a product of powers of linears
        return all(nf) do f
            ispow(f) ? ((b, e) = base_exp(K, f); linearq(K, b, x) && isfree(e, x)) : linearq(K, f, x)
        end
    elseif issum(u)
        return all(t -> easydq(K, t, x), terms(K, u))
    elseif ispow(u)
        b, e = base_exp(K, u)
        isfree(b, x) && return easydq(K, e, x)
        isfree(e, x) && return easydq(K, b, x)
        return false
    elseif isfn(u)
        as = fnargs(u)
        length(as) == 1 && return easydq(K, only(as), x)
        length(as) == 2 || return false
        isfree(as[1], x) && return easydq(K, as[2], x)
        isfree(as[2], x) && return easydq(K, as[1], x)
    end
    false
end
@osrfunc EasyDQ(K, u, x) = easydq(K, u, x)

# DerivativeDivides[y, u, x]: u/D[y, x] when it is free of x, else False; False when y is a
# multiple of x, is not easy to differentiate (EasyDQ), or is a polynomial and u is not one of
# degree one less. RUBI's test is Simplify[u/D[y, x]]: cancel does it for most, and simplify
# for a quotient whose values are the same.
@osrfunc function DerivativeDivides(K, y, u, x)
    isfree(cancel(K, mul(K, [y, inv_(K, x)])), x) && return false
    cy = polycoeffs(K, y, x)
    if cy !== nothing && all(c -> isfree(c, x), cy)
        cu = polycoeffs(K, u, x)
        (cu !== nothing && all(c -> isfree(c, x), cu) && length(cu) == length(cy) - 1) || return false
    else
        easydq(K, y, x) || return false
    end
    v = try derivative(K, y, x) catch err; err isa OSRError || rethrow(); return false end
    isazero(K, v) && return false
    q = mul(K, [u, inv_(K, v)])
    _numerically_nonfree(K, q, x) && return false
    c = cancel(K, q)
    isfree(c, x) && return c
    _numerically_constant(K, q, x) || return false
    c = simplify(K, q)
    isfree(c, x) && return c
    c = _rational_value(K, q, x)
    c === nothing ? false : c
end

# Divides[y, u, x]: u/y when it is free of x, else False (RUBI simplifies u/y: here a quotient
# that is numerically not free of x is rejected first, and the rest cancelled)
@osrfunc function Divides(K, y, u, x)
    q = mul(K, [u, inv_(K, y)])
    isfree(q, x) && return q
    _numerically_nonfree(K, q, x) && return false
    q = cancel(K, q)
    isfree(q, x) ? q : false
end
