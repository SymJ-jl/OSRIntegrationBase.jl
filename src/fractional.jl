# RUBI's general substitution for fractional powers of a linear function
# (IntegrationUtilityFunctions.m, RUBI 4.16.1, after SymJOSR's fractional.jl), for 9.3 #34:
#   Int[u, x] := With[{lst = SubstForFractionalPowerOfLinear[u, x]},
#     lst[[2]] lst[[4]] Subst[Int[lst[[1]], x], x, lst[[3]]^(1/lst[[2]])] /;
#     Not[FalseQ[lst]] && SubstForFractionalPowerQ[u, lst[[3]], x]]

# u as (base, exponent) when it is a power with a rational exponent that is not an integer,
# sqrt(b) included; else nothing
function _fractional_power(K, u)
    isfn(u, :sqrt) && return (only(fnargs(u)), 1 // 2)
    ispow(u) || return nothing
    b, e = base_exp(K, u)
    isnum(e) && (v = numval(e); v isa Rational && denominator(v) != 1) ? (b, v) : nothing
end
_same(K, u, v) = isequal(u, v) || isazero(K, sub(K, u, v))

# u with f applied to each of its parts (see _parts in linear.jl)
function _map_parts(K, f, u)
    issum(u) && return add(K, map(f, terms(K, u)))
    isprod(u) && return mul(K, map(f, factors(K, u)))
    ispow(u) && return ((b, e) = base_exp(K, u); pow(K, f(b), f(e)))
    isfn(u) && return fncall(K, fnname(u), map(f, fnargs(u)))
    u
end

# FractionalPowerOfLinear[u, n, v, x]: (n, v) with n the least common multiple of n and the
# denominators of u's fractional powers of the linear v (false: not yet found); false when u
# has a fractional power of another linear function, or calculus
function _fractional_power_of_linear(K, u, n, v, x)
    has(u, x) || return (n, v)
    isequal(u, x) && return (n, v)
    _calculusq(u) && return false
    fp = _fractional_power(K, u)
    if fp !== nothing && linearq(K, fp[1], x) && (v === false || _same(K, fp[1], v))
        return (lcm(denominator(fp[2]), n), fp[1])
    end
    lst = (n, v)
    for p in _parts(K, u)
        lst = _fractional_power_of_linear(K, p, lst..., x)
        lst === false && return false
    end
    lst
end

# SubstForFractionalPower[u, v, n, w, x]: u with v^(m/n) as x^m, and x as w
function _subst_for_fractional_power(K, u, v, n, w, x)
    isequal(u, x) && return w
    has(u, x) || return u
    fp = _fractional_power(K, u)
    fp !== nothing && _same(K, fp[1], v) && return pow(K, x, number(K, n * fp[2]))
    _map_parts(K, p -> _subst_for_fractional_power(K, p, v, n, w, x), u)
end

# SubstForFractionalPowerOfLinear[u, x]: for u with fractional powers of a + b x, the least
# common denominator n of their exponents, the integrand in t = (a + b x)^(1/n) (written in
# x), a + b x and the constant factor: {v, n, a + b x, c}, with Int[u, x] = n c Subst[Int[v,
# x], x, (a + b x)^(1/n)]; else False
@osrfunc function SubstForFractionalPowerOfLinear(K, u, x)
    lst = _fractional_power_of_linear(K, u, 1, false, x)
    (lst === false || lst[2] === false) && return false
    n, l = lst
    a, b = coefficient(K, l, x, number(K, 0)), coefficient(K, l, x, number(K, 1))
    w = add(K, [neg(K, mul(K, [a, inv_(K, b)])), mul(K, [pow(K, x, number(K, n)), inv_(K, b)])])
    tmp = simplify(K, mul(K, [pow(K, x, number(K, n - 1)), _subst_for_fractional_power(K, u, l, n, w, x)]))
    Any[nonfree_factors(K, tmp, x), number(K, n), l, mul(K, [free_factors(K, tmp, x), inv_(K, b)])]
end

# SubstForFractionalPowerQ[u, v, x]: the substitution x = v^(1/n) leaves each fractional power
# of u a power of a function of v
function _subst_for_fractional_power_q(K, u, v, x)
    has(u, x) || return true
    isequal(u, x) && return true
    _fractional_power(K, u) === nothing || return _subst_for_fractional_power_auxq(K, u, v, x)
    all(p -> _subst_for_fractional_power_q(K, p, v, x), _parts(K, u))
end
function _subst_for_fractional_power_auxq(K, u, v, x)
    (has(u, x) && !isequal(u, x)) || return false
    fp = _fractional_power(K, u)
    fp !== nothing && _same(K, fp[1], v) && return true
    any(p -> _subst_for_fractional_power_auxq(K, p, v, x), _parts(K, u))
end
@osrfunc SubstForFractionalPowerQ(K, u, v, x) = _subst_for_fractional_power_q(K, u, v, x)
