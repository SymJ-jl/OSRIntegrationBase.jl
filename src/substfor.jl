# SubstFor[v, u, x]: u as a function of v, with x standing for v; FunctionOfQ[v, u, x]: u is
# a function of v (IntegrationUtilityFunctions.m), after SymJOSR's (structure.jl), for v not
# a trig or hyperbolic function: a SubstFor for one is not done, and FunctionOfQ is false, so
# that the rules of sections 4 to 7 that need them do not apply. 9.3 #33 (u x^m as a function
# of x^(m + 1)) and 1.1.3.7 #13 and the like (P(x) in powers of a linear v) use them.

const _TRIG_HYP = (:sin, :cos, :tan, :cot, :sec, :csc, :sinh, :cosh, :tanh, :coth, :sech, :csch)
_trig_hyp(v) = isfn(v) && fnname(v) in _TRIG_HYP
_atom(u) = isleaf(u) || isnum(u)
_tvar(K) = symbol(K, :𝓉)                          # the new variable while substituting

# SubstForAux[u, v, x]: occurrences of v, and of powers of v's base, as powers of t
function _subst_for_aux(K, u, v, x)
    t = _tvar(K)
    isequal(u, v) && return t
    if _atom(u)
        if ispow(v)
            b, e = base_exp(K, v)
            !has(e, x) && isequal(u, b) && return pow(K, t, inv_(K, e))
        end
        return u
    end
    if ispow(u)
        b, e = base_exp(K, u)
        if !has(e, x)
            isequal(b, v) && return pow(K, t, e)
            if ispow(v)
                vb, ve = base_exp(K, v)
                !has(ve, x) && isequal(b, vb) && return pow(K, t, cancel(K, mul(K, [e, inv_(K, ve)])))
            end
            return pow(K, _subst_for_aux(K, b, v, x), e)
        end
    end
    if isprod(u)
        c = free_factors(K, u, x)
        isonenum(c) || return mul(K, [c, _subst_for_aux(K, nonfree_factors(K, u, x), v, x)])
        return mul(K, [_subst_for_aux(K, f, v, x) for f in factors(K, u)])
    end
    _map_parts(K, a -> _subst_for_aux(K, a, v, x), u)
end

# u in terms of v, as an expression in t; nothing when x is left
function _subst_for(K, v, u, x)
    t = _tvar(K)
    _atom(v) && return subst(K, u, v, t)
    c = free_factors(K, v, x)
    if isprod(v) && !isonenum(c)                          # SubstFor[w, u, x/c] with v = c w
        w = _subst_for(K, nonfree_factors(K, v, x), u, x)
        return w === nothing ? nothing : subst(K, w, t, mul(K, [t, inv_(K, c)]))
    end
    _trig_hyp(v) && return nothing
    if linearq(K, v, x)                                   # x = (t - a)/b
        a, b = coefficient(K, v, x, zero_(K)), coefficient(K, v, x)
        return subst(K, u, x, mul(K, [sub(K, t, a), inv_(K, b)]))
    end
    w = _subst_for_aux(K, u, v, x)
    has(w, x) ? nothing : w
end

function subst_for(K, w, v, u, x)
    r = _subst_for(K, v, u, x)
    r === nothing && throw(OSRError("SubstFor: not a function of v"))
    simplify_integrand(K, mul(K, [w, subst(K, r, _tvar(K), x)]), x)
end
FUNCS["SubstFor"] = (K, args...) -> length(args) == 4 ? subst_for(K, args...) : subst_for(K, one_(K), args...)

# FunctionOfExpnQ[u, v, x]: u is a function of v (not a trig or hyperbolic function): the
# degree, a rational, or false. Powers of v's base must be integer multiples of v's power.
function _function_of_expn(K, u, v, x)
    isequal(u, v) && return 1 // 1
    _atom(u) && return isequal(u, x) ? false : 0 // 1
    isfn(u) && fnname(u) in (:Int, :Derivative) && return false
    if ispow(u)
        b, e = base_exp(K, u)
        if !has(e, x)
            isequal(b, v) && return isintnum(e) ? Rational{BigInt}(numval(e)) : 1 // 1
            if ispow(v)
                vb, ve = base_exp(K, v)
                if !has(ve, x) && isequal(b, vb)
                    if isexactnum(ve)
                        isexactnum(e) || return false
                        q = numval(e) // numval(ve)
                        (isinteger(q) && (numval(ve) > 0 || numval(e) < 0)) || return false
                        return Rational{BigInt}(q)
                    end
                    q = cancel(K, mul(K, [e, inv_(K, ve)]))
                    return isintnum(q) ? Rational{BigInt}(numval(q)) : false
                end
            end
            return _function_of_expn(K, b, v, x)
        end
    end
    if isprod(u)
        c = free_factors(K, u, x)
        isonenum(c) || return _function_of_expn(K, nonfree_factors(K, u, x), v, x)
        parts = factors(K, u)
    elseif issum(u)
        parts = terms(K, u)
    elseif ispow(u)
        parts = collect(base_exp(K, u))
    elseif isfn(u)
        parts = fnargs(u)
    else
        parts = Any[]
    end
    g = 0 // 1
    for p in parts
        d = _function_of_expn(K, p, v, x)
        d === false && return false
        g = Base.gcd(g, d)
    end
    g
end

@osrfunc function FunctionOfQ(K, v, u, x, pure = false)
    has(u, x) || return false
    _atom(v) && return true
    c = free_factors(K, v, x)
    isprod(v) && !isonenum(c) && (v = nonfree_factors(K, v, x))
    _trig_hyp(v) && return false
    _function_of_expn(K, u, v, x) !== false
end
@osrfunc FunctionOfExpnQ(K, u, v, x) = (d = _function_of_expn(K, u, v, x); d === false ? false : number(K, d))
