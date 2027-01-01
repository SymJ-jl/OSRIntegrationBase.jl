# NonsumQ and PowerVariableExpn (RUBI's IntegrationUtilityFunctions.m), after SymJOSR's
# (utilities.jl, powervariable.jl), for 9.3 #49 and #50: the substitution x -> (c x)^g when u is a
# function of (c x)^n with g = GCD[m, n] > 1.

@osrfunc NonsumQ(K, u) = !issum(u)

# PowerVariableDegree[u, m, c, x]: (n, c), u a function of (c x)^n with n's GCD with m (m = 0: n
# itself); false when it is not
function _pv_degree(K, u, m, c, x)
    has(u, x) || return (m, c)
    (isnum(u) || isleaf(u) || _calculusq(u)) && return false
    if ispow(u)
        b, e = base_exp(K, u)
        q = mul(K, [b, inv_(K, x)])
        if !has(q, x)
            (isazero(K, m) || (isequal(m, e) && isequal(c, q))) && return (e, q)
            if isintnum(e) && isintnum(m) && Base.gcd(Int(numval(e)), Int(numval(m))) > 1 && isequal(c, q)
                return (number(K, Base.gcd(Int(numval(e)), Int(numval(m)))), c)
            end
            return false
        end
    end
    lst = (m, c)
    for p in _parts(K, u)
        lst = _pv_degree(K, p, lst[1], lst[2], x)
        lst === false && return false
    end
    lst
end
# PowerVariableSubst[u, m, x]: each (c x)^n of u as x^(n/m)
function _pv_subst(K, u, m, x)
    (!has(u, x) || isnum(u) || isleaf(u) || _calculusq(u)) && return u
    if ispow(u)
        b, e = base_exp(K, u)
        has(mul(K, [b, inv_(K, x)]), x) || return pow(K, x, mul(K, [e, inv_(K, m)]))
    end
    _map_parts(K, p -> _pv_subst(K, p, m, x), u)
end
# PowerVariableExpn[u, m, x]: for m an integer and u = f[(c x)^n] with g = GCD[m, n] > 1,
# {x^(m/g) f[(c x)^(n/g)], g, c}; else False
@osrfunc function PowerVariableExpn(K, u, m, x)
    isintnum(m) || return false
    lst = _pv_degree(K, u, m, one_(K), x)
    lst === false && return false
    g, c = lst
    Any[mul(K, [pow(K, x, mul(K, [m, inv_(K, g)])), _pv_subst(K, u, g, x)]), g, c]
end

# AlgebraicFunctionQ[u, x, flag]: u built from x with +, * and rational powers (with flag, any
# power free of x too); a list, when each element is (for 9.3 #50)
function _algebraic_function(K, u, x, flag)
    u isa AbstractVector && return all(a -> _algebraic_function(K, a, x, flag), u)
    (isnum(u) || isleaf(u) || !has(u, x)) && return true
    if isprod(u) || ispow(u)
        return all(isprod(u) ? factorpairs(u) : (base_exp(K, u),)) do (b, e)
            (isexactnum(e) || (flag && !has(e, x))) && _algebraic_function(K, b, x, flag)
        end
    end
    issum(u) && return all(t -> _algebraic_function(K, t, x, flag), terms(K, u))
    false
end
@osrfunc AlgebraicFunctionQ(K, u, x, flag = false) = _algebraic_function(K, u, x, flag === true)
