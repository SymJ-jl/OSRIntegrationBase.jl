# Host rules: stopgaps, in OSR's own JSON form, for RUBI rules the OSR data lacks or whose
# results need more than the functions here give. After SymJOSR's HOST_MISSING (sums.jl):
# each rule goes first in its file ("at" => "end": last), unless the file already has a rule
# with the same result head (`head`), so that it drops out once the data has it. Their ids
# are SymJOSR's, 1000 on.

const HOST_RULES = Dict{String,Vector{Any}}(
    # 1.3.3 #14 for p = -1, with the expansion over its three quadratics written down
    # (ExpandOverCubes): RUBI's ExpandIntegrand of u over the quadratics, whose coefficients
    # have Rt[a, 3], Rt[c, 3] and (-1)^(1/3), gives terms too large for the rules, since
    # nothing here reduces them with (-1)^(2/3) = (-1)^(1/3) - 1 and the like (1.3.1 #136-#150)
    "1.3.3-P(x)^p.json" => Any[
        Dict{String,Any}("id" => 1000, "head" => "ExpandOverCubes",
            "pattern" => Any["Int", Any["Multiply", "u.", Any["Power", "Q6_", "p_"]], "x_symbol"],
            "constraints" => Any[Any["EqQ", "p", -1], Any["PolyQ", "Q6", "x", 6],
                Any["EqQ", Any["Coeff", "Q6", "x", 1], 0], Any["EqQ", Any["Coeff", "Q6", "x", 5], 0],
                Any["NeQ", Any["Coeff", "Q6", "x", 3], 0], Any["RationalFunctionQ", "u", "x"],
                Any["EqQ", Any["Add", Any["Power", Any["Coeff", "Q6", "x", 2], 2],
                    Any["Multiply", -3, Any["Coeff", "Q6", "x", 0], Any["Coeff", "Q6", "x", 4]]], 0],
                Any["EqQ", Any["Add", Any["Power", Any["Coeff", "Q6", "x", 2], 3],
                    Any["Multiply", -27, Any["Power", Any["Coeff", "Q6", "x", 0], 2], Any["Coeff", "Q6", "x", 6]]], 0]],
            "result" => Any["Int", Any["ExpandOverCubes", "u", "Q6", "x"], "x"]),
    ],
)

# Changes to rules the data has, by file name and id: a function of the rule, as read, to the
# rule to load
_rename_head(e, h, g) = e isa AbstractVector ?
    Any[i == 1 && a == h ? g : _rename_head(a, h, g) for (i, a) in enumerate(e)] : e
_renamed(h, g) = r -> merge(Dict{String,Any}(r), Dict{String,Any}("result" => _rename_head(r["result"], h, g)))
# 2.3 #30's F^(a. + b. v_), v a power of a linear function written out: the matcher splits
# the exponent's sum, and never tries a = 0, b = 1 with v all of it, as Mathematica does;
# with F^v_ it has v whole (after SymJOSR's _whole_exponent_rule)
function _whole_exponent(e)
    e isa AbstractVector || return e
    e == Any["Add", "a.", Any["Multiply", "b.", "v_"]] && return "v_"
    e == Any["List", "F", "a", "b"] && return Any["List", "F"]
    length(e) == 3 && e[1:2] == Any["Add", "a"] && e[3] isa AbstractVector && e[3][1:2] == Any["Multiply", "b"] && return e[3][3]
    Any[_whole_exponent(a) for a in e]
end
_whole_exponent_rule(r) = merge(Dict{String,Any}(r),
    Dict{String,Any}(k => _whole_exponent(r[k]) for k in ("pattern", "constraints", "result")))
const HOST_EDITS = Dict{Tuple{String,Int},Function}(
    ("2.3-Miscellaneous-exponentials.json", 30) => _whole_exponent_rule,
    # 9.3 #58's ExpandIntegrand of N(x)/(a + b x^n) splits over the binomial's roots
    # (ExpandOverRoots, polynomialin.jl)
    ("9.3-Miscellaneous-integration-rules.json", 58) => _renamed("ExpandIntegrand", "ExpandOverRoots"),
)

"the rules of the rule file named f, rs, with its host rules and edits"
function with_host_rules(f, rs)
    if any(k -> k[1] == f, keys(HOST_EDITS))
        rs = [haskey(HOST_EDITS, (f, r["id"])) ? HOST_EDITS[(f, r["id"])](r) : r for r in rs]
    end
    extra = get(HOST_RULES, f, nothing)
    extra === nothing && return rs
    have = JSON.json(rs)
    extra = [r for r in extra if !occursin("\"" * r["head"] * "\"", have)]
    vcat([r for r in extra if get(r, "at", "start") != "end"], rs, [r for r in extra if get(r, "at", "start") == "end"])
end

# ExpandOverCubes[u, Q, x], for 1.3.3 #1000: u/Q in terms with a quadratic or a power of x for
# denominator, for Q = a + b x^2 + c x^3 + d x^4 + e x^6 with b^2 = 3 a d and b^3 = 27 a^2 e, and
# u = k x^m times a polynomial. With B = b/(3a) and s^3 = c/a, Q = a ((1 + B x^2)^3 + (s x)^3),
# and 1/(y^3 + z^3) is the sum over r^3 = -1 of 1/(3 r^2 z^2 (y - r z)). So u/Q is the sum of
# u/(3 a r^2 s^2 x^2 (1 - r s x + B x^2)), each reduced to L(x) + (c0 + c1 x)/(1 - r s x + B x^2),
# L of powers of x. L's coefficients are polynomials in t = r s (vectors here), and over the
# three r the sum of r^k is 3 (-1)^(k/3) for k a multiple of 3, else 0. (SymJOSR's, structure.jl.)
@osrfunc function ExpandOverCubes(K, u, Q, x)
    N(v) = number(K, v)
    cs = polycoeffs(K, expand(K, Q), x)
    nu, de = numer_denom(K, u)
    cn, cd = polycoeffs(K, expand(K, nu), x), polycoeffs(K, expand(K, de), x)
    (cs === nothing || length(cs) != 7 || isazero(K, cs[1]) || isazero(K, cs[4]) || cn === nothing ||
        cd === nothing || !all(c -> isazero(K, c), cd[1:end-1])) && throw(OSRError("ExpandOverCubes"))
    a = cs[1]
    B, g = _c(K, mul(K, [cs[3], inv_(K, mul(K, [N(3), a]))])), _c(K, mul(K, [cs[4], inv_(K, a)]))
    iB = inv_(K, B)
    s = rt(K, g, 3)
    shift(p) = _trim(K, vcat(Any[zero_(K)], p))                   # t p
    L = Dict{Int,Vector{Any}}()
    add!(e, v) = (L[e] = _polyadd(K, get(L, e, Any[zero_(K)]), v))
    c0s, c1s = Any[zero_(K)], Any[zero_(K)]
    for (i, c) in enumerate(cn)
        isazero(K, c) && continue
        e = i - 1 - (length(cd) - 1) - 2
        c0, c1 = Any[one_(K)], Any[zero_(K)]
        for j in 1:abs(e)
            check_deadline()
            if e > 0                                              # (c0 + c1 x) x, c1 x^2 divided
                add!(e - j, _polyscale(K, c1, mul(K, [c, iB])))
                c0, c1 = _polyscale(K, c1, neg(K, iB)), _polyadd(K, c0, _polyscale(K, shift(c1), iB))
            else                                                  # (c0 + c1 x)/x, c0/x divided
                add!(e + j - 1, _polyscale(K, c0, c))
                c0, c1 = _polyadd(K, c1, shift(c0)), _polyscale(K, c0, neg(K, B))
            end
        end
        c0s, c1s = _polyadd(K, c0s, _polyscale(K, c0, c)), _polyadd(K, c1s, _polyscale(K, c1, c))
    end
    w = inv_(K, mul(K, [N(3), a, cd[end]]))
    out = Any[]
    for (e, v) in L, (i, c) in enumerate(v)
        k = i - 3                                                 # t^(i-1)/(r^2 s^2) = (r s)^k
        (k % 3 == 0 && !isazero(K, c)) || continue
        push!(out, mul(K, [N(3 * (-1)^abs(k ÷ 3)), w, pow(K, g, N(k ÷ 3)), c, pow(K, x, N(e))]))
    end
    atpoint(p, t) = add(K, Any[mul(K, [c, pow(K, t, N(i - 1))]) for (i, c) in enumerate(p)])
    for r in (N(-1), pow(K, N(-1), N(1 // 3)), neg(K, pow(K, N(-1), N(2 // 3))))
        t = mul(K, [r, s])
        quad = add(K, [one_(K), neg(K, mul(K, [t, x])), mul(K, [B, pow(K, x, N(2))])])
        push!(out, mul(K, [w, s, inv_(K, mul(K, [g, pow(K, r, N(2))])),
                           add(K, [atpoint(c0s, t), mul(K, [atpoint(c1s, t), x])]), inv_(K, quad)]))
    end
    add(K, out)
end
