# Code ported from SymJOSR

OSRIntegrationBase began as the part of SymJOSR that doesn't depend on SymJ: the OSR evaluator
(`osr.jl`), the driver, and many of RUBI's utility functions (`functions.jl`,
`functions2.jl`, `structure.jl`). Since then, more has been ported so that other kernels
(SymbolicUtilsOSR) can use it. This file lists those later ports, to help decide what can be
trimmed from SymJOSR.

## How SymJOSR picks a version

SymJOSR's `head_function` (`src/kernel.jl`) looks a head up in its own `J.FUNCS` first, and
uses the base's `OSR.FUNCS` only when it has none. So:

- deleting an entry from `J.FUNCS` makes SymJOSR use the base's version of that head;
- SymJOSR's `after_rules` steps call its own functions directly (`J._root_denominator_int`,
  `J._mixed_root_int`), and could call the base's instead;
- `derivative` is a kernel hook, which SymJOSR overrides with SymJ's `diff`; that stays.

Before trimming an entry, check the "Differences" column below and rerun SymJOSR's suite and
the RUBI test sections with the base's version.

## Ports

| Base (file: names) | From SymJOSR | Differences in the base | PR |
|---|---|---|---|
| `functions2.jl`: `SplitProduct`, `SumBaseQ` | `predicates.jl` | | #5 |
| `functions2.jl`: `IntBinomialQ` with 8 and 10 arguments | `structure.jl` | | #6 |
| `functions.jl`: `LinearPairQ` | `structure.jl` | | #8 |
| `structure.jl`: `BinomialQ`, `BinomialMatchQ`, `BinomialDegree`, `QuadraticMatchQ`, `TrinomialQ`, `TrinomialMatchQ`, the generalized binomial and trinomial predicates; `ExpandToSum` of a non-polynomial | `structure.jl`, `utilities.jl` | The `*MatchQ` predicates are syntactic, on the kernel's form of `u` as a sum of monomials | #9 |
| `normalize.jl`: `NormalizeIntegrand`, `SameQ`, `UnsameQ` | `normalize.jl` | | #12 |
| `sqrtdenominators.jl`: `expand_root_denominator`, `rationalize_sqrt_denominator`, `_sqrt_binomial_inverse`, `_root_denominator`, `_double_root`, `transcendental_in_x`; `root_denominator_int` (for `after_rules`) | `utilities.jl` (`_expand_root_denominator`, `_rationalize_sqrt_denominator`, `_sqrt_binomial_inverse`, `_root_denominator`, `_double_root`, `_transcendental_in_x`); `integration.jl` (`_root_denominator_int`) | `root_denominator_int` handles only `c/b` with `c` free of x: SymJOSR's integration by parts of `f/b` (for `f` such as `asin(x)`) is left out | #20 |
| `functions.jl`: `InverseFunctionQ` | `structure.jl` | Without polylogs, which aren't functions in the base | #20 |
| `euler.jl`: `mixed_root_int` (for `after_rules`), `_mixed_root_parts`, `_conjugate_is_regular`, `_poly_roots`, `_euler_substitution`, `_euler_rational`, `_srq_subst`, `_sqrt_radicands!` | `euler.jl` (the same names, without `K`); `utilities.jl` (`_sqrt_radicands!`) | `N` isn't factored before its roots are found, so a repeated root isn't found and the Euler substitution is used instead. Not ported: `EulerIntegrandQ`, `FunctionOfSquareRootOfQuadratic` and their helpers | #21 |
| `linear.jl`: `FunctionOfLinear`, `_function_of_linear`, `_function_of_linear_subst`, `_monomial_degree`, `_common_factor`; `FalseQ`, `Part` | `linear.jl`; `predicates.jl` (`FalseQ`); `utilities.jl` (`Part`) | `Part` also takes a negative index. Not ported: `PiecewiseLinearQ` | #22 |
| `derivdivides.jl`: `DerivativeDivides`, `Divides`, `EasyDQ`, `_numerically_nonfree`, `_numerically_constant` | `utilities.jl`; `structure.jl` (`Divides`) | Added: when `cancel` and `simplify` can't show `u/y'` free of x, a quotient with no symbol but x is taken as the small rational its values equal, in 256 bits (`_rational_value`) | #24 |
| `fractional.jl`: `SubstForFractionalPowerOfLinear`, `SubstForFractionalPowerQ`, `_fractional_power_of_linear`, `_subst_for_fractional_power`, `_map_parts` | `fractional.jl` (the same names, without `K`) | A `sqrt(b)` counts as `b^(1/2)`, since SymbolicUtils can keep it as a function. Not ported: `TryPureTanSubst` and the rest of SymJOSR's `fractional.jl` | #26 |
| `apart.jl`: `RationalFunctionExpand`, `RationalFunctionQ`, `_binomial_over_roots`, `_split_binomial_by_power`, `_expand_rational_factors` | `structure.jl` (`RationalFunctionExpand`, the splits); `utilities.jl` (`_expand_rational_factors`, `_is_rational_in_x`) | SymJOSR uses SymJ's `apart`, which factors; here partial fractions are over the denominator's own factors (`apart_given`, extended Euclid), checked numerically, and skipped for radicals in the coefficients or large integrands. Not ported: `_split_even_binomial`, `_split_quadratic_by_function` | #27 |
| `hostrules.jl`: `HOST_RULES` (1.3.3 #1000), `with_host_rules`, `ExpandOverCubes` | `sums.jl` (`HOST_MISSING`, 1.3.3 #1000 only); `integration.jl` (its use in `load_rules`); `structure.jl` (`ExpandOverCubes`) | Keyed by file name, not path. The polynomials in t = r s are coefficient vectors, not expressions in a symbol. SymJOSR's `HOST_GUARDS` and its other host rules (2.3's `FunctionOfExponentialFunction`, ...) not ported | #28 |
| `polynomialin.jl`: `PolynomialInQ`, `PolynomialInSubst`, `ExpandOverRoots`; `hostrules.jl`: `HOST_EDITS` (9.3 #58's `ExpandIntegrand` as `ExpandOverRoots`) | `powervariable.jl` (`PolynomialInQ`, `PolynomialInSubst`); `structure.jl` (`ExpandOverRoots`, `_over_roots_rule`) | SymJOSR renames the head in every rule whose result has `PolynomialInSubst`; here only 9.3 #58, by file and id. Not ported: `PowerVariableExpn` | #29 |
| `powervariable.jl`: `NonsumQ`, `PowerVariableExpn`, `_pv_degree`, `_pv_subst`, `AlgebraicFunctionQ` | `utilities.jl` (`NonsumQ`); `powervariable.jl` (`PowerVariableExpn`); `structure.jl` (`AlgebraicFunctionQ`) | The same logic with the kernel interface; c is found as the base over x without cancel | #31 |
| `simpler.jl`: `SimplerIntegrandQ`, `_cancel_common_factors`, `_rational_function_exponents` | `simpler.jl` | The same logic with the kernel interface | #34 |
| `substfor.jl`: `SubstFor`, `FunctionOfQ`, `FunctionOfExpnQ`, `_subst_for`, `_subst_for_aux`, `_function_of_expn` | `structure.jl` (`SubstFor`, `FunctionOfQ`, `FunctionOfExpnQ`) | Not for a trig or hyperbolic v: SubstFor throws and FunctionOfQ is false (SymJOSR's `trigsubst.jl` does those). The result is not factored (SymJOSR's `_factored`, for the trig case) | #35 |
| `fetch.jl`: `rules_dir`, `use_rules_dir!`, `download_rules`, `update_rules!`, `rules_version`, `rule_files`, `RUBI_LOAD_ORDER` (`rubi_load_order.txt`) | `fetch.jl`, `integration.jl` (`rule_files`, `RUBI_LOAD_ORDER`) | The default is the osr-rules-condensed artifact, not a download of `main`; `OSR_RULES_DIR` for `SYMJOSR_INTEGRATION_DIR` (still read by SymJOSR); `upstream_dir` for the test problems; `on_rules_change` for a client's cache; `rule_files` takes a client's list of files, and paths | #36 |
| `pseudobinomial.jl`: `PseudoBinomialPairQ`, `NormalizePseudoBinomial`, `_pseudo_binomial_parts` | `structure.jl` (the same) | The same logic with the kernel interface; c and d of the two compared by value as well as structurally | #37 |
| `special.jl`: the heads `Erf`, `Erfc`, `Erfi`, `ExpIntegralEi`, `Gamma` (1 and 2 arguments), their values and derivatives | `heads.jl`, `specialfunctions.jl` | Values by power series in BigFloat (256-bit complex, for `verify`), not SpecialFunctions/QuadGK; ∂Γ(a, z)/∂z in `dvalue` | #41 |
| `exponential.jl`: `FunctionOfExponentialQ`, `FunctionOfExponential`, `FunctionOfExponentialFunction` | `structure.jl` | No hyperbolic functions as exponentials; log 4 = 2 log 2 so that 4^x and 2^-x are powers of one exponential | #41 |
| `exponential.jl`: `PowerOfLinearQ`, `PowerOfLinearMatchQ`, `NormalizePowerOfLinear`, `PowerQ`, `ExpandLinearProduct`, `Exponent`, `FullSimplify` | `utilities.jl`, `predicates.jl`, `sums.jl` | `_linear_power` finds the linear factor from the coefficients, without `factor`; `FullSimplify` writes logs of integer powers as multiples | #41 |
| `hostrules.jl`: 2.3 #30 with `F^v_` for `F^(a. + b. v_)` (`_whole_exponent_rule`) | `structure.jl` | A `HOST_EDITS` entry for that rule alone | #41 |
| `functions2.jl`: `ExpandIntegrand[u, v, x]` over the roots of v's binomial or quadratic, for u with x in an exponent or a function (`_over_roots`) | `utilities.jl` (`_split_roots`, `_transcendental_in_x`) | The quadratic's two terms written down; the binomial's by `_binomial_over_roots` | #41 |
| `special.jl`: `PolyLog` (its simplifications for orders <= 1), `LogIntegral`, `LogGamma`; values of Li_s(z) for any order and of ζ at complex points | `heads.jl` (`_polylog`), `specialfunctions.jl` | Values by series, inversion and the expansion in log z, in BigFloat, not by SymJ's numeric functions | #42 |
| `logarithm.jl`: `InverseFunctionFreeQ`, `MemberQ`, `ProductQ`, `FunctionOfLog`, `RationalFunctionExponents` (as a head) | `structure.jl`, `utilities.jl`, `sums.jl`, `simpler.jl` | `MemberQ` compares a function's name by its Julia name | #42 |
| `algebra.jl`: `ExpandIntegrand` of P(x) (a + b log(...))^n, x in the logs through one linear w, in powers of w (`_expand_log_linear_product`) | `utilities.jl` | P's coefficients in w by `_shift` | #42 |
| `special.jl`: FresnelS, FresnelC, SinIntegral, CosIntegral, SinhIntegral, CoshIntegral, ProductLog, ExpIntegralE (elementary for n <= 0), Zeta (and Hurwitz), PolyGamma (ψ^(-1) = log Γ), BesselJ, HypergeometricPFQ, Factorial, EulerGamma; their values, and derivatives for verify | `heads.jl`, `specialfunctions.jl` | Values by series in BigFloat; PolyGamma of other negative or non-integer orders a stand-in value, checked by its derivative only | #43 |
| `algebra.jl`: D of the special functions, of one argument and of two (the first free of x) | `derivatives.jl` | — | #43 |

Also from SymJOSR, as hooks rather than code: `cycle_key` (#4), whose default in the base adds
no test; SymJOSR supplies its own key.
