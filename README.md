# OSRIntegrationBase

[Rubi](https://rulebasedintegration.org/) is a large collection of integration rules compiled by Albert Rich. These rules number over 7000. They allow the computation of antiderivatives for a large class of mathematical expressions. Rubi's rules assume the integration variable is complex, so the answer is `log(x)`, not `log(abs(x))`:

```
integrate(1/x, x)   # log(x)
```

Parameters are assumed to take generic values; consequently, this integral is not split into cases (such as `a = 1`):

```
integrate(1/x^a, x) # x^(1 - a)/(1 - a)
```

("Generic values" means expressions involving just the parameters are assumed to be non-zero.)

(`integrate` in these examples stands for the integration function of a backend listed below; this package does not provide one.)

The [OpenSymbolicRules](https://github.com/OpenSymbolicRules) project provides these rules in JSON format. ("The OSR specification defines a universal, language-agnostic JSON format for representing symbolic mathematics rewriting rules.") This package reads these rules. It is a base package for backends specific to a symbolic system.

There are currently two:

* [SymJOSR](https://github.com/SymJ-jl/SymJOSR.jl) for SymJ, and
* [SymbolicUtilsOSR](https://github.com/SymJ-jl/SymbolicUtilsOSR.jl) for SymbolicUtils

This package contains what the two have in common: reading the rules, evaluating their guards and results, the search over them (with cycles, integrals that cancel and a time limit), a numeric check of an answer, and a first set of Rubi's utilities.

This package does nothing alone. A symbolic package supplies a `Kernel`: its expressions, its matcher, its algebra. `src/kernel.jl` states the interface.

## Who does the algebra

| Operation | Where |
|---|---|
| `cancel`, `gcd` | each kernel, with its package's own: `simplify_fractions` in SymbolicUtils (its gcd of polynomials is behind that), `cancel` and `gcd` in SymJ |
| `factor` | SymJ's own; SymbolicUtils has none without Nemo (an extension of Symbolics.jl), so the default, no factoring |
| `expand`, `derivative` | a default in the base; SymJ uses its own |
| `divrem`, partial fractions, expansion in powers of one linear function, Rubi's `Simp` and `Rt` | the base, on the kernel's accessors |

The SymbolicUtils kernel does not take a result of `simplify_fractions` in which an exact number
became a float, as complex ones do.

