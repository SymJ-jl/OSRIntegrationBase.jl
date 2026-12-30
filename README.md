# OSRIntegrationBase

What the packages that integrate with RUBI's rules, in OpenSymbolicRules' form, have in common:
reading the rules, evaluating their guards and results, the search over them (with cycles,
integrals that cancel and a time limit), a numeric check of an answer, and a first set of RUBI's
utilities.

It does nothing alone. A symbolic package supplies a `Kernel`: its expressions, its matcher, its
algebra. `src/kernel.jl` states the interface. SymJOSR (SymJ) and SymbolicUtilsOSR (SymbolicUtils) are
its two users, and their tests are its tests.

## Who does the algebra

| Operation | Where |
|---|---|
| `cancel`, `gcd` | each kernel, with its package's own: `simplify_fractions` in SymbolicUtils (its gcd of polynomials is behind that), `cancel` and `gcd` in SymJ |
| `factor` | SymJ's own; SymbolicUtils has none without Nemo (an extension of Symbolics.jl), so the default, no factoring |
| `expand`, `derivative` | a default in the base; SymJ uses its own |
| `divrem`, partial fractions, expansion in powers of one linear function, RUBI's `Simp` and `Rt` | the base, on the kernel's accessors |

The SymbolicUtils kernel does not take a result of `simplify_fractions` in which an exact number
became a float, as complex ones do.

