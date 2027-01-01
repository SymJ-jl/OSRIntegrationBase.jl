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

## The rules

The rules come with this package, as the `osr-rules-condensed` artifact: the rule files of one
commit of [OpenSymbolicRules/Integration](https://github.com/OpenSymbolicRules/Integration)
(MIT License, copyright (c) 2026 Sébastien Celles), condensed: without whitespace and without
what no loader reads (each rule's provenance, each file's schema and semantics). Pkg downloads
it (about 400 KB) when the package is installed; after that the rules work offline.
`OSRIntegrationBase.rules_version()` gives the Integration commit. A backend chooses which
rule files it loads: `rule_files(; files)`; without `files`, all of RUBI 4.16.1's, in its
load order.

Two alternatives, for the latest rules or for work on them:

* `ENV["OSR_RULES_DIR"] = dir` or `OSRIntegrationBase.use_rules_dir!(dir)`: the rules of an
  Integration checkout (or of a condensed tree) in `dir`.
* `OSRIntegrationBase.update_rules!(; ref = "main")`: download the Integration repository at
  a branch, tag or commit (into a Scratch.jl space, kept for offline use) and use it.
  `use_rules_dir!(nothing)` goes back to the artifact.

To build a new artifact from an Integration checkout, run
`julia --project=scripts scripts/build_rules.jl INTEGRATION_DIR OUTDIR`. It gives the tarball,
to attach to a release tagged `rules-<short commit>`, and the entry to put in `Artifacts.toml`.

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

