# Source provenance

This version starts from registered Palomar entry
`PALOMAR-2026-08-27-000018`, version 2, at source commit
`c8958144e7853723e1e459afe368716e2059a1f6`. That baseline was itself
extracted from the CET formalization at authoritative source revision
`4ee16e78b507eaa6f8de0b65498641dff3f080ac`.

The present revision replaces the selected coarse arbitrary-target corollary
by the exact refined operator theorem proved for the manuscript version
reserved as `10.5281/zenodo.22544006`. The retained source tree is the
49-module transitive local import closure of
`CollatzEndpointTransport.Linear.RefinedArbitraryTargetEndpointTransport`.
The two superseded coarse wrapper modules are absent.

The revision adds the fixed-size separator moment, the square-root fractional
binomial aggregate, and the direct Holder transport needed for the public
prefactor

```text
K * (1 + C^(theta/(1+theta))) * D^(-theta/(2*(1+theta))).
```

The project remains pinned to Lean/Mathlib `v4.33.0`. Commit
`db584cd6d46c92f209a44c0f1c829460d327499d` is the Mathlib dependency pin;
it is not a CET source revision. Manuscripts, broader descent applications,
generated artifacts, audit experiments, and the independent FirstPassage
formalization are outside this selected project.
