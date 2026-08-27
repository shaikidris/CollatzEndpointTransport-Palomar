# Quantitative Arbitrary-Target Transport Through Collatz Endpoints

This is the standalone Palomar project for the reusable one-block theorem

```text
CollatzEndpointTransportPalomar.quantitative_arbitrary_target_endpoint_transport
```

For every central Renyi order `1/2 < theta < 1`, every admissible fixed
central window, and every positive transport coefficient below the explicit
asymptotic slope, one logarithmic-block Collatz endpoint transports every
sufficiently small `(C,D)` density exponent to `transport * D`. The constants
are uniform over the target set and its density parameters, with the proved
public majorant `K (C+1) D^(-(1+theta))`, retaining the central moment
exponent.

This is a stability theorem for the endpoint-pullback operator, not an
eventual-descent headline. It isolates the reusable mechanism underlying the
earlier CET stretched-logarithmic result. The later FirstPassage formalization
proves stronger orbit-landing conclusions, is logically independent, and is
deliberately outside this entry. The two projects expose different theorem
interfaces.

The target set is arbitrary. A downstream argument may supply a descent set,
a terminal event, or another quantitatively dense target and use this theorem
as its one-block pullback step. The theorem controls that transfer; it does not
prescribe the later bootstrap or claim that every orbit lands.

## Selected project

- `Challenge.lean` imports only Mathlib and contains one deliberate `sorry`.
- `Solution.lean` proves the same public statement from the retained CET
  theorem closure.
- `Audit.lean` prints the axiom surface of the compared theorem.
- `CollatzEndpointTransport/` contains the 40-module retained source tree,
  including the historical coarse wrapper and the sharp selected closure.
- `formalization.yaml` and `comparator.json` provide Palomar v0.4 metadata.

The compared theorem retains the paper's real exponent `1 + theta` in the
uniform density cost. The older inverse-sixth-power theorem remains in the
historical module for compatibility, but it is not the Palomar-selected
statement.

## Replay

```bash
lake exe cache get
bash scripts/check-submission.sh
```

For a narrower diagnostic replay, `lake build` checks the retained proof cone,
while `lake build Challenge Solution Audit` checks the public statement,
solution wrapper, and axiom report. The preflight command above performs both
metadata and proof-surface checks in one run.

The project is pinned to Lean `v4.33.1` and Mathlib `v4.33.1`; the committed
manifest pins Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`.

`Audit.lean` reports only `propext`, `Classical.choice`, and `Quot.sound` for
the compared theorem. No project-specific axiom or admitted proof is used by
the solution. See `SOURCE_PROVENANCE.md` for the extraction boundary.
