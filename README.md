# Fixed-Total Renyi Endpoint Transport for the Collatz Map

This is the standalone Palomar project for the reusable one-block theorem

```text
CollatzEndpointTransportPalomar.central_renyi_quantitative_endpoint_transport
```

For every central Renyi order `1/2 < theta < 1`, every admissible fixed
central window, and every positive transport coefficient below the explicit
asymptotic slope, one logarithmic-block Collatz endpoint transports every
sufficiently small `(C,D)` density exponent to `transport * D`. The constants
are uniform over the target set and its density parameters, with the proved
public majorant `K (C+1) D^(-6)`.

This is an arbitrary-target transport theorem, not another eventual-descent
headline. It isolates the reusable mechanism underlying the earlier CET
stretched-logarithmic result. The later FirstPassage formalization is
logically independent and does not import CET.

## Selected project

- `Challenge.lean` imports only Mathlib and contains one deliberate `sorry`.
- `Solution.lean` proves the same public statement from the retained CET
  theorem closure.
- `Audit.lean` prints the axiom surface of the compared theorem.
- `CollatzEndpointTransport/` contains exactly the 38-module local import
  closure needed by the solution.
- `formalization.yaml` and `comparator.json` provide Palomar v0.4 metadata.

The exact internal pullback keeps a sharper parameter-dependent one-stage
constant. The compared theorem deliberately exposes the coarser uniform
inverse-sixth-power majorant already proved by the CET iteration machinery.

## Replay

```bash
lake exe cache get
lake build
lake build Challenge Solution Audit
ruby scripts/validate-formalization.rb
bash scripts/check-submission.sh
```

The project is pinned to Lean `v4.33.1` and Mathlib `v4.33.1`; the committed
manifest pins Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`.

`Audit.lean` reports only `propext`, `Classical.choice`, and `Quot.sound` for
the compared theorem. No project-specific axiom or admitted proof is used by
the solution. See `SOURCE_PROVENANCE.md` for the extraction boundary.
