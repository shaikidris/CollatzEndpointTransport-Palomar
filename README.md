# Refined Arbitrary-Target Transport Through Collatz Endpoints

This is the standalone Palomar project for the reusable one-block theorem

```text
CollatzEndpointTransportPalomar.quantitative_arbitrary_target_endpoint_transport
```

For every central Renyi order `1/2 < theta < 1`, every admissible fixed
central window, and every positive transport coefficient below the explicit
asymptotic slope, one logarithmic-block Collatz endpoint transports every
sufficiently small `(C,D)` density exponent to `transport * D`. The constants
are uniform over the arbitrary target set and its density parameters.

The refined public bound has prefactor

```text
K * (1 + C^(theta/(1+theta))) * D^(-theta/(2*(1+theta))).
```

This is a stability theorem for the endpoint-pullback operator, not an
eventual-descent headline. The stronger landing results in the independent
FirstPassage project do not state or replace this arbitrary-target operator.

## Selected project

- `Challenge.lean` imports only Mathlib and contains one deliberate `sorry`.
- `Solution.lean` proves the same public statement from the exact retained CET
  proof cone.
- `Audit.lean` prints the axiom surface of the compared theorem.
- `CollatzEndpointTransport/` contains the 49-module transitive local import
  closure of the selected refined operator theorem.
- `formalization.yaml` and `comparator.json` provide Palomar v0.4 metadata.

## Replay

```bash
lake exe cache get
PALOMAR_SUBMISSION_REPOSITORY="shaikidris/CollatzEndpointTransport-Palomar" \
PALOMAR_SUBMISSION_COMMIT="$(git rev-parse HEAD)" \
PALOMAR_REQUIRE_PUSHED=1 \
  bash scripts/check-submission.sh
```

The explicit commit variable makes the release check fail if the intended
Palomar snapshot differs from the checked-out commit. The repository and
push checks bind that snapshot to the canonical public `origin/main`. The
metadata validator also rejects any fixed historical SHA described as the
authoritative formalization snapshot; authority belongs to the immutable
commit named by the Palomar intake.

The project is pinned to Lean `v4.33.0` and Mathlib `v4.33.0`; the committed
manifest pins Mathlib commit
`db584cd6d46c92f209a44c0f1c829460d327499d`.

`Audit.lean` reports only `propext`, `Classical.choice`, and `Quot.sound` for
the compared theorem. No project-specific axiom or admitted proof is used by
the solution. See `SOURCE_PROVENANCE.md` and `RELEASE_CONE_CONTRACT.md` for the
extraction boundary.
