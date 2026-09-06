# Palomar release-cone contract

## Mode

`EXTRACTION`: this repository is a clean selected proof cone extracted from a
broader research development.

## Selected surface

- Challenge theorem:
  `CollatzEndpointTransportPalomar.quantitative_arbitrary_target_endpoint_transport`
- Solution root: the declaration of the same name in `Solution.lean`
- Comparator: `comparator.json`
- Explicit nonclaims: no pointwise convergence, cycle exclusion, divergent
  trajectory exclusion, intermediate-iterate control, or eventual-descent
  theorem is selected.

## Dependency boundary

- One selected theorem family: refined one-block arbitrary-target transport.
- 49 local proof modules under `CollatzEndpointTransport/`.
- Three public roots: `Challenge.lean`, `Solution.lean`, and `Audit.lean`.
- Every local proof module is transitively reachable from `Solution.lean`.
- The Challenge imports Mathlib only.
- No experimental endpoint-bootstrap, timed-descent, raw-clock, manuscript,
  or generated-artifact module is admitted.

## Exit tests

1. `Challenge.lean` contains exactly one deliberate `sorry` and no project
   import.
2. The Solution and Challenge theorem types compare exactly.
3. The source tree contains no `sorry`, `admit`, or project axiom outside the
   Challenge.
4. `lake build CollatzEndpointTransport Challenge Solution Audit` passes.
5. `Audit.lean` reports only `propext`, `Classical.choice`, and `Quot.sound`.
6. The strict dependency audit reports zero local modules outside the selected
   Solution cone.
