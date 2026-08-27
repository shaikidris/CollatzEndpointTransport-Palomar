# Source provenance

This selected project was extracted from `shaikidris/CET` at the authoritative
source revision `4ee16e78b507eaa6f8de0b65498641dff3f080ac` and ported from
Lean/Mathlib `v4.15.0` to `v4.33.0`. The separate commit
`db584cd6d46c92f209a44c0f1c829460d327499d` recorded in the README and Lake
manifest is the pinned Mathlib `v4.33.0` dependency; it is not a CET source
revision.

The retained 40-module source tree under `CollatzEndpointTransport/Common` and
`CollatzEndpointTransport/Linear` contains the transitive local import closure
of `CollatzEndpointTransport.Linear.SharpArbitraryTargetEndpointTransport` and
the historical coarse wrapper retained for compatibility.
Manuscript files, broad paper audits, generated artifacts, the optional
quadratic companion, and later FirstPassage work are outside this selected
project.

`SharpCentralRenyiPullback.lean` formalizes the real-power absorption used in
paper equation (5.21), and `SharpArbitraryTargetEndpointTransport.lean`
carries the resulting `D^(-(1+theta))` prefactor to a public uniform
corollary. These modules do not alter the CET headline descent theorems or
constants. `Challenge.lean` restates that corollary using a small Mathlib-only
public vocabulary, while `Solution.lean` bridges the public statement to the
retained proof.
