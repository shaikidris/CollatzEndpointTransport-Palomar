/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/
import CollatzEndpointTransport.Linear.CentralRenyiPullback

/-!
# Quantitative arbitrary-target endpoint transport

This module exports the arbitrary-target one-block transport theorem supplied
by the central fixed-total Renyi estimate.  It separates the reusable transport
statement from the later Collatz-specific descent schedules.

The exact pullback theorem in `CentralRenyiPullback` retains its sharper
parameter-dependent prefactor.  The theorem below packages it with a uniform
inverse-sixth-power majorant, which is convenient for iteration and for an
independent statement surface.
-/

namespace CollatzEndpointTransport

namespace FixedTotal

open scoped Real

noncomputable section

/-- **Quantitative arbitrary-target endpoint transport.**

Fix a central Renyi order `theta`, a central-window half-width `eta`, and any
transport coefficient below the asymptotic slope.  Then there are uniform
positive constants `Dcut` and `K` such that every `(C,D)`-dense target set with
`D <= Dcut` has a one-logarithmic-block Collatz pullback that is
`(K (C+1) D⁻⁶, transport * D)`-dense.

The constants depend only on `theta`, `eta`, and `transport`; they are uniform
in the target set and in its density parameters `C` and `D`.
-/
theorem quantitativeArbitraryTargetEndpointTransport
    {theta eta transport : ℝ}
    (htheta0 : 1 / 2 < theta)
    (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (htransport0 : 0 < transport)
    (htransport : transport < centralRenyiAsymptoticRate theta) :
    ∃ Dcut K : ℝ,
      0 < Dcut ∧ Dcut ≤ 1 ∧ 0 < K ∧
      ∀ {S : Set ℕ} {C D : ℝ},
        QuantitativeDensity.IsCDDense S C D →
        D ≤ Dcut →
        QuantitativeDensity.IsCDDense
          (QuantitativeDensity.collatzPullback S)
          (K * (C + 1) * (D⁻¹) ^ 6)
          (transport * D) := by
  have hthetaPos : 0 < theta := by linarith
  obtain ⟨Dcut, hDcut0, hDcut1, hcut⟩ :=
    exists_centralRenyi_full_cutoff
      hthetaPos heta0 htransport0 htransport
  let K := centralRenyiStageConstant theta eta transport
  have hK : 0 < K := by
    dsimp [K]
    exact centralRenyiStageConstant_pos
      hthetaPos htheta1 heta0 heta1 htransport0 htransport
  refine ⟨Dcut, K, hDcut0, hDcut1, hK, ?_⟩
  intro S C D hS hDcut
  obtain ⟨hlinear, hcutLate, hcutParity⟩ :=
    hcut D hS.D_pos hDcut
  have hpull := collatzPullback_dense_centralRenyi
    hS hthetaPos htheta1 heta0 heta1 htransport0 htransport
      hcutLate hcutParity
  have hdegraded := hpull.degrade_exponent
    (mul_pos htransport0 hS.D_pos) hlinear
  have hconstant := centralRenyiPullbackConstant_le_stage
    hS.C_pos hS.D_pos hS.D_le_one
      hthetaPos htheta1 heta0 heta1 htransport0 htransport
      hlinear hcutParity
  exact hdegraded.mono_constant hconstant

end

end FixedTotal

end CollatzEndpointTransport
