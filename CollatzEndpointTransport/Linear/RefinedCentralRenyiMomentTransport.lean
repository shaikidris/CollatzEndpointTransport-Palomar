/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/
import CollatzEndpointTransport.Linear.RefinedCentralRenyiShellTransport
import CollatzEndpointTransport.Linear.RefinedCentralEndpointInformation

/-!
# Refined central Renyi moment transport

This module inserts the fixed-size central endpoint-information estimate into
the direct Holder shell bound.  The target dependence is the Holder power
`C^(theta / (1 + theta))`, while the polynomial scale is
`M^(theta / (2 * (1 + theta)))`.
-/

namespace CollatzEndpointTransport

namespace FixedTotal

open scoped Real

noncomputable section

/-- The fixed Holder root of the central endpoint-information constant. -/
def holderCentralMomentConstant (theta eta : ℝ) : ℝ :=
  (2 * (3 : ℝ) ^ theta *
      (fixedSizeCentralMomentConstant theta eta *
        fractionalBinomialMassConstant theta)) ^
    (1 / (1 + theta))

theorem holderCentralMomentConstant_pos
    {theta eta : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2) :
    0 < holderCentralMomentConstant theta eta := by
  unfold holderCentralMomentConstant
  exact Real.rpow_pos_of_pos
    (mul_pos
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
      (mul_pos
        (fixedSizeCentralMomentConstant_pos htheta0 htheta1 heta0 heta1)
        (fractionalBinomialMassConstant_pos htheta0 htheta1))) _

/-- Taking the Holder root turns `(M + 1)^(theta / 2)` information into the
polynomial factor with exponent `theta / (2 * (1 + theta))`. -/
theorem centralEndpointInformation_rpow_le_holder
    {M : ℕ} {theta eta : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2) :
    (centralEndpointInformation M theta eta) ^ (1 / (1 + theta)) ≤
      holderCentralMomentConstant theta eta *
        (M + 1 : ℝ) ^ (theta / (2 * (1 + theta))) := by
  let A := 2 * (3 : ℝ) ^ theta *
    (fixedSizeCentralMomentConstant theta eta *
      fractionalBinomialMassConstant theta)
  have hq : 0 < 1 + theta := by linarith
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
      (mul_pos
        (fixedSizeCentralMomentConstant_pos htheta0 htheta1 heta0 heta1)
        (fractionalBinomialMassConstant_pos htheta0 htheta1))
  have hinfo := centralEndpointInformation_le_fixedSize
    htheta0 htheta1 heta0 heta1 (M := M)
  change centralEndpointInformation M theta eta ≤
    A * (M + 1 : ℝ) ^ (theta / 2) at hinfo
  have hinfo0 : 0 ≤ centralEndpointInformation M theta eta := by
    unfold centralEndpointInformation centralLevelRenyiInformation
    positivity
  have hroot :
      (centralEndpointInformation M theta eta) ^ (1 / (1 + theta)) ≤
        (A * (M + 1 : ℝ) ^ (theta / 2)) ^ (1 / (1 + theta)) :=
    Real.rpow_le_rpow hinfo0 hinfo (by positivity)
  calc
    (centralEndpointInformation M theta eta) ^ (1 / (1 + theta)) ≤
        (A * (M + 1 : ℝ) ^ (theta / 2)) ^
          (1 / (1 + theta)) := hroot
    _ = A ^ (1 / (1 + theta)) *
          ((M + 1 : ℝ) ^ (theta / 2)) ^ (1 / (1 + theta)) := by
      rw [Real.mul_rpow hA.le (Real.rpow_nonneg (by positivity) _)]
    _ = A ^ (1 / (1 + theta)) *
          (M + 1 : ℝ) ^ (theta / (2 * (1 + theta))) := by
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ M + 1)]
      have hexp : (theta / 2) * (1 / (1 + theta)) =
          theta / (2 * (1 + theta)) := by
        field_simp [hq.ne']
      rw [hexp]
    _ = holderCentralMomentConstant theta eta *
          (M + 1 : ℝ) ^ (theta / (2 * (1 + theta))) := by rfl

/-- The exact target factor raised to the Holder power has exponential rate
`centralRenyiRate`. -/
theorem targetBinomialFactor_rpow_eq
    {C D theta : ℝ} (M : ℕ)
    (hC : 0 < C) (htheta : 0 < theta) :
    (C * Real.exp (-D * Real.log 3) *
        ((1 + Real.exp (-D * Real.log 3)) / 2) ^ M) ^
          (theta / (1 + theta)) =
      (C * Real.exp (-D * Real.log 3)) ^ (theta / (1 + theta)) *
        Real.exp (-centralRenyiRate theta D * M) := by
  have hq : 0 < 1 + theta := by linarith
  have hfront : 0 ≤ C * Real.exp (-D * Real.log 3) := by positivity
  rw [oddCountRate_pow_eq_exp]
  rw [Real.mul_rpow hfront (Real.exp_nonneg _)]
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  unfold centralRenyiRate
  field_simp [hq.ne']

/-- Direct Holder shell estimate after inserting the existing central moment.
The target-density constant appears with the sublinear Holder exponent. -/
theorem centralSourceEndpointBad_div_pow_le_holder_moment
    {S : Set ℕ} {C D theta eta : ℝ}
    (hS : QuantitativeDensity.IsCDDense S C D)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (M : ℕ) :
    ((centralSourceEndpointBad S M theta eta).card : ℝ) / (2 : ℝ) ^ M ≤
      (C * Real.exp (-D * Real.log 3)) ^
          (theta / (1 + theta)) *
        holderCentralMomentConstant theta eta *
        (M + 1 : ℝ) ^ (theta / (2 * (1 + theta))) *
        Real.exp (-centralRenyiRate theta D * M) := by
  have hbase := centralSourceEndpointBad_div_pow_le_holder
    hS M theta eta htheta0
  have hmoment := centralEndpointInformation_rpow_le_holder
    htheta0 htheta1 heta0 heta1 (M := M)
  have htarget0 : 0 ≤
      (C * Real.exp (-D * Real.log 3) *
        ((1 + Real.exp (-D * Real.log 3)) / 2) ^ M) ^
          (theta / (1 + theta)) := by
    apply Real.rpow_nonneg
    exact mul_nonneg
      (mul_nonneg hS.C_pos.le (Real.exp_nonneg _))
      (pow_nonneg (by positivity) _)
  calc
    ((centralSourceEndpointBad S M theta eta).card : ℝ) / (2 : ℝ) ^ M ≤
        (C * Real.exp (-D * Real.log 3) *
          ((1 + Real.exp (-D * Real.log 3)) / 2) ^ M) ^
            (theta / (1 + theta)) *
          (centralEndpointInformation M theta eta) ^
            (1 / (1 + theta)) := hbase
    _ ≤ (C * Real.exp (-D * Real.log 3) *
          ((1 + Real.exp (-D * Real.log 3)) / 2) ^ M) ^
            (theta / (1 + theta)) *
          (holderCentralMomentConstant theta eta *
            (M + 1 : ℝ) ^ (theta / (2 * (1 + theta)))) :=
      mul_le_mul_of_nonneg_left hmoment htarget0
    _ = (C * Real.exp (-D * Real.log 3)) ^
            (theta / (1 + theta)) *
          holderCentralMomentConstant theta eta *
          (M + 1 : ℝ) ^ (theta / (2 * (1 + theta))) *
          Real.exp (-centralRenyiRate theta D * M) := by
      rw [targetBinomialFactor_rpow_eq M hS.C_pos htheta0]
      ring

end

end FixedTotal

end CollatzEndpointTransport
