/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/
import CollatzEndpointTransport.Linear.RefinedCentralRenyiMomentTransport
import CollatzEndpointTransport.Linear.SharpCentralRenyiPullback

/-!
# Refined quantitative arbitrary-target endpoint transport

This module combines the fixed-size central endpoint-information estimate with
the discarded-cohort bounds and shell summation. The resulting one-block
operator has target exponent `theta / (1 + theta)` and inverse-density exponent
`theta / (2 * (1 + theta))`.
-/

namespace CollatzEndpointTransport

namespace FixedTotal

open scoped Real

noncomputable section

/-- Holder exponent applied to the target-density constant. -/
def holderTargetExponent (theta : ℝ) : ℝ :=
  theta / (1 + theta)

/-- Polynomial shell exponent left after the fixed-size central estimate. -/
def holderScaleExponent (theta : ℝ) : ℝ :=
  theta / (2 * (1 + theta))

theorem holderTargetExponent_pos
    {theta : ℝ} (htheta : 0 < theta) :
    0 < holderTargetExponent theta := by
  unfold holderTargetExponent
  positivity

theorem holderTargetExponent_lt_one
    {theta : ℝ} (htheta : 0 < theta) :
    holderTargetExponent theta < 1 := by
  unfold holderTargetExponent
  rw [div_lt_one (by linarith)]
  linarith

theorem holderScaleExponent_pos
    {theta : ℝ} (htheta : 0 < theta) :
    0 < holderScaleExponent theta := by
  unfold holderScaleExponent
  positivity

/-- The coefficient converting the absorbed central rate into the inverse
power `D ^ (-holderScaleExponent theta)`. -/
def refinedCentralRenyiInverseRateFactor
    (theta transport : ℝ) : ℝ :=
  let B := holderScaleExponent theta
  (((B / (1 - centralRenyiAbsorption theta transport)) *
      (centralRenyiAbsorption theta transport /
        (transport * Real.log 2))) ^ B)

theorem refinedCentralRenyiInverseRateFactor_pos
    {theta transport : ℝ}
    (htheta : 0 < theta)
    (htransport0 : 0 < transport)
    (htransport : transport < centralRenyiAsymptoticRate theta) :
    0 < refinedCentralRenyiInverseRateFactor theta transport := by
  have hB := holderScaleExponent_pos htheta
  have hz0 := centralRenyiAbsorption_pos htheta htransport0
  have hz1 := centralRenyiAbsorption_lt_one htheta htransport
  unfold refinedCentralRenyiInverseRateFactor
  dsimp only
  exact Real.rpow_pos_of_pos (mul_pos
    (div_pos hB (sub_pos.mpr hz1))
    (div_pos hz0 (mul_pos htransport0 (Real.log_pos (by norm_num))))) _

/-- Real-power conversion from the absorbed shell rate to the corresponding
inverse power of the input density exponent. -/
theorem refinedCentralRenyiMomentInverse_le
    {theta transport D : ℝ}
    (htheta : 0 < theta)
    (htransport0 : 0 < transport)
    (htransport : transport < centralRenyiAsymptoticRate theta)
    (hD0 : 0 < D)
    (hlinear : transport * D ≤
      centralRenyiShellRate theta transport D / Real.log 2) :
    (((1 - centralRenyiAbsorption theta transport) *
        centralRenyiRate theta D / holderScaleExponent theta) ^
          (-holderScaleExponent theta)) ≤
      refinedCentralRenyiInverseRateFactor theta transport *
        (D⁻¹) ^ holderScaleExponent theta := by
  let B := holderScaleExponent theta
  let zeta := centralRenyiAbsorption theta transport
  let r := centralRenyiRate theta D
  let q := (B / (1 - zeta)) *
    (zeta / (transport * Real.log 2))
  have hB : 0 < B := holderScaleExponent_pos htheta
  have hz0 : 0 < zeta := centralRenyiAbsorption_pos htheta htransport0
  have hz1 : zeta < 1 := centralRenyiAbsorption_lt_one htheta htransport
  have hr0 : 0 < r := centralRenyiRate_pos htheta hD0
  have hrInv := centralRenyiRate_inv_le htheta htransport0 hD0 hlinear
  have hcoef0 : 0 ≤ B / (1 - zeta) :=
    div_nonneg hB.le (sub_nonneg.mpr hz1.le)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hcore : (((1 - zeta) * r / B)⁻¹) ≤ q * D⁻¹ := by
    rw [show (((1 - zeta) * r / B)⁻¹) =
        (B / (1 - zeta)) * r⁻¹ by
      field_simp [sub_ne_zero.mpr hz1.ne, hr0.ne', hB.ne']]
    have hmul := mul_le_mul_of_nonneg_left hrInv hcoef0
    simpa [q, zeta, r, B, mul_assoc] using hmul
  have hbase0 : 0 ≤ (1 - zeta) * r / B :=
    (div_pos (mul_pos (sub_pos.mpr hz1) hr0) hB).le
  calc
    (((1 - centralRenyiAbsorption theta transport) *
        centralRenyiRate theta D / holderScaleExponent theta) ^
          (-holderScaleExponent theta)) =
        (((1 - zeta) * r / B)⁻¹) ^ B := by
      dsimp [zeta, r, B]
      rw [Real.rpow_neg_eq_inv_rpow]
    _ ≤ (q * D⁻¹) ^ B :=
      Real.rpow_le_rpow (inv_nonneg.mpr hbase0) hcore hB.le
    _ = q ^ B * (D⁻¹) ^ B := by
      rw [Real.mul_rpow hq0 (inv_nonneg.mpr hD0.le)]
    _ = refinedCentralRenyiInverseRateFactor theta transport *
          (D⁻¹) ^ holderScaleExponent theta := by
      rfl

/-- The target coefficient in the direct Holder estimate is at most the
Holder power of `C`. -/
theorem targetBinomialFront_rpow_le
    {C D theta : ℝ}
    (hC : 0 < C) (hD : 0 < D) (htheta : 0 < theta) :
    (C * Real.exp (-D * Real.log 3)) ^ holderTargetExponent theta ≤
      C ^ holderTargetExponent theta := by
  have hexp : Real.exp (-D * Real.log 3) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD.le)
      (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
  have hbase : C * Real.exp (-D * Real.log 3) ≤ C := by
    simpa using mul_le_mul_of_nonneg_left hexp hC.le
  exact Real.rpow_le_rpow (by positivity) hbase
    (holderTargetExponent_pos htheta).le

/-- Full finite-shell estimate before startup and polynomial absorption. -/
theorem sourceEndpointBad_div_pow_le_refined
    {S : Set ℕ} {C D theta eta : ℝ}
    (hS : QuantitativeDensity.IsCDDense S C D)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta) (hetaHalf : eta ≤ 1 / 2)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (M K : ℕ) (hKM : K ≤ M)
    (hK : (K : ℝ) ≤ eta * M / 8)
    (hetaM : 4 ≤ eta * M)
    (hstartup : ∀ N : ℕ, M - K ≤ N → N ≤ M →
      1 < N ∧
      (1 / 2 - eta) * N > 1 / 2 ∧
      2 * eta ≤ centralRenyiGap theta eta * ((N : ℝ) - 1) ∧
      (1 / 2 : ℝ) ≤
        (Real.log 2 / Real.log 3 - (1 / 2 + eta)) * N) :
    ((sourceEndpointBad S M).card : ℝ) / (2 ^ M : ℝ) ≤
      (((M + 1) * 2 ^ (M - K) : ℕ) : ℝ) / (2 ^ M : ℝ) +
        2 * Real.exp (-2 * (eta / 4) ^ 2 * M) +
        (C * Real.exp (-D * Real.log 3)) ^ holderTargetExponent theta *
          holderCentralMomentConstant theta eta *
          (M + 1 : ℝ) ^ holderScaleExponent theta *
          Real.exp (-centralRenyiRate theta D * M) := by
  have hsplit := card_sourceEndpointBad_le_discard_add_central S M theta eta
  have hdiscard := card_centralDiscardedSourceSet_cast_le
    hKM heta0 hetaHalf hK hetaM hstartup
  have hcentral := centralSourceEndpointBad_div_pow_le_holder_moment
    hS htheta0 htheta1 heta0 heta1 M
  have hpow : 0 < (2 : ℝ) ^ M := by positivity
  have hsplitR :
      ((sourceEndpointBad S M).card : ℝ) ≤
        (centralDiscardedSourceSet M theta eta).card +
          (centralSourceEndpointBad S M theta eta).card := by
    exact_mod_cast hsplit
  calc
    ((sourceEndpointBad S M).card : ℝ) / (2 ^ M : ℝ) ≤
        (((centralDiscardedSourceSet M theta eta).card : ℝ) +
          ((centralSourceEndpointBad S M theta eta).card : ℝ)) /
            (2 ^ M : ℝ) :=
      div_le_div_of_nonneg_right hsplitR hpow.le
    _ = ((centralDiscardedSourceSet M theta eta).card : ℝ) / (2 ^ M : ℝ) +
        ((centralSourceEndpointBad S M theta eta).card : ℝ) / (2 ^ M : ℝ) := by
      ring
    _ ≤ ((((M + 1) * 2 ^ (M - K) : ℕ) : ℝ) +
          (2 : ℝ) ^ M * (2 * Real.exp (-2 * (eta / 4) ^ 2 * M))) /
          (2 ^ M : ℝ) +
        (C * Real.exp (-D * Real.log 3)) ^ holderTargetExponent theta *
          holderCentralMomentConstant theta eta *
          (M + 1 : ℝ) ^ holderScaleExponent theta *
          Real.exp (-centralRenyiRate theta D * M) := by
      gcongr
      simpa [holderTargetExponent, holderScaleExponent] using hcentral
    _ = _ := by
      field_simp [hpow.ne']

/-- Startup-specialized version of the refined finite-shell estimate. -/
theorem sourceEndpointBad_div_pow_le_refined_startup
    {S : Set ℕ} {C D theta eta : ℝ}
    (hS : QuantitativeDensity.IsCDDense S C D)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (M : ℕ) (hM : centralRenyiStartupScale theta eta ≤ M) :
    ((sourceEndpointBad S M).card : ℝ) / (2 ^ M : ℝ) ≤
      ((((M + 1) *
          2 ^ (M - centralRenyiDiscardDepth eta M) : ℕ) : ℝ) /
          (2 ^ M : ℝ)) +
        2 * Real.exp (-2 * (eta / 4) ^ 2 * M) +
        (C * Real.exp (-D * Real.log 3)) ^ holderTargetExponent theta *
          holderCentralMomentConstant theta eta *
          (M + 1 : ℝ) ^ holderScaleExponent theta *
          Real.exp (-centralRenyiRate theta D * M) := by
  have hetaHalf : eta ≤ 1 / 2 := by
    have ha := centralRenyiAlpha_lt_log_ratio htheta0
    have hlog : Real.log 2 / Real.log 3 < 1 := by
      rw [div_lt_one (Real.log_pos (by norm_num))]
      exact Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)
    linarith
  obtain ⟨hKM, hK, hetaM, hstartup⟩ :=
    centralRenyi_startup htheta0 heta0 heta1 hM
  exact sourceEndpointBad_div_pow_le_refined
    hS htheta0 htheta1 heta0 hetaHalf heta1
    M (centralRenyiDiscardDepth eta M) hKM hK hetaM hstartup

/-- Uniform large-shell coefficient after absorbing the polynomial factor. -/
def refinedCentralRenyiLargeShellConstant
    (theta eta transport : ℝ) : ℝ :=
  let B := holderScaleExponent theta
  4 * ((eta * Real.log 2 / 16)⁻¹) + 2 +
    holderCentralMomentConstant theta eta *
      ((2 : ℝ) ^ B *
        refinedCentralRenyiInverseRateFactor theta transport)

theorem refinedCentralRenyiLargeShellConstant_pos
    {theta eta transport : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (htransport0 : 0 < transport)
    (htransport : transport < centralRenyiAsymptoticRate theta) :
    0 < refinedCentralRenyiLargeShellConstant theta eta transport := by
  have hholder := holderCentralMomentConstant_pos
    htheta0 htheta1 heta0 heta1
  have hinv := refinedCentralRenyiInverseRateFactor_pos
    htheta0 htransport0 htransport
  unfold refinedCentralRenyiLargeShellConstant
  dsimp only
  positivity

/-- Large-shell source estimate with the refined target and inverse-density
exponents. -/
theorem sourceEndpointBad_div_pow_le_refined_absorbed_large
    {S : Set ℕ} {C D theta eta transport : ℝ}
    (hS : QuantitativeDensity.IsCDDense S C D)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (htransport0 : 0 < transport)
    (htransport : transport < centralRenyiAsymptoticRate theta)
    (hlinear : transport * D ≤
      centralRenyiShellRate theta transport D / Real.log 2)
    (hcutLate : centralRenyiShellRate theta transport D ≤
      eta * Real.log 2 / 16)
    (hcutParity : centralRenyiShellRate theta transport D ≤ eta ^ 2 / 8)
    (M : ℕ) (hM : centralRenyiStartupScale theta eta ≤ M) :
    ((sourceEndpointBad S M).card : ℝ) / (2 ^ M : ℝ) ≤
      refinedCentralRenyiLargeShellConstant theta eta transport *
        (1 + C ^ holderTargetExponent theta) *
        (D⁻¹) ^ holderScaleExponent theta *
        Real.exp (-centralRenyiShellRate theta transport D * M) := by
  let B := holderScaleExponent theta
  let rho := holderTargetExponent theta
  let r := centralRenyiRate theta D
  let zeta := centralRenyiAbsorption theta transport
  let rs := centralRenyiShellRate theta transport D
  let rL := eta * Real.log 2 / 8
  let A := holderCentralMomentConstant theta eta
  let Q := refinedCentralRenyiInverseRateFactor theta transport
  let Z := (D⁻¹) ^ B
  have hB : 0 < B := holderScaleExponent_pos htheta0
  have hrho : 0 < rho := holderTargetExponent_pos htheta0
  have hr : 0 < r := centralRenyiRate_pos htheta0 hS.D_pos
  have hz0 : 0 < zeta := centralRenyiAbsorption_pos htheta0 htransport0
  have hz1 : zeta < 1 := centralRenyiAbsorption_lt_one htheta0 htransport
  have hrs : rs = zeta * r := rfl
  have hrL : 0 < rL := by dsimp [rL]; positivity
  have hA : 0 < A := by
    dsimp [A]
    exact holderCentralMomentConstant_pos htheta0 htheta1 heta0 heta1
  have hQ : 0 < Q := by
    dsimp [Q]
    exact refinedCentralRenyiInverseRateFactor_pos
      htheta0 htransport0 htransport
  have hZ1 : 1 ≤ Z := by
    dsimp [Z, B]
    exact Real.one_le_rpow ((one_le_inv₀ hS.D_pos).2 hS.D_le_one)
      (holderScaleExponent_pos htheta0).le
  have hZ0 : 0 ≤ Z := hZ1.trans' (by norm_num)
  have hM1 : (1 : ℝ) ≤ M := by
    have hscale : (4 : ℝ) ≤ centralRenyiStartupScale theta eta := by
      unfold centralRenyiStartupScale
      exact le_max_left _ _
    exact (show (1 : ℝ) ≤ 4 by norm_num).trans (hscale.trans hM)
  have hstart := sourceEndpointBad_div_pow_le_refined_startup
    hS htheta0 htheta1 heta0 heta1 M hM
  obtain ⟨hKM, _, _, _⟩ := centralRenyi_startup htheta0 heta0 heta1 hM
  have hlateRaw := centralRenyi_lateDiscardRatio_le eta M hKM
  have hlateAbs :
      (((((M + 1) * 2 ^ (M - centralRenyiDiscardDepth eta M) : ℕ) : ℝ) /
          (2 ^ M : ℝ))) ≤
        4 * ((eta * Real.log 2 / 16)⁻¹) * Real.exp (-rs * M) := by
    have hpoly := succ_mul_exp_neg_le hrL (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hM1
    have hhalfRate : (1 / 2 : ℝ) * rL = eta * Real.log 2 / 16 := by
      dsimp [rL]
      ring
    have hrate : rs ≤ (1 / 2 : ℝ) * rL := by
      rw [hhalfRate]
      exact hcutLate
    have hexp : Real.exp (-((1 / 2 : ℝ) * rL) * M) ≤
        Real.exp (-rs * M) := by
      apply Real.exp_le_exp.mpr
      nlinarith [show 0 ≤ (M : ℝ) by positivity]
    calc
      (((((M + 1) * 2 ^ (M - centralRenyiDiscardDepth eta M) : ℕ) : ℝ) /
          (2 ^ M : ℝ))) ≤
          2 * (M + 1 : ℝ) * Real.exp (-rL * M) := by
            simpa [rL] using hlateRaw
      _ ≤ 2 * (2 * (((1 - (1 / 2 : ℝ)) * rL)⁻¹) *
          Real.exp (-((1 / 2 : ℝ) * rL) * M)) := by
            rw [show 2 * (M + 1 : ℝ) * Real.exp (-rL * M) =
              2 * ((M + 1 : ℝ) * Real.exp (-rL * M)) by ring]
            exact mul_le_mul_of_nonneg_left hpoly (by norm_num)
      _ = 4 * ((eta * Real.log 2 / 16)⁻¹) *
          Real.exp (-((1 / 2 : ℝ) * rL) * M) := by
            rw [hhalfRate]
            ring
      _ ≤ 4 * ((eta * Real.log 2 / 16)⁻¹) * Real.exp (-rs * M) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
  have hparity :
      2 * Real.exp (-2 * (eta / 4) ^ 2 * M) ≤
        2 * Real.exp (-rs * M) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right hcutParity
      (show 0 ≤ (M : ℝ) by positivity)
    have hneg := neg_le_neg hmul
    simpa [rs, show 2 * (eta / 4) ^ 2 = eta ^ 2 / 8 by ring] using hneg
  have htarget :
      (C * Real.exp (-D * Real.log 3)) ^ rho ≤ C ^ rho := by
    simpa [rho] using targetBinomialFront_rpow_le
      hS.C_pos hS.D_pos htheta0
  have hmomentInverse := refinedCentralRenyiMomentInverse_le
    htheta0 htransport0 htransport hS.D_pos hlinear
  have hmoment :
      (C * Real.exp (-D * Real.log 3)) ^ rho * A *
          (M + 1 : ℝ) ^ B * Real.exp (-r * M) ≤
        (C ^ rho * A * ((2 : ℝ) ^ B * Q) * Z) *
          Real.exp (-rs * M) := by
    have hp := rpow_succ_mul_exp_neg_le hB hr hz0 hz1 hM1
    have hpD :
        (M + 1 : ℝ) ^ B * Real.exp (-r * M) ≤
          ((2 : ℝ) ^ B * Q * Z) * Real.exp (-rs * M) := by
      calc
        (M + 1 : ℝ) ^ B * Real.exp (-r * M) ≤
            (2 : ℝ) ^ B * (((1 - zeta) * r / B) ^ (-B)) *
              Real.exp (-(zeta * r) * M) := hp
        _ ≤ (2 : ℝ) ^ B * (Q * Z) *
              Real.exp (-(zeta * r) * M) := by
          have hmid : (((1 - zeta) * r / B) ^ (-B)) ≤ Q * Z := by
            simpa [zeta, r, B, Q, Z] using hmomentInverse
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmid
              (Real.rpow_nonneg (by norm_num) _))
            (Real.exp_nonneg _)
        _ = ((2 : ℝ) ^ B * Q * Z) * Real.exp (-rs * M) := by
          rw [hrs]
          ring
    have hfront0 : 0 ≤
        (C * Real.exp (-D * Real.log 3)) ^ rho * A :=
      mul_nonneg
        (Real.rpow_nonneg
          (mul_pos hS.C_pos (Real.exp_pos _)).le _)
        hA.le
    calc
      (C * Real.exp (-D * Real.log 3)) ^ rho * A *
          (M + 1 : ℝ) ^ B * Real.exp (-r * M) =
        ((C * Real.exp (-D * Real.log 3)) ^ rho * A) *
          ((M + 1 : ℝ) ^ B * Real.exp (-r * M)) := by ring
      _ ≤ ((C * Real.exp (-D * Real.log 3)) ^ rho * A) *
          (((2 : ℝ) ^ B * Q * Z) * Real.exp (-rs * M)) :=
        mul_le_mul_of_nonneg_left hpD hfront0
      _ ≤ (C ^ rho * A) *
          (((2 : ℝ) ^ B * Q * Z) * Real.exp (-rs * M)) := by
        gcongr
      _ = (C ^ rho * A * ((2 : ℝ) ^ B * Q) * Z) *
          Real.exp (-rs * M) := by ring
  let L := refinedCentralRenyiLargeShellConstant theta eta transport
  have hL : 0 < L := refinedCentralRenyiLargeShellConstant_pos
    htheta0 htheta1 heta0 heta1 htransport0 htransport
  have hmajor :
      (4 * ((eta * Real.log 2 / 16)⁻¹) + 2 +
          C ^ rho * A * ((2 : ℝ) ^ B * Q) * Z) *
          Real.exp (-rs * M) ≤
        L * (1 + C ^ rho) * Z * Real.exp (-rs * M) := by
    have hCrho0 : 0 ≤ C ^ rho := Real.rpow_nonneg hS.C_pos.le _
    have hbase0 : 0 ≤ 4 * ((eta * Real.log 2 / 16)⁻¹) + 2 := by
      positivity
    have hAQ0 : 0 ≤ A * ((2 : ℝ) ^ B * Q) := by positivity
    have hcoef :
        4 * ((eta * Real.log 2 / 16)⁻¹) + 2 +
            C ^ rho * A * ((2 : ℝ) ^ B * Q) * Z ≤
          L * (1 + C ^ rho) * Z := by
      dsimp [L, refinedCentralRenyiLargeShellConstant]
      nlinarith [mul_nonneg hbase0 (sub_nonneg.mpr hZ1),
        mul_nonneg hAQ0 (mul_nonneg hCrho0 (sub_nonneg.mpr hZ1))]
    exact mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _)
  calc
    ((sourceEndpointBad S M).card : ℝ) / (2 ^ M : ℝ) ≤
        (((((M + 1) * 2 ^ (M - centralRenyiDiscardDepth eta M) : ℕ) : ℝ) /
            (2 ^ M : ℝ)) +
          2 * Real.exp (-2 * (eta / 4) ^ 2 * M) +
          (C * Real.exp (-D * Real.log 3)) ^ rho * A *
            (M + 1 : ℝ) ^ B * Real.exp (-r * M)) := by
      simpa [A, B, rho, r] using hstart
    _ ≤ (4 * ((eta * Real.log 2 / 16)⁻¹) + 2 +
          C ^ rho * A * ((2 : ℝ) ^ B * Q) * Z) *
          Real.exp (-rs * M) := by
      exact (add_le_add (add_le_add hlateAbs hparity) hmoment).trans_eq (by ring)
    _ ≤ L * (1 + C ^ rho) * Z * Real.exp (-rs * M) := hmajor
    _ = _ := by rfl

/-- All-shell coefficient, including the finite startup range. -/
def refinedCentralRenyiShellConstant
    (theta eta transport : ℝ) : ℝ :=
  refinedCentralRenyiLargeShellConstant theta eta transport +
    Real.exp ((eta ^ 2 / 8) * centralRenyiStartupIndex theta eta)

theorem refinedCentralRenyiShellConstant_pos
    {theta eta transport : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (htransport0 : 0 < transport)
    (htransport : transport < centralRenyiAsymptoticRate theta) :
    0 < refinedCentralRenyiShellConstant theta eta transport := by
  unfold refinedCentralRenyiShellConstant
  exact add_pos
    (refinedCentralRenyiLargeShellConstant_pos
      htheta0 htheta1 heta0 heta1 htransport0 htransport)
    (Real.exp_pos _)

/-- Uniform refined source estimate on every dyadic shell. -/
theorem sourceEndpointBad_div_pow_le_refined_absorbed
    {S : Set ℕ} {C D theta eta transport : ℝ}
    (hS : QuantitativeDensity.IsCDDense S C D)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (htransport0 : 0 < transport)
    (htransport : transport < centralRenyiAsymptoticRate theta)
    (hlinear : transport * D ≤
      centralRenyiShellRate theta transport D / Real.log 2)
    (hcutLate : centralRenyiShellRate theta transport D ≤
      eta * Real.log 2 / 16)
    (hcutParity : centralRenyiShellRate theta transport D ≤ eta ^ 2 / 8)
    (M : ℕ) :
    ((sourceEndpointBad S M).card : ℝ) / (2 ^ M : ℝ) ≤
      refinedCentralRenyiShellConstant theta eta transport *
        (1 + C ^ holderTargetExponent theta) *
        (D⁻¹) ^ holderScaleExponent theta *
        Real.exp (-centralRenyiShellRate theta transport D * M) := by
  let rs := centralRenyiShellRate theta transport D
  let N0 := centralRenyiStartupIndex theta eta
  have hrs0 : 0 < rs := by
    dsimp [rs, centralRenyiShellRate]
    exact mul_pos (centralRenyiAbsorption_pos htheta0 htransport0)
      (centralRenyiRate_pos htheta0 hS.D_pos)
  by_cases hlarge : centralRenyiStartupScale theta eta ≤ M
  · have h := sourceEndpointBad_div_pow_le_refined_absorbed_large
      hS htheta0 htheta1 heta0 heta1 htransport0 htransport
      hlinear hcutLate hcutParity M hlarge
    have hcoef :
        refinedCentralRenyiLargeShellConstant theta eta transport ≤
          refinedCentralRenyiShellConstant theta eta transport := by
      unfold refinedCentralRenyiShellConstant
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    exact h.trans (by
      gcongr
      · exact Real.rpow_nonneg (inv_nonneg.mpr hS.D_pos.le) _
      · exact add_nonneg (by norm_num) (Real.rpow_nonneg hS.C_pos.le _))
  · have hscaleCeil : centralRenyiStartupScale theta eta ≤ N0 := by
      dsimp [N0, centralRenyiStartupIndex]
      exact Nat.le_ceil _
    have hMN0 : (M : ℝ) ≤ N0 := by
      by_contra hnot
      have hN0M : (N0 : ℝ) < M := lt_of_not_ge hnot
      exact hlarge (hscaleCeil.trans hN0M.le)
    have hcard : ((sourceEndpointBad S M).card : ℝ) ≤ 2 ^ M := by
      have hnat :
          (sourceEndpointBad S M).card ≤ Fintype.card (SourceCode M) :=
        Finset.card_le_univ _
      have hnat' : (sourceEndpointBad S M).card ≤ 2 ^ M := by
        calc
          (sourceEndpointBad S M).card ≤ Fintype.card (SourceCode M) := hnat
          _ = 2 ^ M := sourceCode_card M
      exact_mod_cast hnat'
    have hfrac :
        ((sourceEndpointBad S M).card : ℝ) / (2 ^ M : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).2 hcard
    have hone :
        1 ≤ Real.exp ((eta ^ 2 / 8) * N0) * Real.exp (-rs * M) := by
      rw [← Real.exp_add, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hrateN : rs * N0 ≤ (eta ^ 2 / 8) * N0 :=
        mul_le_mul_of_nonneg_right hcutParity (by positivity)
      nlinarith
    have hfront : 1 ≤
        (1 + C ^ holderTargetExponent theta) *
          (D⁻¹) ^ holderScaleExponent theta := by
      have hCrho0 : 0 ≤ C ^ holderTargetExponent theta :=
        Real.rpow_nonneg hS.C_pos.le _
      have hZ1 : 1 ≤ (D⁻¹) ^ holderScaleExponent theta :=
        Real.one_le_rpow ((one_le_inv₀ hS.D_pos).2 hS.D_le_one)
          (holderScaleExponent_pos htheta0).le
      nlinarith
    have hlargeNonneg : 0 ≤
        refinedCentralRenyiLargeShellConstant theta eta transport :=
      (refinedCentralRenyiLargeShellConstant_pos
        htheta0 htheta1 heta0 heta1 htransport0 htransport).le
    calc
      ((sourceEndpointBad S M).card : ℝ) / (2 ^ M : ℝ) ≤ 1 := hfrac
      _ ≤ Real.exp ((eta ^ 2 / 8) * N0) * Real.exp (-rs * M) := hone
      _ ≤ refinedCentralRenyiShellConstant theta eta transport *
          Real.exp (-rs * M) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        unfold refinedCentralRenyiShellConstant
        exact le_add_of_nonneg_left hlargeNonneg
      _ ≤ refinedCentralRenyiShellConstant theta eta transport *
          ((1 + C ^ holderTargetExponent theta) *
            (D⁻¹) ^ holderScaleExponent theta) *
          Real.exp (-rs * M) := by
        have hconst0 := (refinedCentralRenyiShellConstant_pos
          htheta0 htheta1 heta0 heta1 htransport0 htransport).le
        nlinarith [mul_nonneg hconst0 (sub_nonneg.mpr hfront), Real.exp_pos (-rs * M)]
      _ = _ := by ring

/-- Refined one-block arbitrary-target endpoint transport. -/
theorem quantitativeArbitraryTargetEndpointTransportRefined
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
          (K * (1 + C ^ holderTargetExponent theta) *
            (D⁻¹) ^ holderScaleExponent theta)
          (transport * D) := by
  have hthetaPos : 0 < theta := by linarith
  obtain ⟨Dcut, hDcut0, hDcut1, hcut⟩ :=
    exists_centralRenyi_full_cutoff
      hthetaPos heta0 htransport0 htransport
  let K := 2 * refinedCentralRenyiShellConstant theta eta transport /
    centralRenyiDenominatorFloor eta
  have hden := centralRenyiDenominatorFloor_pos hthetaPos heta0 heta1
  have hK : 0 < K := by
    dsimp [K]
    exact div_pos
      (mul_pos (by norm_num) (refinedCentralRenyiShellConstant_pos
        hthetaPos htheta1 heta0 heta1 htransport0 htransport)) hden
  refine ⟨Dcut, K, hDcut0, hDcut1, hK, ?_⟩
  intro S C D hS hDcut
  obtain ⟨hlinear, hcutLate, hcutParity⟩ :=
    hcut D hS.D_pos hDcut
  let A := refinedCentralRenyiShellConstant theta eta transport *
    (1 + C ^ holderTargetExponent theta) *
    (D⁻¹) ^ holderScaleExponent theta
  let rate := centralRenyiShellRate theta transport D
  have hA : 0 < A := by
    dsimp [A]
    have hCrho0 : 0 ≤ C ^ holderTargetExponent theta :=
      Real.rpow_nonneg hS.C_pos.le _
    exact mul_pos
      (mul_pos (refinedCentralRenyiShellConstant_pos
        hthetaPos htheta1 heta0 heta1 htransport0 htransport) (by linarith))
      (Real.rpow_pos_of_pos (inv_pos.mpr hS.D_pos) _)
  have hrate0 : 0 < rate := by
    dsimp [rate, centralRenyiShellRate]
    exact mul_pos (centralRenyiAbsorption_pos hthetaPos htransport0)
      (centralRenyiRate_pos hthetaPos hS.D_pos)
  have hrateLt : rate < Real.log 2 := by
    dsimp [rate]
    exact centralRenyiShellRate_lt_log_two
      hthetaPos htheta1 htransport0 htransport hS.D_pos
  have hshell : ∀ M : ℕ,
      ((QuantitativeDensity.shellBad
          (QuantitativeDensity.collatzPullback S) M).card : ℝ) ≤
        A * Real.exp (-rate * M) * (2 ^ M : ℝ) := by
    intro M
    rw [card_shellBad_collatzPullback_eq_sourceEndpointBad]
    have hsource := sourceEndpointBad_div_pow_le_refined_absorbed
      hS hthetaPos htheta1 heta0 heta1 htransport0 htransport
      hlinear hcutLate hcutParity M
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ M)).mp
      (by simpa [A, rate] using hsource)
  have hpull : QuantitativeDensity.IsCDDense
      (QuantitativeDensity.collatzPullback S)
      (2 * A / (2 * Real.exp (-rate) - 1))
      (rate / Real.log 2) :=
    QuantitativeDensity.isCDDense_of_shell_bound
      hA hrate0 hrateLt hshell
  have hdenBound :
      2 * Real.exp (-rate) - 1 ≥ centralRenyiDenominatorFloor eta := by
    dsimp [rate, centralRenyiDenominatorFloor]
    have hexp : Real.exp (-(eta ^ 2 / 8)) ≤
        Real.exp (-centralRenyiShellRate theta transport D) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hden0 : 0 < 2 * Real.exp (-rate) - 1 := by
    exact lt_of_lt_of_le hden hdenBound
  have hconstant :
      2 * A / (2 * Real.exp (-rate) - 1) ≤
        K * (1 + C ^ holderTargetExponent theta) *
          (D⁻¹) ^ holderScaleExponent theta := by
    have hinv := (inv_le_inv₀ hden0 hden).2 hdenBound
    dsimp [K, A]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have hfront0 : 0 ≤
        2 * refinedCentralRenyiShellConstant theta eta transport *
          (1 + C ^ holderTargetExponent theta) *
          (D⁻¹) ^ holderScaleExponent theta := by
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg (by norm_num)
            (refinedCentralRenyiShellConstant_pos
              hthetaPos htheta1 heta0 heta1 htransport0 htransport).le)
          (add_nonneg (by norm_num) (Real.rpow_nonneg hS.C_pos.le _)))
        (Real.rpow_nonneg (inv_nonneg.mpr hS.D_pos.le) _)
    calc
      2 * (refinedCentralRenyiShellConstant theta eta transport *
            (1 + C ^ holderTargetExponent theta) *
            (D⁻¹) ^ holderScaleExponent theta) *
          (2 * Real.exp (-rate) - 1)⁻¹ =
        (2 * refinedCentralRenyiShellConstant theta eta transport *
          (1 + C ^ holderTargetExponent theta) *
          (D⁻¹) ^ holderScaleExponent theta) *
          (2 * Real.exp (-rate) - 1)⁻¹ := by ring
      _ ≤ (2 * refinedCentralRenyiShellConstant theta eta transport *
          (1 + C ^ holderTargetExponent theta) *
          (D⁻¹) ^ holderScaleExponent theta) *
          (centralRenyiDenominatorFloor eta)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv hfront0
      _ = (2 * refinedCentralRenyiShellConstant theta eta transport *
          (centralRenyiDenominatorFloor eta)⁻¹) *
          (1 + C ^ holderTargetExponent theta) *
          (D⁻¹) ^ holderScaleExponent theta := by ring
  have hdegraded := hpull.degrade_exponent
    (mul_pos htransport0 hS.D_pos) hlinear
  exact hdegraded.mono_constant hconstant

end

end FixedTotal

end CollatzEndpointTransport
