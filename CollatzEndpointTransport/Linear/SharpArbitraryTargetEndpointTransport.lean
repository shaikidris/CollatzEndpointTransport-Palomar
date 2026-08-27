/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/
import CollatzEndpointTransport.Linear.SharpCentralRenyiPullback

/-!
# Sharp quantitative arbitrary-target endpoint transport

This module carries the sharp central endpoint-information estimate through
shell summation and the small-density cutoff.  The resulting one-block
transport constant has the paper exponent `1 + theta`, rather than the older
integer majorant `6`.
-/

namespace CollatzEndpointTransport

namespace FixedTotal

open scoped Real

noncomputable section

/-- All-shell constant retaining the sharp real moment exponent. -/
def sharpCentralRenyiShellConstant
    (C theta eta transport D : ℝ) : ℝ :=
  sharpCentralRenyiLargeShellConstant C theta eta transport D +
    Real.exp (centralRenyiShellRate theta transport D *
      centralRenyiStartupIndex theta eta)

theorem sharpCentralRenyiShellConstant_pos
    {C D theta eta transport : ℝ}
    (hC : 0 < C)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (_htransport0 : 0 < transport)
    (htransport : transport < centralRenyiAsymptoticRate theta)
    (hD0 : 0 < D) :
    0 < sharpCentralRenyiShellConstant C theta eta transport D := by
  have hz1 := centralRenyiAbsorption_lt_one htheta0 htransport
  have hr0 := centralRenyiRate_pos htheta0 hD0
  have hmoment := centralMomentConstant_pos htheta0 htheta1 heta0 heta1
  have hbase : 0 <
      (1 - centralRenyiAbsorption theta transport) *
        centralRenyiRate theta D / (1 + theta) := by
    exact div_pos (mul_pos (sub_pos.mpr hz1) hr0) (by linarith)
  unfold sharpCentralRenyiShellConstant sharpCentralRenyiLargeShellConstant
  positivity

/-- Uniform sharp shell estimate, including every finite startup shell. -/
theorem sourceEndpointBad_div_pow_le_centralRenyi_absorbed_sharp
    {S : Set ℕ} {C D theta eta transport : ℝ}
    (hS : QuantitativeDensity.IsCDDense S C D)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (htransport0 : 0 < transport)
    (htransport : transport < centralRenyiAsymptoticRate theta)
    (hcutLate : centralRenyiShellRate theta transport D ≤
      eta * Real.log 2 / 16)
    (hcutParity : centralRenyiShellRate theta transport D ≤ eta ^ 2 / 8)
    (M : ℕ) :
    ((sourceEndpointBad S M).card : ℝ) / (2 ^ M : ℝ) ≤
      sharpCentralRenyiShellConstant C theta eta transport D *
        Real.exp (-centralRenyiShellRate theta transport D * M) := by
  let rate := centralRenyiShellRate theta transport D
  let N0 := centralRenyiStartupIndex theta eta
  have hrate0 : 0 < rate := by
    dsimp [rate, centralRenyiShellRate]
    exact mul_pos (centralRenyiAbsorption_pos htheta0 htransport0)
      (centralRenyiRate_pos htheta0 hS.D_pos)
  by_cases hlarge : centralRenyiStartupScale theta eta ≤ M
  · have h := sourceEndpointBad_div_pow_le_centralRenyi_absorbed_large_sharp
      hS htheta0 htheta1 heta0 heta1 htransport0 htransport
      hcutLate hcutParity M hlarge
    have hcoef :
        sharpCentralRenyiLargeShellConstant C theta eta transport D ≤
          sharpCentralRenyiShellConstant C theta eta transport D := by
      unfold sharpCentralRenyiShellConstant
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    exact h.trans
      (mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _))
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
        1 ≤ Real.exp (rate * N0) * Real.exp (-rate * M) := by
      rw [← Real.exp_add, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hlargeNonneg :
        0 ≤ sharpCentralRenyiLargeShellConstant C theta eta transport D := by
      have hz1 := centralRenyiAbsorption_lt_one htheta0 htransport
      have hr0 := centralRenyiRate_pos htheta0 hS.D_pos
      have hmoment := centralMomentConstant_pos htheta0 htheta1 heta0 heta1
      have hbase : 0 <
          (1 - centralRenyiAbsorption theta transport) *
            centralRenyiRate theta D / (1 + theta) := by
        exact div_pos (mul_pos (sub_pos.mpr hz1) hr0) (by linarith)
      have hterm1 : 0 ≤ 4 * ((eta * Real.log 2 / 16)⁻¹) := by
        positivity
      have hterm2 : 0 ≤
          2 * (3 : ℝ) ^ theta * centralMomentConstant theta eta *
            ((2 : ℝ) ^ (1 + theta) *
              (((1 - centralRenyiAbsorption theta transport) *
                centralRenyiRate theta D / (1 + theta)) ^
                  (-(1 + theta)))) := by
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
            hmoment.le)
          (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
            (Real.rpow_nonneg hbase.le _))
      unfold sharpCentralRenyiLargeShellConstant
      nlinarith [hS.C_pos]
    calc
      ((sourceEndpointBad S M).card : ℝ) / (2 ^ M : ℝ) ≤ 1 := hfrac
      _ ≤ Real.exp (rate * N0) * Real.exp (-rate * M) := hone
      _ ≤ sharpCentralRenyiShellConstant C theta eta transport D *
          Real.exp (-rate * M) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        unfold sharpCentralRenyiShellConstant
        exact le_add_of_nonneg_left hlargeNonneg
      _ = _ := by rfl

/-- Prefix-density constant returned by sharp shell summation. -/
def sharpCentralRenyiPullbackConstant
    (C theta eta transport D : ℝ) : ℝ :=
  2 * sharpCentralRenyiShellConstant C theta eta transport D /
    (2 * Real.exp (-centralRenyiShellRate theta transport D) - 1)

theorem shellBad_collatzPullback_le_centralRenyi_sharp
    {S : Set ℕ} {C D theta eta transport : ℝ}
    (hS : QuantitativeDensity.IsCDDense S C D)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (htransport0 : 0 < transport)
    (htransport : transport < centralRenyiAsymptoticRate theta)
    (hcutLate : centralRenyiShellRate theta transport D ≤
      eta * Real.log 2 / 16)
    (hcutParity : centralRenyiShellRate theta transport D ≤ eta ^ 2 / 8)
    (M : ℕ) :
    ((QuantitativeDensity.shellBad
        (QuantitativeDensity.collatzPullback S) M).card : ℝ) ≤
      sharpCentralRenyiShellConstant C theta eta transport D *
        Real.exp (-centralRenyiShellRate theta transport D * M) *
        (2 ^ M : ℝ) := by
  rw [card_shellBad_collatzPullback_eq_sourceEndpointBad]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ M)).mp
    (sourceEndpointBad_div_pow_le_centralRenyi_absorbed_sharp
      hS htheta0 htheta1 heta0 heta1 htransport0 htransport
      hcutLate hcutParity M)

/-- Exact sharp one-block pullback before the final linear-rate degradation. -/
theorem collatzPullback_dense_centralRenyi_sharp
    {S : Set ℕ} {C D theta eta transport : ℝ}
    (hS : QuantitativeDensity.IsCDDense S C D)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (htransport0 : 0 < transport)
    (htransport : transport < centralRenyiAsymptoticRate theta)
    (hcutLate : centralRenyiShellRate theta transport D ≤
      eta * Real.log 2 / 16)
    (hcutParity : centralRenyiShellRate theta transport D ≤ eta ^ 2 / 8) :
    QuantitativeDensity.IsCDDense
      (QuantitativeDensity.collatzPullback S)
      (sharpCentralRenyiPullbackConstant C theta eta transport D)
      (centralRenyiShellRate theta transport D / Real.log 2) := by
  unfold sharpCentralRenyiPullbackConstant
  exact QuantitativeDensity.isCDDense_of_shell_bound
    (sharpCentralRenyiShellConstant_pos hS.C_pos htheta0 htheta1 heta0 heta1
      htransport0 htransport hS.D_pos)
    (mul_pos (centralRenyiAbsorption_pos htheta0 htransport0)
      (centralRenyiRate_pos htheta0 hS.D_pos))
    (centralRenyiShellRate_lt_log_two
      htheta0 htheta1 htransport0 htransport hS.D_pos)
    (shellBad_collatzPullback_le_centralRenyi_sharp
      hS htheta0 htheta1 heta0 heta1 htransport0 htransport
      hcutLate hcutParity)

/-- Fixed coefficient converting the nonlinear central rate into the sharp
real inverse power of the input density exponent. -/
def sharpCentralRenyiInverseRateFactor (theta transport : ℝ) : ℝ :=
  (((1 + theta) / (1 - centralRenyiAbsorption theta transport)) *
      (centralRenyiAbsorption theta transport /
        (transport * Real.log 2))) ^ (1 + theta)

theorem sharpCentralRenyiInverseRateFactor_nonneg
    {theta transport : ℝ}
    (htheta0 : 0 < theta)
    (htransport0 : 0 < transport)
    (htransport : transport < centralRenyiAsymptoticRate theta) :
    0 ≤ sharpCentralRenyiInverseRateFactor theta transport := by
  have hz0 := centralRenyiAbsorption_pos htheta0 htransport0
  have hz1 := centralRenyiAbsorption_lt_one htheta0 htransport
  unfold sharpCentralRenyiInverseRateFactor
  apply Real.rpow_nonneg
  exact mul_nonneg
    (div_nonneg (by linarith) (sub_nonneg.mpr hz1.le))
    (div_nonneg hz0.le
      (mul_nonneg htransport0.le
        (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le))

theorem sharpCentralRenyiMomentInverse_le
    {theta transport D : ℝ}
    (htheta0 : 0 < theta)
    (htransport0 : 0 < transport)
    (htransport : transport < centralRenyiAsymptoticRate theta)
    (hD0 : 0 < D)
    (hlinear : transport * D ≤
      centralRenyiShellRate theta transport D / Real.log 2) :
    (((1 - centralRenyiAbsorption theta transport) *
        centralRenyiRate theta D / (1 + theta)) ^ (-(1 + theta))) ≤
      sharpCentralRenyiInverseRateFactor theta transport *
        (D⁻¹) ^ (1 + theta) := by
  let B := 1 + theta
  let zeta := centralRenyiAbsorption theta transport
  let r := centralRenyiRate theta D
  let q := (B / (1 - zeta)) * (zeta / (transport * Real.log 2))
  have hB : 0 < B := by dsimp [B]; linarith
  have hz0 : 0 < zeta := centralRenyiAbsorption_pos htheta0 htransport0
  have hz1 : zeta < 1 := centralRenyiAbsorption_lt_one htheta0 htransport
  have hr0 : 0 < r := centralRenyiRate_pos htheta0 hD0
  have hrInv := centralRenyiRate_inv_le htheta0 htransport0 hD0 hlinear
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
        centralRenyiRate theta D / (1 + theta)) ^ (-(1 + theta))) =
        (((1 - zeta) * r / B)⁻¹) ^ B := by
      dsimp [zeta, r, B]
      rw [Real.rpow_neg_eq_inv_rpow]
    _ ≤ (q * D⁻¹) ^ B :=
      Real.rpow_le_rpow (inv_nonneg.mpr hbase0) hcore hB.le
    _ = q ^ B * (D⁻¹) ^ B := by
      rw [Real.mul_rpow hq0 (inv_nonneg.mpr hD0.le)]
    _ = sharpCentralRenyiInverseRateFactor theta transport *
          (D⁻¹) ^ (1 + theta) := by
      rfl

/-- Uniform shell prefactor for the sharp endpoint-density stage. -/
def sharpCentralRenyiStageShellConstant
    (theta eta transport : ℝ) : ℝ :=
  4 + 4 * ((eta * Real.log 2 / 16)⁻¹) +
    Real.exp ((eta ^ 2 / 8) * centralRenyiStartupIndex theta eta) +
    (2 * (3 : ℝ) ^ theta * centralMomentConstant theta eta) *
      ((2 : ℝ) ^ (1 + theta) *
        sharpCentralRenyiInverseRateFactor theta transport)

theorem sharpCentralRenyiShellConstant_le_stage
    {C D theta eta transport : ℝ}
    (hC : 0 < C) (hD0 : 0 < D) (hD1 : D ≤ 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (htransport0 : 0 < transport)
    (htransport : transport < centralRenyiAsymptoticRate theta)
    (hlinear : transport * D ≤
      centralRenyiShellRate theta transport D / Real.log 2)
    (hcutParity : centralRenyiShellRate theta transport D ≤ eta ^ 2 / 8) :
    sharpCentralRenyiShellConstant C theta eta transport D ≤
      sharpCentralRenyiStageShellConstant theta eta transport *
        (C + 1) * (D⁻¹) ^ (1 + theta) := by
  let B := 1 + theta
  let zeta := centralRenyiAbsorption theta transport
  let r := centralRenyiRate theta D
  let A := 2 * (3 : ℝ) ^ theta * centralMomentConstant theta eta
  let Z := (D⁻¹) ^ B
  let P := 3 + 4 * ((eta * Real.log 2 / 16)⁻¹) +
    Real.exp ((eta ^ 2 / 8) * centralRenyiStartupIndex theta eta)
  let Q := A * ((2 : ℝ) ^ B *
    sharpCentralRenyiInverseRateFactor theta transport)
  have hB : 0 < B := by dsimp [B]; linarith
  have hZ1 : 1 ≤ Z := by
    dsimp [Z]
    exact Real.one_le_rpow ((one_le_inv₀ hD0).2 hD1) hB.le
  have hZ0 : 0 ≤ Z := Real.rpow_nonneg (inv_nonneg.mpr hD0.le) _
  have hA0 : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
      (centralMomentConstant_pos htheta0 htheta1 heta0 heta1).le
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hfactor0 : 0 ≤ sharpCentralRenyiInverseRateFactor theta transport :=
    sharpCentralRenyiInverseRateFactor_nonneg
      htheta0 htransport0 htransport
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hmoment := sharpCentralRenyiMomentInverse_le
    htheta0 htransport0 htransport hD0 hlinear
  have hmoment' :
      A * ((2 : ℝ) ^ B * (((1 - zeta) * r / B) ^ (-B))) ≤ Q * Z := by
    calc
      A * ((2 : ℝ) ^ B * (((1 - zeta) * r / B) ^ (-B))) =
          (A * (2 : ℝ) ^ B) * (((1 - zeta) * r / B) ^ (-B)) := by ring
      _ ≤ (A * (2 : ℝ) ^ B) *
          (sharpCentralRenyiInverseRateFactor theta transport *
            (D⁻¹) ^ (1 + theta)) := by
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg hA0 (Real.rpow_nonneg (by norm_num) _))
        simpa [zeta, r, B] using hmoment
      _ = Q * Z := by dsimp [Q, Z, B]; ring
  have hstartup :
      Real.exp (centralRenyiShellRate theta transport D *
          centralRenyiStartupIndex theta eta) ≤
        Real.exp ((eta ^ 2 / 8) *
          centralRenyiStartupIndex theta eta) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hcutParity (by positivity)
  have hshell :
      sharpCentralRenyiShellConstant C theta eta transport D ≤
        C + P + Q * Z := by
    unfold sharpCentralRenyiShellConstant sharpCentralRenyiLargeShellConstant
    calc
      C + 2 + 4 * (eta * Real.log 2 / 16)⁻¹ +
              2 * 3 ^ theta * centralMomentConstant theta eta *
                (2 ^ (1 + theta) *
                  (((1 - centralRenyiAbsorption theta transport) *
                    centralRenyiRate theta D / (1 + theta)) ^
                      (-(1 + theta)))) +
            Real.exp (centralRenyiShellRate theta transport D *
              centralRenyiStartupIndex theta eta)
          ≤ C + 2 + 4 * (eta * Real.log 2 / 16)⁻¹ + Q * Z +
            Real.exp ((eta ^ 2 / 8) *
              centralRenyiStartupIndex theta eta) := by
        gcongr
      _ ≤ C + P + Q * Z := by
        dsimp [P]
        linarith
  have hmajor :
      C + P + Q * Z ≤ (1 + P + Q) * (C + 1) * Z := by
    have hC1 : 0 ≤ C + 1 := by linarith
    have hCP0 : 0 ≤ C + P := by linarith
    have hfirst : C + P + Q * Z ≤ (C + P + Q) * Z := by
      nlinarith [mul_nonneg hCP0 (sub_nonneg.mpr hZ1)]
    have hcoef : C + P + Q ≤ (1 + P + Q) * (C + 1) := by
      nlinarith [mul_nonneg hP0 hC.le, mul_nonneg hQ0 hC.le]
    exact hfirst.trans (mul_le_mul_of_nonneg_right hcoef hZ0)
  have hstage :
      sharpCentralRenyiStageShellConstant theta eta transport = 1 + P + Q := by
    dsimp [sharpCentralRenyiStageShellConstant, P, Q, A, B]
    ring
  change sharpCentralRenyiShellConstant C theta eta transport D ≤
    sharpCentralRenyiStageShellConstant theta eta transport * (C + 1) * Z
  rw [hstage]
  exact hshell.trans hmajor

/-- Fixed prefactor for one sharp central higher-Renyi endpoint stage. -/
def sharpCentralRenyiStageConstant
    (theta eta transport : ℝ) : ℝ :=
  2 * sharpCentralRenyiStageShellConstant theta eta transport /
    centralRenyiDenominatorFloor eta

theorem sharpCentralRenyiStageConstant_pos
    {theta eta transport : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (htransport0 : 0 < transport)
    (htransport : transport < centralRenyiAsymptoticRate theta) :
    0 < sharpCentralRenyiStageConstant theta eta transport := by
  have hden := centralRenyiDenominatorFloor_pos htheta0 heta0 heta1
  have hmoment := centralMomentConstant_pos htheta0 htheta1 heta0 heta1
  have hfactor : 0 ≤ sharpCentralRenyiInverseRateFactor theta transport :=
    sharpCentralRenyiInverseRateFactor_nonneg
      htheta0 htransport0 htransport
  unfold sharpCentralRenyiStageConstant sharpCentralRenyiStageShellConstant
  positivity

theorem sharpCentralRenyiPullbackConstant_le_stage
    {C D theta eta transport : ℝ}
    (hC : 0 < C) (hD0 : 0 < D) (hD1 : D ≤ 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (htransport0 : 0 < transport)
    (htransport : transport < centralRenyiAsymptoticRate theta)
    (hlinear : transport * D ≤
      centralRenyiShellRate theta transport D / Real.log 2)
    (hcutParity : centralRenyiShellRate theta transport D ≤ eta ^ 2 / 8) :
    sharpCentralRenyiPullbackConstant C theta eta transport D ≤
      sharpCentralRenyiStageConstant theta eta transport *
        (C + 1) * (D⁻¹) ^ (1 + theta) := by
  let rate := centralRenyiShellRate theta transport D
  let den := 2 * Real.exp (-rate) - 1
  let floor := centralRenyiDenominatorFloor eta
  have hfloor0 := centralRenyiDenominatorFloor_pos htheta0 heta0 heta1
  have hrateLt := centralRenyiShellRate_lt_log_two
    htheta0 htheta1 htransport0 htransport hD0
  have hden0 : 0 < den := by
    dsimp [den]
    have h := Real.exp_lt_exp.mpr (by linarith : -Real.log 2 < -rate)
    have heq : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    rw [heq] at h
    linarith
  have hfloorDen : floor ≤ den := by
    dsimp [floor, centralRenyiDenominatorFloor, den]
    have hexp : Real.exp (-(eta ^ 2 / 8)) ≤ Real.exp (-rate) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hinv : den⁻¹ ≤ floor⁻¹ :=
    (inv_le_inv₀ hden0 hfloor0).2 hfloorDen
  have hshell := sharpCentralRenyiShellConstant_le_stage
    hC hD0 hD1 htheta0 htheta1 heta0 heta1 htransport0 htransport
      hlinear hcutParity
  have hstage0 : 0 ≤ sharpCentralRenyiStageShellConstant theta eta transport := by
    have hmoment := centralMomentConstant_pos htheta0 htheta1 heta0 heta1
    have hfactor : 0 ≤ sharpCentralRenyiInverseRateFactor theta transport :=
      sharpCentralRenyiInverseRateFactor_nonneg
        htheta0 htransport0 htransport
    unfold sharpCentralRenyiStageShellConstant
    positivity
  unfold sharpCentralRenyiPullbackConstant sharpCentralRenyiStageConstant
  dsimp [den, floor] at hinv
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc
    2 * sharpCentralRenyiShellConstant C theta eta transport D *
          (2 * Real.exp (-centralRenyiShellRate theta transport D) - 1)⁻¹
        ≤ 2 *
            (sharpCentralRenyiStageShellConstant theta eta transport *
              (C + 1) * (D⁻¹) ^ (1 + theta)) *
            (2 * Real.exp (-centralRenyiShellRate theta transport D) - 1)⁻¹ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hshell (by norm_num))
        (inv_nonneg.mpr hden0.le)
    _ ≤ 2 *
            (sharpCentralRenyiStageShellConstant theta eta transport *
              (C + 1) * (D⁻¹) ^ (1 + theta)) *
            (centralRenyiDenominatorFloor eta)⁻¹ := by
      have hinner : 0 ≤
          sharpCentralRenyiStageShellConstant theta eta transport *
            (C + 1) * (D⁻¹) ^ (1 + theta) :=
        mul_nonneg (mul_nonneg hstage0 (by linarith : 0 ≤ C + 1))
          (Real.rpow_nonneg (inv_nonneg.mpr hD0.le) _)
      exact mul_le_mul_of_nonneg_left hinv
        (mul_nonneg (by norm_num) hinner)
    _ = 2 * sharpCentralRenyiStageShellConstant theta eta transport *
          (centralRenyiDenominatorFloor eta)⁻¹ *
          (C + 1) * (D⁻¹) ^ (1 + theta) := by
      ring

/-- **Sharp quantitative arbitrary-target endpoint transport.**

The constants are uniform in the target and in `C,D`.  The density prefactor
retains the real exponent `1 + theta` from the central fixed-total moment. -/
theorem quantitativeArbitraryTargetEndpointTransportSharp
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
          (K * (C + 1) * (D⁻¹) ^ (1 + theta))
          (transport * D) := by
  have hthetaPos : 0 < theta := by linarith
  obtain ⟨Dcut, hDcut0, hDcut1, hcut⟩ :=
    exists_centralRenyi_full_cutoff
      hthetaPos heta0 htransport0 htransport
  let K := sharpCentralRenyiStageConstant theta eta transport
  have hK : 0 < K := by
    dsimp [K]
    exact sharpCentralRenyiStageConstant_pos
      hthetaPos htheta1 heta0 heta1 htransport0 htransport
  refine ⟨Dcut, K, hDcut0, hDcut1, hK, ?_⟩
  intro S C D hS hDcut
  obtain ⟨hlinear, hcutLate, hcutParity⟩ :=
    hcut D hS.D_pos hDcut
  have hpull := collatzPullback_dense_centralRenyi_sharp
    hS hthetaPos htheta1 heta0 heta1 htransport0 htransport
      hcutLate hcutParity
  have hdegraded := hpull.degrade_exponent
    (mul_pos htransport0 hS.D_pos) hlinear
  have hconstant := sharpCentralRenyiPullbackConstant_le_stage
    hS.C_pos hS.D_pos hS.D_le_one
      hthetaPos htheta1 heta0 heta1 htransport0 htransport
      hlinear hcutParity
  exact hdegraded.mono_constant hconstant

end

end FixedTotal

end CollatzEndpointTransport
