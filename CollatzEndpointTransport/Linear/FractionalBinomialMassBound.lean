/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/
import CollatzEndpointTransport.Linear.FractionalBinomialMass
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fractional-Mass Bound for the Symmetric Binomial Law

This module combines the annular Gaussian estimate with finite-set concavity.
It proves that the sum of the `(1 - theta)` powers of the binomial masses on
`H` bits is bounded by a constant depending only on `theta` times
`(H + 1)^(theta / 2)`.
-/

namespace CollatzEndpointTransport

namespace FixedTotal

open Nat Finset
open scoped Real

noncomputable section

set_option maxHeartbeats 400000

/-- Finite-set concavity with the total mass retained explicitly. -/
theorem sum_rpow_one_sub_le_card_rpow_mul_sum_rpow
    {ι : Type*} (U : Finset ι) (p : ι → ℝ)
    {theta : ℝ} (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hp : ∀ i ∈ U, 0 ≤ p i) :
    ∑ i ∈ U, (p i) ^ (1 - theta) ≤
      (U.card : ℝ) ^ theta * (∑ i ∈ U, p i) ^ (1 - theta) := by
  by_cases hU : U = ∅
  · simp [hU, Real.zero_rpow htheta0.ne']
  have hcardNat : 0 < U.card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU)
  have hcard : 0 < (U.card : ℝ) := Nat.cast_pos.mpr hcardNat
  let w : ι → ℝ := fun _ => (U.card : ℝ)⁻¹
  let q : ι → ℝ := fun i => (U.card : ℝ) * p i
  have hwsum : ∑ i ∈ U, w i = 1 := by
    simp [w, hcard.ne']
  have hw0 : ∀ i ∈ U, 0 ≤ w i := by
    intro i hi
    dsimp [w]
    positivity
  have hqmem : ∀ i ∈ U, q i ∈ Set.Ici (0 : ℝ) := by
    intro i hi
    exact Set.mem_Ici.mpr (mul_nonneg hcard.le (hp i hi))
  have hconc := Real.concaveOn_rpow
    (p := 1 - theta) (by linarith) (by linarith)
  have hj := hconc.le_map_sum hw0 hwsum hqmem
  have hleft :
      ∑ i ∈ U, w i • ((q i) ^ (1 - theta)) =
        (U.card : ℝ) ^ (-theta) *
          ∑ i ∈ U, (p i) ^ (1 - theta) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [smul_eq_mul]
    dsimp [w, q]
    rw [Real.mul_rpow hcard.le (hp i hi)]
    rw [Real.rpow_one_sub' hcard.le (by linarith : 1 - theta ≠ 0)]
    rw [Real.rpow_neg hcard.le]
    field_simp [hcard.ne', (Real.rpow_pos_of_pos hcard _).ne']
  have hright :
      (∑ i ∈ U, w i • q i) ^ (1 - theta) =
        (∑ i ∈ U, p i) ^ (1 - theta) := by
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp only [smul_eq_mul]
    dsimp [w, q]
    field_simp [hcard.ne']
  rw [hleft, hright] at hj
  have hpowPos : 0 < (U.card : ℝ) ^ (-theta) :=
    Real.rpow_pos_of_pos hcard _
  have hdiv :
      ∑ i ∈ U, (p i) ^ (1 - theta) ≤
        (∑ i ∈ U, p i) ^ (1 - theta) /
          (U.card : ℝ) ^ (-theta) :=
    (le_div_iff₀ hpowPos).2 (by simpa [mul_comm] using hj)
  calc
    ∑ i ∈ U, (p i) ^ (1 - theta) ≤
        (∑ i ∈ U, p i) ^ (1 - theta) /
          (U.card : ℝ) ^ (-theta) := hdiv
    _ = (U.card : ℝ) ^ theta *
          (∑ i ∈ U, p i) ^ (1 - theta) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hcard.le]
      ring_nf

/-- The cardinality contribution of every annulus has square-root scale. -/
theorem binomialAnnulus_card_rpow_le
    {H j : ℕ} {theta : ℝ} (htheta0 : 0 < theta) :
    ((binomialAnnulus H j).card : ℝ) ^ theta ≤
      (8 : ℝ) ^ theta * (H + 1 : ℝ) ^ (theta / 2) := by
  have hcardNat := binomialAnnulus_card_le H j
  have hcard : ((binomialAnnulus H j).card : ℝ) ≤
      2 * (binomialAnnulusWidth H : ℝ) := by exact_mod_cast hcardNat
  have hsqrtNat : (Nat.sqrt H : ℝ) ≤ Real.sqrt H :=
    Real.nat_sqrt_le_real_sqrt
  have hsqrtMono : Real.sqrt (H : ℝ) ≤ Real.sqrt (H + 1 : ℝ) := by
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrtOne : 1 ≤ Real.sqrt (H + 1 : ℝ) := by
    rw [Real.one_le_sqrt]
    norm_num
  have hwidth : (binomialAnnulusWidth H : ℝ) ≤
      4 * Real.sqrt (H + 1 : ℝ) := by
    unfold binomialAnnulusWidth
    push_cast
    nlinarith
  have hcardSqrt : ((binomialAnnulus H j).card : ℝ) ≤
      8 * Real.sqrt (H + 1 : ℝ) := by nlinarith
  calc
    ((binomialAnnulus H j).card : ℝ) ^ theta ≤
        (8 * Real.sqrt (H + 1 : ℝ)) ^ theta :=
      Real.rpow_le_rpow (by positivity) hcardSqrt htheta0.le
    _ = (8 : ℝ) ^ theta * (H + 1 : ℝ) ^ (theta / 2) := by
      rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _)]
      rw [Real.rpow_div_two_eq_sqrt theta (by positivity)]

/-- Concavity and the Gaussian annulus-mass estimate, before summing annuli. -/
theorem sum_fractional_symmetricBinomialMass_annulus_le
    {H j : ℕ} {theta : ℝ}
    (hH : 0 < H) (htheta0 : 0 < theta) (htheta1 : theta < 1) :
    (∑ k ∈ binomialAnnulus H j,
        (symmetricBinomialMass H k) ^ (1 - theta)) ≤
      ((8 : ℝ) ^ theta * (H + 1 : ℝ) ^ (theta / 2)) *
        (2 * Real.exp (-2 * (j : ℝ) ^ 2)) ^ (1 - theta) := by
  have hconc := sum_rpow_one_sub_le_card_rpow_mul_sum_rpow
    (binomialAnnulus H j) (symmetricBinomialMass H)
    htheta0 htheta1
    (fun k hk => by unfold symmetricBinomialMass; positivity)
  have hcard := binomialAnnulus_card_rpow_le
    (H := H) (j := j) htheta0
  have hmass := sum_symmetricBinomialMass_annulus_le
    (H := H) (j := j) hH
  have hmassPow :
      (∑ k ∈ binomialAnnulus H j, symmetricBinomialMass H k) ^
          (1 - theta) ≤
        (2 * Real.exp (-2 * (j : ℝ) ^ 2)) ^ (1 - theta) := by
    exact Real.rpow_le_rpow
      (Finset.sum_nonneg fun k hk => by unfold symmetricBinomialMass; positivity)
      hmass (by linarith)
  calc
    (∑ k ∈ binomialAnnulus H j,
        (symmetricBinomialMass H k) ^ (1 - theta)) ≤
        ((binomialAnnulus H j).card : ℝ) ^ theta *
          (∑ k ∈ binomialAnnulus H j, symmetricBinomialMass H k) ^
            (1 - theta) := hconc
    _ ≤ ((8 : ℝ) ^ theta * (H + 1 : ℝ) ^ (theta / 2)) *
          (2 * Real.exp (-2 * (j : ℝ) ^ 2)) ^ (1 - theta) := by
      exact mul_le_mul hcard hmassPow
        (Real.rpow_nonneg (Finset.sum_nonneg fun k hk => by
          unfold symmetricBinomialMass
          positivity) _)
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (Real.rpow_nonneg (by positivity) _))

/-- The Gaussian annular profile is bounded by a geometric profile. -/
theorem annular_fractional_decay_le_geometric
    {j : ℕ} {theta : ℝ} (htheta0 : 0 < theta) (htheta1 : theta < 1) :
    (2 * Real.exp (-2 * (j : ℝ) ^ 2)) ^ (1 - theta) ≤
      (2 : ℝ) ^ (1 - theta) *
        (Real.exp (-2 * (1 - theta))) ^ j := by
  rw [Real.mul_rpow (by norm_num) (Real.exp_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
  rw [← Real.exp_mul]
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hjNat : j ≤ j * j := Nat.le_mul_self j
  have hj : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
    exact_mod_cast (by simpa [pow_two] using hjNat)
  nlinarith

/-- A convenient explicit constant for the fractional binomial-mass bound. -/
def fractionalBinomialMassConstant (theta : ℝ) : ℝ :=
  (8 : ℝ) ^ theta * (2 : ℝ) ^ (1 - theta) *
    (1 - Real.exp (-2 * (1 - theta)))⁻¹

theorem fractionalBinomialMassConstant_pos
    {theta : ℝ} (htheta0 : 0 < theta) (htheta1 : theta < 1) :
    0 < fractionalBinomialMassConstant theta := by
  unfold fractionalBinomialMassConstant
  have hq : Real.exp (-2 * (1 - theta)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  positivity

/-- The finite Gaussian annular profile is bounded by its geometric majorant. -/
theorem sum_annular_fractional_decay_le
    (H : ℕ) {theta : ℝ} (htheta0 : 0 < theta) (htheta1 : theta < 1) :
    (∑ j ∈ Finset.range (H + 1),
        (2 * Real.exp (-2 * (j : ℝ) ^ 2)) ^ (1 - theta)) ≤
      (2 : ℝ) ^ (1 - theta) *
        (1 - Real.exp (-2 * (1 - theta)))⁻¹ := by
  let q := Real.exp (-2 * (1 - theta))
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    dsimp [q]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom :
      (∑ j ∈ Finset.range (H + 1), q ^ j) ≤ (1 - q)⁻¹ := by
    have hsummable := summable_geometric_of_lt_one hq0 hq1
    have hfinite := hsummable.sum_le_tsum (Finset.range (H + 1))
      (fun j hj => pow_nonneg hq0 j)
    rw [tsum_geometric_of_lt_one hq0 hq1] at hfinite
    exact hfinite
  calc
    (∑ j ∈ Finset.range (H + 1),
        (2 * Real.exp (-2 * (j : ℝ) ^ 2)) ^ (1 - theta)) ≤
        ∑ j ∈ Finset.range (H + 1),
          (2 : ℝ) ^ (1 - theta) * q ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      simpa [q] using annular_fractional_decay_le_geometric
        (j := j) htheta0 htheta1
    _ = (2 : ℝ) ^ (1 - theta) *
          ∑ j ∈ Finset.range (H + 1), q ^ j := by
      rw [Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ (1 - theta) * (1 - q)⁻¹ := by
      exact mul_le_mul_of_nonneg_left hgeom (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (1 - theta) *
          (1 - Real.exp (-2 * (1 - theta)))⁻¹ := by rfl

/-- Fractional masses of the symmetric binomial law have square-root order. -/
theorem sum_fractional_symmetricBinomialMass_le
    {H : ℕ} {theta : ℝ}
    (hH : 0 < H) (htheta0 : 0 < theta) (htheta1 : theta < 1) :
    (∑ k ∈ Finset.range (H + 1),
        (symmetricBinomialMass H k) ^ (1 - theta)) ≤
      fractionalBinomialMassConstant theta *
        (H + 1 : ℝ) ^ (theta / 2) := by
  let scale := (8 : ℝ) ^ theta * (H + 1 : ℝ) ^ (theta / 2)
  have hscale0 : 0 ≤ scale := by
    dsimp [scale]
    positivity
  have hannulus : ∀ j ∈ Finset.range (H + 1),
      (∑ k ∈ binomialAnnulus H j,
          (symmetricBinomialMass H k) ^ (1 - theta)) ≤
        scale * (2 * Real.exp (-2 * (j : ℝ) ^ 2)) ^ (1 - theta) := by
    intro j hj
    simpa [scale] using sum_fractional_symmetricBinomialMass_annulus_le
      (H := H) (j := j) hH htheta0 htheta1
  have hdecay := sum_annular_fractional_decay_le H htheta0 htheta1
  calc
    (∑ k ∈ Finset.range (H + 1),
        (symmetricBinomialMass H k) ^ (1 - theta)) =
        ∑ j ∈ Finset.range (H + 1),
          ∑ k ∈ binomialAnnulus H j,
            (symmetricBinomialMass H k) ^ (1 - theta) :=
      sum_binomialAnnuli _
    _ ≤ ∑ j ∈ Finset.range (H + 1),
          scale * (2 * Real.exp (-2 * (j : ℝ) ^ 2)) ^ (1 - theta) :=
      Finset.sum_le_sum hannulus
    _ = scale *
          ∑ j ∈ Finset.range (H + 1),
            (2 * Real.exp (-2 * (j : ℝ) ^ 2)) ^ (1 - theta) := by
      rw [Finset.mul_sum]
    _ ≤ scale * ((2 : ℝ) ^ (1 - theta) *
          (1 - Real.exp (-2 * (1 - theta)))⁻¹) :=
      mul_le_mul_of_nonneg_left hdecay hscale0
    _ = fractionalBinomialMassConstant theta *
          (H + 1 : ℝ) ^ (theta / 2) := by
      unfold fractionalBinomialMassConstant
      dsimp [scale]
      ring

end

end FixedTotal

end CollatzEndpointTransport
