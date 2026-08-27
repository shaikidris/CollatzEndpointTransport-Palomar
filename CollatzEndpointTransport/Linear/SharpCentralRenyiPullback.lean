/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/
import CollatzEndpointTransport.Linear.CentralRenyiPullback
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Sharp central Renyi pullback

This module retains the real exponent `1 + theta` in the central endpoint
moment and in the resulting inverse-density prefactor.
-/

namespace CollatzEndpointTransport

namespace FixedTotal

open Nat Finset
open scoped Real

noncomputable section

set_option maxHeartbeats 20000 in
/-- Weighted convexity for a finite sum, with unused weight placed at zero. -/
theorem sum_rpow_one_add_le_weighted
    {ι : Type*} (U : Finset ι) (a w : ι → ℝ)
    {theta : ℝ} (htheta : 0 < theta)
    (ha : ∀ i ∈ U, 0 ≤ a i)
    (hw : ∀ i ∈ U, 0 < w i)
    (hwsum : ∑ i ∈ U, w i ≤ 1) :
    (∑ i ∈ U, a i) ^ (1 + theta) ≤
      ∑ i ∈ U, (w i) ^ (-theta) * (a i) ^ (1 + theta) := by
  let v : ℝ := 1 - ∑ i ∈ U, w i
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hsum : v + ∑ i ∈ U, w i = 1 := by dsimp [v]; ring
  have hconv := convexOn_rpow (by linarith : 1 ≤ 1 + theta)
  have hj := hconv.map_add_sum_le
    (t := U) (w := w) (p := fun i => a i / w i)
    (v := v) (q := (0 : ℝ))
    (fun i hi => (hw i hi).le) hsum
    (fun i hi => Set.mem_Ici.mpr (div_nonneg (ha i hi) (hw i hi).le))
    hv (Set.mem_Ici.mpr le_rfl)
  have hleft :
      v • (0 : ℝ) + ∑ i ∈ U, w i • (a i / w i) =
        ∑ i ∈ U, a i := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    apply Finset.sum_congr rfl
    intro i hi
    exact mul_div_cancel₀ (a i) (hw i hi).ne'
  have hright :
      v • ((0 : ℝ) ^ (1 + theta)) +
          ∑ i ∈ U, w i • ((a i / w i) ^ (1 + theta)) =
        ∑ i ∈ U, (w i) ^ (-theta) * (a i) ^ (1 + theta) := by
    have hexp : 1 + theta ≠ 0 := by linarith
    simp only [Real.zero_rpow hexp, smul_eq_mul, mul_zero, zero_add]
    apply Finset.sum_congr rfl
    intro i hi
    have hwi := hw i hi
    by_cases hai : a i = 0
    · simp [hai, hexp]
    · have haiPos : 0 < a i := lt_of_le_of_ne (ha i hi) (Ne.symm hai)
      rw [Real.div_rpow haiPos.le hwi.le]
      rw [Real.rpow_add hwi, Real.rpow_one]
      rw [Real.rpow_neg hwi.le]
      simp only [div_eq_mul_inv, mul_inv_rev]
      change
        w i * (a i ^ (1 + theta) * ((w i ^ theta)⁻¹ * (w i)⁻¹)) =
          (w i ^ theta)⁻¹ * a i ^ (1 + theta)
      calc
        w i * (a i ^ (1 + theta) * ((w i ^ theta)⁻¹ * (w i)⁻¹)) =
            (w i * (w i)⁻¹) *
              ((w i ^ theta)⁻¹ * a i ^ (1 + theta)) := by ring
        _ = (w i ^ theta)⁻¹ * a i ^ (1 + theta) := by
          rw [mul_inv_cancel₀ hwi.ne', one_mul]
  rw [hleft] at hj
  rw [hright] at hj
  exact hj

/-- The fixed-total central moment with its exact source-weight factor
`p^(1-theta)` retained. -/
theorem fixedSourceWeight_mul_fixedRenyiMoment_le_sharp
    {N s : ℕ} {theta eta : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (hN : 1 < N) (hs1 : 1 < s) (hsN : s < N)
    (hcen : InCentralRenyiWindow N s eta)
    (hsizePi :
      2 * eta ≤ centralRenyiGap theta eta * ((N : ℝ) - 1))
    (hsizeDrift :
      (1 / 2 : ℝ) ≤
        (Real.log 2 / Real.log 3 - (1 / 2 + eta)) * N) :
    fixedSourceWeight N s * fixedRenyiMoment N s theta ≤
      centralMomentConstant theta eta * (N + 1) *
        (fixedSourceWeight N s) ^ (1 - theta) := by
  have hcard : 0 < (fixedSet N s).card := by
    rw [card_fixedSet N s (by omega) (by omega)]
    exact Nat.choose_pos (by omega)
  have hmoment := fixedRenyiMoment_central_uniform_le
    htheta0 htheta1 heta0 heta1 hN hs1 hsN hcen hsizePi hsizeDrift
  have hscale := source_weight_scale_eq hcard htheta1
  have hden : 0 < 1 -
      centralRenyiRatio theta (centralRenyiPiStar theta eta) := by
    linarith [centralRenyiRatio_piStar_lt_one
      htheta0 htheta1 heta0 heta1]
  let A := (3 : ℝ) ^ (-theta) /
    (1 - centralRenyiRatio theta (centralRenyiPiStar theta eta))
  have hA0 : 0 ≤ A := by
    dsimp [A]
    positivity
  have hbracket :
      (N : ℝ) * A + 2 ≤ (N + 1 : ℝ) * (A + 2) := by
    have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  have hp0 : 0 ≤ fixedSourceWeight N s :=
    fixedSourceWeight_nonneg N s
  have hbracket0 : 0 ≤ (N : ℝ) * A + 2 := by positivity
  calc
    fixedSourceWeight N s * fixedRenyiMoment N s theta ≤
        fixedSourceWeight N s *
          (4 * ((((2 : ℝ) ^ N) ^ theta) /
              (((fixedSet N s).card : ℝ) ^ theta)) *
            ((N : ℝ) * A + 2)) := by
      apply mul_le_mul_of_nonneg_left _ hp0
      exact hmoment.trans_eq (by
        dsimp [A]
        ring)
    _ = 4 *
          (fixedSourceWeight N s *
            ((((2 : ℝ) ^ N) ^ theta) /
              (((fixedSet N s).card : ℝ) ^ theta)) *
            ((N : ℝ) * A + 2)) := by ring
    _ ≤ 4 *
          ((fixedSourceWeight N s) ^ (1 - theta) *
            ((N + 1 : ℝ) * (A + 2))) := by
      rw [hscale]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hbracket
          (Real.rpow_nonneg hp0 _)) (by norm_num)
    _ = centralMomentConstant theta eta * (N + 1) *
          (fixedSourceWeight N s) ^ (1 - theta) := by
      unfold centralMomentConstant
      dsimp [A]
      ring

set_option maxHeartbeats 20000 in
/-- Concavity of `x^(1-theta)` in the form used to aggregate fixed-total
source weights. -/
theorem sum_rpow_one_sub_le_card_rpow
    {iota : Type*} (U : Finset iota) (p : iota → ℝ)
    {theta : ℝ} (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hp : ∀ i ∈ U, 0 ≤ p i)
    (hpsum : ∑ i ∈ U, p i ≤ 1) :
    ∑ i ∈ U, (p i) ^ (1 - theta) ≤
      (U.card : ℝ) ^ theta := by
  by_cases hU : U = ∅
  · simp [hU, Real.zero_rpow htheta0.ne']
  have hcardNat : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU)
  have hcard : 0 < (U.card : ℝ) := Nat.cast_pos.mpr hcardNat
  let w : iota → ℝ := fun _ => (U.card : ℝ)⁻¹
  let q : iota → ℝ := fun i => (U.card : ℝ) * p i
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
      (∑ i ∈ U, w i • q i) ^ (1 - theta) ≤ 1 := by
    have hsumq : ∑ i ∈ U, w i • q i = ∑ i ∈ U, p i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [smul_eq_mul]
      dsimp [w, q]
      field_simp [hcard.ne']
    rw [hsumq]
    exact Real.rpow_le_one
      (Finset.sum_nonneg fun i hi => hp i hi)
      hpsum (by linarith)
  rw [hleft] at hj
  have hscaled :
      (U.card : ℝ) ^ (-theta) *
          ∑ i ∈ U, (p i) ^ (1 - theta) ≤ 1 :=
    hj.trans hright
  have hpowPos : 0 < (U.card : ℝ) ^ (-theta) :=
    Real.rpow_pos_of_pos hcard _
  have hdiv :
      ∑ i ∈ U, (p i) ^ (1 - theta) ≤
        1 / (U.card : ℝ) ^ (-theta) :=
    (le_div_iff₀ hpowPos).2 (by simpa [mul_comm] using hscaled)
  rw [one_div, ← Real.rpow_neg hcard.le] at hdiv
  simpa using hdiv

/-- The central fixed-total source weights have total mass at most one. -/
theorem sum_fixedSourceWeight_centralLengthSet_le_one
    {N : ℕ} (hN : 0 < N) (eta : ℝ) :
    ∑ s ∈ centralLengthSet N eta, fixedSourceWeight N s ≤ 1 := by
  classical
  have hsub : centralLengthSet N eta ⊆ Finset.Icc 1 N := by
    intro s hs
    exact (Finset.mem_filter.mp hs).1
  have hcardsNat :
      ∑ s ∈ centralLengthSet N eta, (fixedSet N s).card ≤
        ∑ s ∈ Finset.Icc 1 N, (fixedSet N s).card := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun s _ _ => Nat.zero_le (fixedSet N s).card)
  have hpartition :
      ∑ s ∈ Finset.Icc 1 N, (fixedSet N s).card =
        Fintype.card (Composition N) := by
    simpa using sum_fixedSet N hN (fun _ => 1)
  have hcards :
      (∑ s ∈ centralLengthSet N eta, ((fixedSet N s).card : ℝ)) ≤
        (2 : ℝ) ^ N := by
    have hle :
        ∑ s ∈ centralLengthSet N eta, (fixedSet N s).card ≤
          2 ^ N := by
      calc
        ∑ s ∈ centralLengthSet N eta, (fixedSet N s).card ≤
            ∑ s ∈ Finset.Icc 1 N, (fixedSet N s).card := hcardsNat
        _ = Fintype.card (Composition N) := hpartition
        _ = 2 ^ (N - 1) := composition_card N
        _ ≤ 2 ^ N := pow_le_pow_right' (by norm_num : (1 : ℕ) ≤ 2)
          (Nat.sub_le N 1)
    exact_mod_cast hle
  unfold fixedSourceWeight
  rw [← Finset.sum_div]
  exact (div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)).2 hcards

/-- Sharp aggregate of the central fixed-total moments.  This is the
`(N+1)^(1+theta)` estimate retained in the paper. -/
theorem central_fixed_total_aggregate_le_sharp
    {N : ℕ} {theta eta : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (hN : 3 < N)
    (hsizePi :
      2 * eta ≤ centralRenyiGap theta eta * ((N : ℝ) - 1))
    (hsizeDrift :
      (1 / 2 : ℝ) ≤
        (Real.log 2 / Real.log 3 - (1 / 2 + eta)) * N)
    (hinterior :
      ∀ s ∈ centralLengthSet N eta, 1 < s ∧ s < N) :
    (∑ s ∈ centralLengthSet N eta,
        fixedSourceWeight N s * fixedRenyiMoment N s theta) ≤
      centralMomentConstant theta eta * (N + 1 : ℝ) ^ (1 + theta) := by
  classical
  let U := centralLengthSet N eta
  let K := centralMomentConstant theta eta
  have hK0 : 0 ≤ K := by
    dsimp [K]
    exact (centralMomentConstant_pos
      htheta0 htheta1 heta0 heta1).le
  have hlevel : ∀ s ∈ U,
      fixedSourceWeight N s * fixedRenyiMoment N s theta ≤
        K * (N + 1 : ℝ) *
          (fixedSourceWeight N s) ^ (1 - theta) := by
    intro s hs
    have hsData := hinterior s hs
    have hsMem :
        s ∈ Finset.Icc 1 N ∧ InCentralRenyiWindow N s eta := by
      simpa [U, centralLengthSet] using hs
    exact fixedSourceWeight_mul_fixedRenyiMoment_le_sharp
      htheta0 htheta1 heta0 heta1 (by omega)
      hsData.1 hsData.2 hsMem.2 hsizePi hsizeDrift
  have hpowers :
      ∑ s ∈ U, (fixedSourceWeight N s) ^ (1 - theta) ≤
        (U.card : ℝ) ^ theta := by
    exact sum_rpow_one_sub_le_card_rpow U
      (fun s => fixedSourceWeight N s)
      htheta0 htheta1
      (fun s hs => fixedSourceWeight_nonneg N s)
      (by simpa [U] using
        sum_fixedSourceWeight_centralLengthSet_le_one (by omega : 0 < N) eta)
  have hcard : (U.card : ℝ) ≤ (N + 1 : ℝ) := by
    have hsub : U ⊆ Finset.range (N + 1) := by
      intro s hs
      have hsIcc : s ∈ Finset.Icc 1 N := by
        exact (Finset.mem_filter.mp hs).1
      exact Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hsIcc).2)
    have hc := Finset.card_le_card hsub
    simpa using (show (U.card : ℝ) ≤ ((Finset.range (N + 1)).card : ℝ) by
      exact_mod_cast hc)
  have hcardPow : (U.card : ℝ) ^ theta ≤ (N + 1 : ℝ) ^ theta :=
    Real.rpow_le_rpow (by positivity) hcard htheta0.le
  calc
    (∑ s ∈ centralLengthSet N eta,
        fixedSourceWeight N s * fixedRenyiMoment N s theta) ≤
        ∑ s ∈ U,
          K * (N + 1 : ℝ) *
            (fixedSourceWeight N s) ^ (1 - theta) := by
      simpa [U] using Finset.sum_le_sum hlevel
    _ = K * (N + 1 : ℝ) *
          ∑ s ∈ U, (fixedSourceWeight N s) ^ (1 - theta) := by
      rw [Finset.mul_sum]
    _ ≤ K * (N + 1 : ℝ) * (U.card : ℝ) ^ theta := by
      exact mul_le_mul_of_nonneg_left hpowers
        (mul_nonneg hK0 (by positivity))
    _ ≤ K * (N + 1 : ℝ) * (N + 1 : ℝ) ^ theta := by
      exact mul_le_mul_of_nonneg_left hcardPow
        (mul_nonneg hK0 (by positivity))
    _ = centralMomentConstant theta eta *
          (N + 1 : ℝ) ^ (1 + theta) := by
      dsimp [K]
      rw [Real.rpow_add (by positivity : (0 : ℝ) < N + 1)]
      rw [Real.rpow_one]
      ring

/-- Indices whose component source set is nonempty. -/
def activeMixtureIndices
    {iota : Type*} {alpha : iota → Type*}
    (U : Finset iota) (W : ∀ i, Finset (alpha i)) : Finset iota := by
  classical
  exact U.filter fun i => (W i).Nonempty

theorem activeMixtureIndices_subset
    {iota : Type*} {alpha : iota → Type*}
    (U : Finset iota) (W : ∀ i, Finset (alpha i)) :
    activeMixtureIndices U W ⊆ U := by
  intro i hi
  exact (Finset.mem_filter.mp hi).1

/-- Weighted mixture inequality using exact component cardinalities.  Empty
components are removed before Jensen's inequality is applied. -/
theorem mixedFiberRenyi_le_weighted_by_card
    {iota : Type*} {alpha : iota → Type*} {beta : Type*}
    [∀ i, DecidableEq (alpha i)] [DecidableEq beta]
    (U : Finset iota) (W : ∀ i, Finset (alpha i))
    (f : ∀ i, alpha i → beta)
    {B theta : ℝ} (hB : 0 < B) (htheta : 0 < theta)
    (hcards : ∑ i ∈ U, ((W i).card : ℝ) ≤ B) :
    (∑ b ∈ mixedTargetSet U W f,
        (mixedFiberCard U W f b : ℝ) ^ (1 + theta)) ≤
      ∑ i ∈ activeMixtureIndices U W,
        (((W i).card : ℝ) / B) ^ (-theta) *
          ∑ x ∈ W i,
            ((mapFiberCardAt (W i) (f i) x : ℕ) : ℝ) ^ theta := by
  classical
  let V := activeMixtureIndices U W
  have hVU : V ⊆ U := activeMixtureIndices_subset U W
  have hweights :
      ∑ i ∈ V, ((W i).card : ℝ) / B ≤ 1 := by
    have hsub :
        ∑ i ∈ V, ((W i).card : ℝ) ≤
          ∑ i ∈ U, ((W i).card : ℝ) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hVU
        (fun i _ _ => Nat.cast_nonneg (W i).card)
    have hVB : ∑ i ∈ V, ((W i).card : ℝ) ≤ B := hsub.trans hcards
    rw [← Finset.sum_div]
    exact (div_le_one hB).2 hVB
  have hfiber (b : beta) :
      mixedFiberCard U W f b =
        ∑ i ∈ V, (mapFiber (W i) (f i) b).card := by
    unfold mixedFiberCard
    symm
    apply Finset.sum_subset hVU
    intro i hiU hiV
    have hnot : ¬ (W i).Nonempty := by
      intro hne
      exact hiV (Finset.mem_filter.mpr ⟨hiU, hne⟩)
    have hempty : W i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
    simp [mapFiber, hempty]
  calc
    (∑ b ∈ mixedTargetSet U W f,
        (mixedFiberCard U W f b : ℝ) ^ (1 + theta)) ≤
      ∑ b ∈ mixedTargetSet U W f,
        ∑ i ∈ V,
          (((W i).card : ℝ) / B) ^ (-theta) *
            ((mapFiber (W i) (f i) b).card : ℝ) ^ (1 + theta) := by
      apply Finset.sum_le_sum
      intro b hb
      rw [hfiber b, Nat.cast_sum]
      exact sum_rpow_one_add_le_weighted V
        (fun i => ((mapFiber (W i) (f i) b).card : ℝ))
        (fun i => ((W i).card : ℝ) / B)
        htheta
        (fun i hi => Nat.cast_nonneg _)
        (fun i hi => by
          have hne : (W i).Nonempty := (Finset.mem_filter.mp hi).2
          exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hne)) hB)
        hweights
    _ = ∑ i ∈ V,
        (((W i).card : ℝ) / B) ^ (-theta) *
          ∑ x ∈ W i,
            ((mapFiberCardAt (W i) (f i) x : ℕ) : ℝ) ^ theta := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.mul_sum]
      congr 1
      exact local_target_renyi_sum_eq_source_sum U W f (hVU hi) htheta

theorem centralLevelCohortSet_subset_levelCohortSet
    {M s : ℕ} {theta eta : ℝ} (u : Fin M) :
    centralLevelCohortSet M s theta eta u ⊆ levelCohortSet M s u := by
  by_cases hadm : CentralRenyiAdmissible (M - (u : ℕ)) s theta eta
  · rw [centralLevelCohortSet_eq_fixed u hadm]
    exact fun c hc => hc
  · rw [centralLevelCohortSet_eq_empty u hadm]
    exact Finset.empty_subset _

theorem sum_centralLevelCohortSet_card_le
    {M s : ℕ} {theta eta : ℝ} (hs : 0 < s) :
    ∑ u : Fin M, ((centralLevelCohortSet M s theta eta u).card : ℝ) ≤
      ((sourceOddLevel M s).card : ℝ) := by
  have hsumNat :
      ∑ u : Fin M, (centralLevelCohortSet M s theta eta u).card ≤
        ∑ u : Fin M, (levelCohortSet M s u).card := by
    apply Finset.sum_le_sum
    intro u hu
    exact Finset.card_le_card
      (centralLevelCohortSet_subset_levelCohortSet u)
  have hsumReal :
      ∑ u : Fin M, ((centralLevelCohortSet M s theta eta u).card : ℝ) ≤
        (levelSourceCard M s : ℝ) := by
    exact_mod_cast hsumNat
  simpa [levelSourceCard_eq_card_sourceOddLevel hs] using hsumReal

/-- Cancellation of the exact cohort weight against the complete-level
normalization. -/
theorem central_active_cohort_scaled_eq
    {M s : ℕ} {theta eta : ℝ} (u : Fin M)
    (hadm : CentralRenyiAdmissible (M - (u : ℕ)) s theta eta) :
    ((((3 : ℝ) ^ (s + 1)) ^ theta /
        (((sourceOddLevel M s).card : ℝ) ^ theta)) *
      (((centralLevelCohortSet M s theta eta u).card : ℝ) /
          ((sourceOddLevel M s).card : ℝ)) ^ (-theta) *
      (∑ c ∈ centralLevelCohortSet M s theta eta u,
        ((mapFiberCardAt
          (centralLevelCohortSet M s theta eta u)
          (cohortEndpoint u) c : ℕ) : ℝ) ^ theta)) =
      (3 : ℝ) ^ theta *
        (((fixedSet (M - (u : ℕ)) s).card : ℝ) *
          fixedRenyiMoment (M - (u : ℕ)) s theta) := by
  rw [centralLevelCohortSet_eq_fixed u hadm]
  let N := M - (u : ℕ)
  let L : ℝ := (fixedSet N s).card
  let B : ℝ := (sourceOddLevel M s).card
  have hs : 0 < s := Nat.zero_lt_one.trans hadm.2.1
  have hN : 0 < N := by
    dsimp [N]
    exact Nat.zero_lt_one.trans hadm.1
  have hL : 0 < L := by
    dsimp [L]
    rw [card_fixedSet N s hN hs]
    exact_mod_cast Nat.choose_pos
      (Nat.sub_le_sub_right (Nat.le_of_lt hadm.2.2.1) 1)
  have hB : 0 < B := by
    dsimp [B]
    rw [card_sourceOddLevel]
    have hsM : s ≤ M :=
      (Nat.le_of_lt hadm.2.2.1).trans (Nat.sub_le M (u : ℕ))
    exact_mod_cast Nat.choose_pos hsM
  have hbridge := cohortRenyiSourceMoment_eq_fixed M u s theta
  have hlocal :
      (((3 : ℝ) ^ s) ^ theta) *
          (∑ c ∈ fixedSet N s,
            ((mapFiberCardAt (fixedSet N s) (cohortEndpoint u) c : ℕ) : ℝ) ^ theta) =
        fixedRenyiNumerator N s theta := by
    simpa [cohortRenyiSourceMoment, N] using hbridge
  have hmoment :
      L * fixedRenyiMoment N s theta =
        fixedRenyiNumerator N s theta / L ^ theta := by
    unfold fixedRenyiMoment
    rw [Real.rpow_add hL, Real.rpow_one]
    field_simp [hL.ne', (Real.rpow_pos_of_pos hL _).ne']
  have halgebra :
      ((((3 : ℝ) ^ (s + 1)) ^ theta / B ^ theta) *
          ((L / B) ^ (-theta) *
            (∑ c ∈ fixedSet N s,
              ((mapFiberCardAt (fixedSet N s) (cohortEndpoint u) c : ℕ) : ℝ) ^ theta))) =
        (3 : ℝ) ^ theta *
          ((((3 : ℝ) ^ s) ^ theta *
            (∑ c ∈ fixedSet N s,
              ((mapFiberCardAt (fixedSet N s) (cohortEndpoint u) c : ℕ) : ℝ) ^ theta)) /
            L ^ theta) := by
    rw [pow_succ,
      Real.mul_rpow (by positivity : (0 : ℝ) ≤ 3 ^ s) (by norm_num)]
    rw [Real.div_rpow hL.le hB.le]
    rw [Real.rpow_neg hL.le, Real.rpow_neg hB.le]
    have hBp : 0 < B ^ theta := Real.rpow_pos_of_pos hB _
    have hLp : 0 < L ^ theta := Real.rpow_pos_of_pos hL _
    field_simp [hBp.ne', hLp.ne']
  dsimp [L, B, N] at halgebra hlocal hmoment ⊢
  rw [mul_assoc, halgebra, hlocal, ← hmoment]

/-- Exact-cardinality weighted mixture at one odd-count level. -/
theorem centralLevelRenyiInformation_le_sharp
    {M s : ℕ} {theta eta : ℝ}
    (htheta : 0 < theta) (hsM : s ≤ M) :
    centralLevelRenyiInformation M s theta eta ≤
      (3 : ℝ) ^ theta *
        ∑ u ∈ activeMixtureIndices (Finset.univ : Finset (Fin M))
            (centralLevelCohortSet M s theta eta),
          ((fixedSet (M - (u : ℕ)) s).card : ℝ) *
            fixedRenyiMoment (M - (u : ℕ)) s theta := by
  classical
  by_cases hs0 : s = 0
  · subst s
    have hempty : ∀ u : Fin M,
        centralLevelCohortSet M 0 theta eta u = ∅ := by
      intro u
      apply centralLevelCohortSet_eq_empty
      intro hadm
      exact (Nat.not_lt_zero 1) hadm.2.1
    have htarget : centralLevelEndpointSet M 0 theta eta = ∅ := by
      unfold centralLevelEndpointSet mixedTargetSet
      ext y
      constructor
      · intro hy
        rw [Finset.mem_biUnion] at hy
        rcases hy with ⟨u, hu, hy⟩
        rw [hempty u] at hy
        simp at hy
      · intro hy
        simp at hy
    have hactive :
        activeMixtureIndices (Finset.univ : Finset (Fin M))
          (centralLevelCohortSet M 0 theta eta) = ∅ := by
      ext u
      simp [activeMixtureIndices, hempty]
    simp [centralLevelRenyiInformation, htarget, hactive]
  have hs : 0 < s := Nat.pos_of_ne_zero hs0
  let U := (Finset.univ : Finset (Fin M))
  let W := centralLevelCohortSet M s theta eta
  let f := fun u : Fin M => cohortEndpoint u
  let B : ℝ := (sourceOddLevel M s).card
  have hB : 0 < B := by
    dsimp [B]
    rw [card_sourceOddLevel]
    exact_mod_cast Nat.choose_pos hsM
  have hcards : ∑ u ∈ U, ((W u).card : ℝ) ≤ B := by
    simpa [U, W, B] using
      (sum_centralLevelCohortSet_card_le
        (M := M) (theta := theta) (eta := eta) hs)
  have hmix := mixedFiberRenyi_le_weighted_by_card U W f hB htheta hcards
  let scale := (((3 : ℝ) ^ (s + 1)) ^ theta / B ^ theta)
  have hscale0 : 0 ≤ scale := by dsimp [scale]; positivity
  unfold centralLevelRenyiInformation
  change scale *
      (∑ y ∈ mixedTargetSet U W f,
        (mixedFiberCard U W f y : ℝ) ^ (1 + theta)) ≤ _
  calc
    scale *
        (∑ y ∈ mixedTargetSet U W f,
          (mixedFiberCard U W f y : ℝ) ^ (1 + theta)) ≤
      scale *
        (∑ u ∈ activeMixtureIndices U W,
          (((W u).card : ℝ) / B) ^ (-theta) *
            ∑ c ∈ W u,
              ((mapFiberCardAt (W u) (f u) c : ℕ) : ℝ) ^ theta) :=
      mul_le_mul_of_nonneg_left hmix hscale0
    _ = ∑ u ∈ activeMixtureIndices U W,
        (3 : ℝ) ^ theta *
          (((fixedSet (M - (u : ℕ)) s).card : ℝ) *
            fixedRenyiMoment (M - (u : ℕ)) s theta) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      have hadm : CentralRenyiAdmissible (M - (u : ℕ)) s theta eta := by
        have hne : (W u).Nonempty := (Finset.mem_filter.mp hu).2
        by_contra hnot
        have he := centralLevelCohortSet_eq_empty u hnot
        simp only [W, he, Finset.not_nonempty_empty] at hne
      simpa [scale, U, W, f, B, mul_assoc] using
        central_active_cohort_scaled_eq (theta := theta) (eta := eta) u hadm
    _ = (3 : ℝ) ^ theta *
        ∑ u ∈ activeMixtureIndices U W,
          ((fixedSet (M - (u : ℕ)) s).card : ℝ) *
            fixedRenyiMoment (M - (u : ℕ)) s theta := by
      rw [Finset.mul_sum]

/-- Admissible fixed-total lengths for one cohort inside an ambient shell. -/
def shellAdmissibleLengthSet
    (M N : ℕ) (theta eta : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (M + 1)).filter fun s =>
    CentralRenyiAdmissible N s theta eta

theorem sum_fixedSourceWeight_shellAdmissible_le_one
    {M N : ℕ} (hN : 0 < N) (theta eta : ℝ) :
    ∑ s ∈ shellAdmissibleLengthSet M N theta eta,
        fixedSourceWeight N s ≤ 1 := by
  classical
  let U := shellAdmissibleLengthSet M N theta eta
  have hsub : U ⊆ Finset.Icc 1 N := by
    intro s hs
    have hadm : CentralRenyiAdmissible N s theta eta :=
      (Finset.mem_filter.mp hs).2
    exact Finset.mem_Icc.mpr
      ⟨Nat.le_of_lt hadm.2.1, Nat.le_of_lt hadm.2.2.1⟩
  have hcardsNat :
      ∑ s ∈ U, (fixedSet N s).card ≤
        ∑ s ∈ Finset.Icc 1 N, (fixedSet N s).card :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun s _ _ => Nat.zero_le (fixedSet N s).card)
  have hpartition :
      ∑ s ∈ Finset.Icc 1 N, (fixedSet N s).card =
        Fintype.card (Composition N) := by
    simpa using sum_fixedSet N hN (fun _ => 1)
  have hcards :
      (∑ s ∈ U, ((fixedSet N s).card : ℝ)) ≤ (2 : ℝ) ^ N := by
    have hle : ∑ s ∈ U, (fixedSet N s).card ≤ 2 ^ N := by
      calc
        ∑ s ∈ U, (fixedSet N s).card ≤
            ∑ s ∈ Finset.Icc 1 N, (fixedSet N s).card := hcardsNat
        _ = Fintype.card (Composition N) := hpartition
        _ = 2 ^ (N - 1) := composition_card N
        _ ≤ 2 ^ N := pow_le_pow_right' (by norm_num : (1 : ℕ) ≤ 2)
          (Nat.sub_le N 1)
    exact_mod_cast hle
  unfold fixedSourceWeight
  rw [← Finset.sum_div]
  exact (div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)).2 hcards

/-- Sharp aggregate for the lengths that are actually admissible in one
first-odd cohort. -/
theorem shell_admissible_fixed_total_aggregate_le_sharp
    {M N : ℕ} {theta eta : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (hN : 0 < N) :
    (∑ s ∈ shellAdmissibleLengthSet M N theta eta,
        fixedSourceWeight N s * fixedRenyiMoment N s theta) ≤
      centralMomentConstant theta eta * (N + 1 : ℝ) *
        (M + 1 : ℝ) ^ theta := by
  classical
  let U := shellAdmissibleLengthSet M N theta eta
  let K := centralMomentConstant theta eta
  have hK0 : 0 ≤ K :=
    (centralMomentConstant_pos htheta0 htheta1 heta0 heta1).le
  have hlevel : ∀ s ∈ U,
      fixedSourceWeight N s * fixedRenyiMoment N s theta ≤
        K * (N + 1 : ℝ) *
          (fixedSourceWeight N s) ^ (1 - theta) := by
    intro s hs
    have hadm : CentralRenyiAdmissible N s theta eta :=
      (Finset.mem_filter.mp hs).2
    exact fixedSourceWeight_mul_fixedRenyiMoment_le_sharp
      htheta0 htheta1 heta0 heta1
      hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
      hadm.2.2.2.2.1 hadm.2.2.2.2.2
  have hpowers :
      ∑ s ∈ U, (fixedSourceWeight N s) ^ (1 - theta) ≤
        (U.card : ℝ) ^ theta :=
    sum_rpow_one_sub_le_card_rpow U
      (fun s => fixedSourceWeight N s) htheta0 htheta1
      (fun s hs => fixedSourceWeight_nonneg N s)
      (by simpa [U] using
        sum_fixedSourceWeight_shellAdmissible_le_one hN theta eta)
  have hsub : U ⊆ Finset.range (M + 1) := by
    intro s hs
    exact (Finset.mem_filter.mp hs).1
  have hcard : (U.card : ℝ) ≤ (M + 1 : ℝ) := by
    have hc := Finset.card_le_card hsub
    simpa using (show (U.card : ℝ) ≤ ((Finset.range (M + 1)).card : ℝ) by
      exact_mod_cast hc)
  have hcardPow : (U.card : ℝ) ^ theta ≤ (M + 1 : ℝ) ^ theta :=
    Real.rpow_le_rpow (by positivity) hcard htheta0.le
  calc
    (∑ s ∈ shellAdmissibleLengthSet M N theta eta,
        fixedSourceWeight N s * fixedRenyiMoment N s theta) ≤
      ∑ s ∈ U, K * (N + 1 : ℝ) *
        (fixedSourceWeight N s) ^ (1 - theta) := by
      simpa [U] using Finset.sum_le_sum hlevel
    _ = K * (N + 1 : ℝ) *
        ∑ s ∈ U, (fixedSourceWeight N s) ^ (1 - theta) := by
      rw [Finset.mul_sum]
    _ ≤ K * (N + 1 : ℝ) * (U.card : ℝ) ^ theta :=
      mul_le_mul_of_nonneg_left hpowers
        (mul_nonneg hK0 (by positivity))
    _ ≤ K * (N + 1 : ℝ) * (M + 1 : ℝ) ^ theta :=
      mul_le_mul_of_nonneg_left hcardPow
        (mul_nonneg hK0 (by positivity))

def admissibleCohortIndices
    (M s : ℕ) (theta eta : ℝ) : Finset (Fin M) := by
  classical
  exact (Finset.univ : Finset (Fin M)).filter (fun u : Fin M =>
    CentralRenyiAdmissible (M - (u : ℕ)) s theta eta)

theorem active_central_cohorts_eq_admissible_filter
    (M s : ℕ) (theta eta : ℝ) :
    activeMixtureIndices (Finset.univ : Finset (Fin M))
        (centralLevelCohortSet M s theta eta) =
      admissibleCohortIndices M s theta eta := by
  classical
  unfold admissibleCohortIndices
  ext u
  simp only [activeMixtureIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hne
    by_contra hnot
    rw [centralLevelCohortSet_eq_empty u hnot] at hne
    exact Finset.not_nonempty_empty hne
  · intro hadm
    rw [centralLevelCohortSet_eq_fixed u hadm]
    apply Finset.card_pos.mp
    have hN : 0 < M - (u : ℕ) := Nat.zero_lt_one.trans hadm.1
    have hs : 0 < s := Nat.zero_lt_one.trans hadm.2.1
    rw [card_fixedSet _ _ hN hs]
    exact Nat.choose_pos
      (Nat.sub_le_sub_right (Nat.le_of_lt hadm.2.2.1) 1)

theorem sum_active_central_cohorts_eq_admissible_lengths
    (M : ℕ) (theta eta : ℝ)
    (F : Fin M → ℕ → ℝ) :
    (∑ s ∈ Finset.range (M + 1),
        ∑ u ∈ activeMixtureIndices (Finset.univ : Finset (Fin M))
            (centralLevelCohortSet M s theta eta), F u s) =
      ∑ u : Fin M,
        ∑ s ∈ shellAdmissibleLengthSet M (M - (u : ℕ)) theta eta,
          F u s := by
  classical
  simp_rw [active_central_cohorts_eq_admissible_filter,
    admissibleCohortIndices, shellAdmissibleLengthSet, Finset.sum_filter]
  rw [Finset.sum_comm]

/-- The geometric first-odd-position weights have total mass below two. -/
theorem sum_fin_two_pow_inv_le_two (M : ℕ) :
    (∑ u : Fin M, ((2 : ℝ) ^ (u : ℕ))⁻¹) ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range
    (fun u : ℕ => ((2 : ℝ) ^ u)⁻¹) M]
  have hinv (u : ℕ) : ((2 : ℝ) ^ u)⁻¹ = (1 / 2 : ℝ) ^ u := by
    rw [← inv_pow]
    norm_num
  simp_rw [hinv]
  have hgeom := geom_sum_mul_neg (1 / 2 : ℝ) M
  have hpow0 : 0 ≤ (1 / 2 : ℝ) ^ M := pow_nonneg (by norm_num) _
  nlinarith

/-- One first-odd cohort after exact dyadic normalization. -/
theorem admissible_cohort_sum_div_pow_le_sharp
    {M : ℕ} (u : Fin M) {theta eta : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2) :
    (∑ s ∈ shellAdmissibleLengthSet M (M - (u : ℕ)) theta eta,
        ((fixedSet (M - (u : ℕ)) s).card : ℝ) *
          fixedRenyiMoment (M - (u : ℕ)) s theta) /
        (2 : ℝ) ^ M ≤
      (((2 : ℝ) ^ (u : ℕ))⁻¹ *
        (centralMomentConstant theta eta *
          (M + 1 : ℝ) ^ (1 + theta))) := by
  let N := M - (u : ℕ)
  let U := shellAdmissibleLengthSet M N theta eta
  let K := centralMomentConstant theta eta
  have huM : (u : ℕ) ≤ M := Nat.le_of_lt u.isLt
  have hNM : N + (u : ℕ) = M := Nat.sub_add_cancel huM
  have hN : 0 < N := by dsimp [N]; omega
  have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ (u : ℕ) * (2 : ℝ) ^ N := by
    rw [← pow_add, add_comm, hNM]
  have hnormalize :
      (∑ s ∈ U,
          ((fixedSet N s).card : ℝ) * fixedRenyiMoment N s theta) /
          (2 : ℝ) ^ M =
        (((2 : ℝ) ^ (u : ℕ))⁻¹ *
          (∑ s ∈ U,
            fixedSourceWeight N s * fixedRenyiMoment N s theta)) := by
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    unfold fixedSourceWeight
    rw [hpow]
    field_simp [show (2 : ℝ) ^ (u : ℕ) ≠ 0 by positivity,
      show (2 : ℝ) ^ N ≠ 0 by positivity]
  have hagg := shell_admissible_fixed_total_aggregate_le_sharp
    (M := M) (N := N) htheta0 htheta1 heta0 heta1 hN
  have hNle : (N + 1 : ℝ) ≤ (M + 1 : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.sub_le M (u : ℕ)) 1
  have hK0 : 0 ≤ K := by
    dsimp [K]
    exact (centralMomentConstant_pos htheta0 htheta1 heta0 heta1).le
  have hagg' :
      ∑ s ∈ U, fixedSourceWeight N s * fixedRenyiMoment N s theta ≤
        K * (M + 1 : ℝ) ^ (1 + theta) := by
    calc
      ∑ s ∈ U, fixedSourceWeight N s * fixedRenyiMoment N s theta ≤
          K * (N + 1 : ℝ) * (M + 1 : ℝ) ^ theta := by
        simpa [U, K] using hagg
      _ ≤ K * (M + 1 : ℝ) * (M + 1 : ℝ) ^ theta := by
        gcongr
      _ = K * (M + 1 : ℝ) ^ (1 + theta) := by
        rw [Real.rpow_add (by positivity : (0 : ℝ) < M + 1), Real.rpow_one]
        ring
  rw [hnormalize]
  exact mul_le_mul_of_nonneg_left hagg' (inv_nonneg.mpr (by positivity))

/-- Sharp central endpoint information in literal shell coordinates. -/
theorem centralEndpointInformation_le_sharp
    {M : ℕ} {theta eta : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2) :
    centralEndpointInformation M theta eta ≤
      2 * (3 : ℝ) ^ theta * centralMomentConstant theta eta *
        (M + 1 : ℝ) ^ (1 + theta) := by
  classical
  unfold centralEndpointInformation
  have hlevels :
      ∑ s ∈ Finset.range (M + 1),
          centralLevelRenyiInformation M s theta eta ≤
        (3 : ℝ) ^ theta *
          ∑ s ∈ Finset.range (M + 1),
            ∑ u ∈ activeMixtureIndices (Finset.univ : Finset (Fin M))
                (centralLevelCohortSet M s theta eta),
              ((fixedSet (M - (u : ℕ)) s).card : ℝ) *
                fixedRenyiMoment (M - (u : ℕ)) s theta := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    exact centralLevelRenyiInformation_le_sharp htheta0
      (Nat.le_of_lt_succ (Finset.mem_range.mp hs))
  have hreindex := sum_active_central_cohorts_eq_admissible_lengths M theta eta
    (fun u s => ((fixedSet (M - (u : ℕ)) s).card : ℝ) *
      fixedRenyiMoment (M - (u : ℕ)) s theta)
  have hpow : 0 < (2 : ℝ) ^ M := by positivity
  apply (div_le_iff₀ hpow).2
  calc
    ∑ s ∈ Finset.range (M + 1),
        centralLevelRenyiInformation M s theta eta ≤
      (3 : ℝ) ^ theta *
        ∑ s ∈ Finset.range (M + 1),
          ∑ u ∈ activeMixtureIndices (Finset.univ : Finset (Fin M))
              (centralLevelCohortSet M s theta eta),
            ((fixedSet (M - (u : ℕ)) s).card : ℝ) *
              fixedRenyiMoment (M - (u : ℕ)) s theta := hlevels
    _ = (3 : ℝ) ^ theta *
        ∑ u : Fin M,
          ∑ s ∈ shellAdmissibleLengthSet M (M - (u : ℕ)) theta eta,
            ((fixedSet (M - (u : ℕ)) s).card : ℝ) *
              fixedRenyiMoment (M - (u : ℕ)) s theta := by rw [hreindex]
    _ ≤ (3 : ℝ) ^ theta *
        ∑ u : Fin M,
          ((2 : ℝ) ^ M *
            (((2 : ℝ) ^ (u : ℕ))⁻¹ *
              (centralMomentConstant theta eta *
                (M + 1 : ℝ) ^ (1 + theta)))) := by
      gcongr with u
      have hu := admissible_cohort_sum_div_pow_le_sharp u
        htheta0 htheta1 heta0 heta1
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (div_le_iff₀ hpow).mp hu
    _ = (2 : ℝ) ^ M *
        ((3 : ℝ) ^ theta *
          (centralMomentConstant theta eta * (M + 1 : ℝ) ^ (1 + theta)) *
            (∑ u : Fin M, ((2 : ℝ) ^ (u : ℕ))⁻¹)) := by
      conv_lhs => rw [Finset.mul_sum]
      calc
        ∑ u : Fin M,
            (3 : ℝ) ^ theta *
              ((2 : ℝ) ^ M * (((2 : ℝ) ^ (u : ℕ))⁻¹ *
                (centralMomentConstant theta eta *
                  (M + 1 : ℝ) ^ (1 + theta)))) =
          ∑ u : Fin M,
            ((2 : ℝ) ^ M * ((3 : ℝ) ^ theta *
              (centralMomentConstant theta eta *
                (M + 1 : ℝ) ^ (1 + theta)))) *
              ((2 : ℝ) ^ (u : ℕ))⁻¹ := by
            apply Finset.sum_congr rfl
            intro u hu
            ring
        _ = ((2 : ℝ) ^ M * ((3 : ℝ) ^ theta *
              (centralMomentConstant theta eta *
                (M + 1 : ℝ) ^ (1 + theta)))) *
              (∑ u : Fin M, ((2 : ℝ) ^ (u : ℕ))⁻¹) := by
            rw [Finset.mul_sum]
        _ = _ := by ring
    _ ≤ (2 : ℝ) ^ M *
        (2 * (3 : ℝ) ^ theta * centralMomentConstant theta eta *
          (M + 1 : ℝ) ^ (1 + theta)) := by
      have hsum := sum_fin_two_pow_inv_le_two M
      have hcoef : 0 ≤ (3 : ℝ) ^ theta *
          (centralMomentConstant theta eta * (M + 1 : ℝ) ^ (1 + theta)) := by
        exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (mul_nonneg
            (centralMomentConstant_pos htheta0 htheta1 heta0 heta1).le
            (Real.rpow_nonneg (by positivity) _))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        (3 : ℝ) ^ theta *
            (centralMomentConstant theta eta * (M + 1 : ℝ) ^ (1 + theta)) *
              (∑ u : Fin M, ((2 : ℝ) ^ (u : ℕ))⁻¹) ≤
          (3 : ℝ) ^ theta *
            (centralMomentConstant theta eta * (M + 1 : ℝ) ^ (1 + theta)) * 2 :=
          mul_le_mul_of_nonneg_left hsum hcoef
        _ = 2 * (3 : ℝ) ^ theta * centralMomentConstant theta eta *
            (M + 1 : ℝ) ^ (1 + theta) := by ring
    _ = (2 * (3 : ℝ) ^ theta * centralMomentConstant theta eta *
          (M + 1 : ℝ) ^ (1 + theta)) * (2 : ℝ) ^ M := by ring

/-- Real-power polynomial absorption, corresponding to paper equation
(5.21). -/
theorem rpow_succ_mul_exp_neg_le
    {B r zeta x : ℝ}
    (hB : 0 < B) (hr : 0 < r)
    (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1)
    (hx : 1 ≤ x) :
    (x + 1) ^ B * Real.exp (-r * x) ≤
      (2 : ℝ) ^ B * (((1 - zeta) * r / B) ^ (-B)) *
        Real.exp (-(zeta * r) * x) := by
  let a := (1 - zeta) * r / B
  have ha : 0 < a := by
    dsimp [a]
    exact div_pos (mul_pos (sub_pos.mpr hzeta1) hr) hB
  have hax : a * x ≤ Real.exp (a * x) := by
    nlinarith [Real.add_one_le_exp (a * x)]
  have hxexp : x ≤ a⁻¹ * Real.exp (a * x) := by
    calc
      x = a⁻¹ * (a * x) := by field_simp [ha.ne']
      _ ≤ a⁻¹ * Real.exp (a * x) :=
        mul_le_mul_of_nonneg_left hax (inv_nonneg.mpr ha.le)
  have hsucc : x + 1 ≤ 2 * x := by linarith
  have hbase : x + 1 ≤ 2 * (a⁻¹ * Real.exp (a * x)) :=
    hsucc.trans (mul_le_mul_of_nonneg_left hxexp (by norm_num))
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ x + 1) hbase hB.le
  have hpow' :
      (x + 1) ^ B ≤
        (2 : ℝ) ^ B * a ^ (-B) * Real.exp (B * (a * x)) := by
    calc
      (x + 1) ^ B ≤ (2 * (a⁻¹ * Real.exp (a * x))) ^ B := hpow
      _ = (2 : ℝ) ^ B * a ^ (-B) * Real.exp (B * (a * x)) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
        rw [Real.mul_rpow (inv_nonneg.mpr ha.le) (Real.exp_nonneg _)]
        rw [← Real.rpow_neg_eq_inv_rpow]
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        ring_nf
  calc
    (x + 1) ^ B * Real.exp (-r * x) ≤
        ((2 : ℝ) ^ B * a ^ (-B) * Real.exp (B * (a * x))) *
          Real.exp (-r * x) :=
      mul_le_mul_of_nonneg_right hpow' (Real.exp_nonneg _)
    _ = (2 : ℝ) ^ B * a ^ (-B) * Real.exp (-(zeta * r) * x) := by
      have hexp :
          Real.exp (B * (a * x)) * Real.exp (-r * x) =
            Real.exp (-(zeta * r) * x) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [a]
        field_simp [hB.ne']
        ring
      rw [show
        (2 : ℝ) ^ B * a ^ (-B) * Real.exp (B * (a * x)) * Real.exp (-r * x) =
          ((2 : ℝ) ^ B * a ^ (-B)) *
            (Real.exp (B * (a * x)) * Real.exp (-r * x)) by ring]
      rw [hexp]
    _ = _ := by rfl

/-- Balanced retained-central shell estimate with the sharp real
polynomial exponent. -/
theorem centralSourceEndpointBad_div_pow_le_balanced_sharp
    {S : Set ℕ} {C D theta eta : ℝ}
    (hS : QuantitativeDensity.IsCDDense S C D)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (M : ℕ) :
    ((centralSourceEndpointBad S M theta eta).card : ℝ) /
        (2 ^ M : ℝ) ≤
      (C * Real.exp (-D * Real.log 3) +
          2 * (3 : ℝ) ^ theta * centralMomentConstant theta eta *
            (M + 1 : ℝ) ^ (1 + theta)) *
        Real.exp (-centralRenyiRate theta D * M) := by
  have hbase := centralSourceEndpointBad_div_pow_le hS M theta eta
    (centralRenyiThreshold theta D M)
    (centralRenyiThreshold_pos theta D M) htheta0
  have hmoment := centralEndpointInformation_le_sharp
    htheta0 htheta1 heta0 heta1 (M := M)
  calc
    ((centralSourceEndpointBad S M theta eta).card : ℝ) / (2 ^ M : ℝ) ≤
      C * centralRenyiThreshold theta D M * Real.exp (-D * Real.log 3) *
          ((1 + Real.exp (-D * Real.log 3)) / 2) ^ M +
        (centralRenyiThreshold theta D M) ^ (-theta) *
          centralEndpointInformation M theta eta := hbase
    _ ≤ C * centralRenyiThreshold theta D M * Real.exp (-D * Real.log 3) *
          ((1 + Real.exp (-D * Real.log 3)) / 2) ^ M +
        (centralRenyiThreshold theta D M) ^ (-theta) *
          (2 * (3 : ℝ) ^ theta * centralMomentConstant theta eta *
            (M + 1 : ℝ) ^ (1 + theta)) := by
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_left hmoment
        (Real.rpow_nonneg (centralRenyiThreshold_pos theta D M).le _)
    _ = (C * Real.exp (-D * Real.log 3) +
          2 * (3 : ℝ) ^ theta * centralMomentConstant theta eta *
            (M + 1 : ℝ) ^ (1 + theta)) *
        Real.exp (-centralRenyiRate theta D * M) := by
      rw [centralRenyiThreshold_neg_rpow M htheta0]
      rw [show
        C * centralRenyiThreshold theta D M * Real.exp (-D * Real.log 3) *
            ((1 + Real.exp (-D * Real.log 3)) / 2) ^ M =
          C * Real.exp (-D * Real.log 3) *
            (centralRenyiThreshold theta D M *
              ((1 + Real.exp (-D * Real.log 3)) / 2) ^ M) by ring]
      rw [centralRenyiThreshold_mul_oddRate M htheta0]
      ring

/-- Full finite-shell estimate with the sharp central moment. -/
theorem sourceEndpointBad_div_pow_le_centralRenyi_sharp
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
        (C * Real.exp (-D * Real.log 3) +
            2 * (3 : ℝ) ^ theta * centralMomentConstant theta eta *
              (M + 1 : ℝ) ^ (1 + theta)) *
          Real.exp (-centralRenyiRate theta D * M) := by
  have hsplit := card_sourceEndpointBad_le_discard_add_central S M theta eta
  have hdiscard := card_centralDiscardedSourceSet_cast_le
    hKM heta0 hetaHalf hK hetaM hstartup
  have hcentral := centralSourceEndpointBad_div_pow_le_balanced_sharp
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
        ((centralSourceEndpointBad S M theta eta).card : ℝ) / (2 ^ M : ℝ) := by ring
    _ ≤ ((((M + 1) * 2 ^ (M - K) : ℕ) : ℝ) +
          (2 : ℝ) ^ M * (2 * Real.exp (-2 * (eta / 4) ^ 2 * M))) /
          (2 ^ M : ℝ) +
        (C * Real.exp (-D * Real.log 3) +
            2 * (3 : ℝ) ^ theta * centralMomentConstant theta eta *
              (M + 1 : ℝ) ^ (1 + theta)) *
          Real.exp (-centralRenyiRate theta D * M) := by
      gcongr
    _ = _ := by field_simp [hpow.ne']

theorem sourceEndpointBad_div_pow_le_centralRenyi_startup_sharp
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
        (C * Real.exp (-D * Real.log 3) +
            2 * (3 : ℝ) ^ theta * centralMomentConstant theta eta *
              (M + 1 : ℝ) ^ (1 + theta)) *
          Real.exp (-centralRenyiRate theta D * M) := by
  have hetaHalf : eta ≤ 1 / 2 := by
    have ha := centralRenyiAlpha_lt_log_ratio htheta0
    have hlog : Real.log 2 / Real.log 3 < 1 := by
      rw [div_lt_one (Real.log_pos (by norm_num))]
      exact Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)
    linarith
  obtain ⟨hKM, hK, hetaM, hstartup⟩ :=
    centralRenyi_startup htheta0 heta0 heta1 hM
  exact sourceEndpointBad_div_pow_le_centralRenyi_sharp
    hS htheta0 htheta1 heta0 hetaHalf heta1
    M (centralRenyiDiscardDepth eta M) hKM hK hetaM hstartup

def sharpCentralRenyiLargeShellConstant
    (C theta eta transport D : ℝ) : ℝ :=
  C + 2 + 4 * ((eta * Real.log 2 / 16)⁻¹) +
    (2 * (3 : ℝ) ^ theta * centralMomentConstant theta eta) *
      ((2 : ℝ) ^ (1 + theta) *
        (((1 - centralRenyiAbsorption theta transport) *
          centralRenyiRate theta D / (1 + theta)) ^ (-(1 + theta))))

theorem sourceEndpointBad_div_pow_le_centralRenyi_absorbed_large_sharp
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
    (M : ℕ) (hM : centralRenyiStartupScale theta eta ≤ M) :
    ((sourceEndpointBad S M).card : ℝ) / (2 ^ M : ℝ) ≤
      sharpCentralRenyiLargeShellConstant C theta eta transport D *
        Real.exp (-centralRenyiShellRate theta transport D * M) := by
  let B := 1 + theta
  let r := centralRenyiRate theta D
  let zeta := centralRenyiAbsorption theta transport
  let rs := centralRenyiShellRate theta transport D
  let rL := eta * Real.log 2 / 8
  let A := 2 * (3 : ℝ) ^ theta * centralMomentConstant theta eta
  have hB : 0 < B := by dsimp [B]; linarith
  have hr : 0 < r := centralRenyiRate_pos htheta0 hS.D_pos
  have hz0 : 0 < zeta := centralRenyiAbsorption_pos htheta0 htransport0
  have hz1 : zeta < 1 := centralRenyiAbsorption_lt_one htheta0 htransport
  have hrs : rs = zeta * r := rfl
  have hrL : 0 < rL := by dsimp [rL]; positivity
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
      (centralMomentConstant_pos htheta0 htheta1 heta0 heta1).le
  have hM1 : (1 : ℝ) ≤ M := by
    have hscale : (4 : ℝ) ≤ centralRenyiStartupScale theta eta := by
      unfold centralRenyiStartupScale
      exact le_max_left _ _
    exact (show (1 : ℝ) ≤ 4 by norm_num).trans (hscale.trans hM)
  have hstart := sourceEndpointBad_div_pow_le_centralRenyi_startup_sharp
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
      2 * Real.exp (-2 * (eta / 4) ^ 2 * M) ≤ 2 * Real.exp (-rs * M) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right hcutParity
      (show 0 ≤ (M : ℝ) by positivity)
    have hneg := neg_le_neg hmul
    simpa [rs, show 2 * (eta / 4) ^ 2 = eta ^ 2 / 8 by ring] using hneg
  have hcentralExp : Real.exp (-r * M) ≤ Real.exp (-rs * M) := by
    apply Real.exp_le_exp.mpr
    have hzr : zeta * r ≤ r := mul_le_of_le_one_left hr.le hz1.le
    have hneg := neg_le_neg (mul_le_mul_of_nonneg_right hzr
      (show 0 ≤ (M : ℝ) by positivity))
    simpa [hrs, mul_assoc] using hneg
  have htarget :
      C * Real.exp (-D * Real.log 3) * Real.exp (-r * M) ≤
        C * Real.exp (-rs * M) := by
    have hq : Real.exp (-D * Real.log 3) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hS.D_pos.le)
        (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
    calc
      C * Real.exp (-D * Real.log 3) * Real.exp (-r * M) ≤
          C * 1 * Real.exp (-r * M) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hq hS.C_pos.le) (Real.exp_nonneg _)
      _ = C * Real.exp (-r * M) := by ring
      _ ≤ C * Real.exp (-rs * M) :=
        mul_le_mul_of_nonneg_left hcentralExp hS.C_pos.le
  have hmoment :
      A * (M + 1 : ℝ) ^ B * Real.exp (-r * M) ≤
        (A * ((2 : ℝ) ^ B * (((1 - zeta) * r / B) ^ (-B)))) *
          Real.exp (-rs * M) := by
    have hp := rpow_succ_mul_exp_neg_le hB hr hz0 hz1 hM1
    rw [hrs]
    calc
      A * (M + 1 : ℝ) ^ B * Real.exp (-r * M) =
          A * ((M + 1 : ℝ) ^ B * Real.exp (-r * M)) := by ring
      _ ≤ A * ((2 : ℝ) ^ B * (((1 - zeta) * r / B) ^ (-B)) *
            Real.exp (-(zeta * r) * M)) :=
        mul_le_mul_of_nonneg_left hp hA
      _ = (A * ((2 : ℝ) ^ B * (((1 - zeta) * r / B) ^ (-B)))) *
          Real.exp (-(zeta * r) * M) := by ring
  have hcentral :
      (C * Real.exp (-D * Real.log 3) + A * (M + 1 : ℝ) ^ B) *
          Real.exp (-r * M) ≤
        (C + A * ((2 : ℝ) ^ B * (((1 - zeta) * r / B) ^ (-B)))) *
          Real.exp (-rs * M) := by
    rw [add_mul, add_mul]
    exact add_le_add htarget hmoment
  calc
    ((sourceEndpointBad S M).card : ℝ) / (2 ^ M : ℝ) ≤
        (((((M + 1) * 2 ^ (M - centralRenyiDiscardDepth eta M) : ℕ) : ℝ) /
            (2 ^ M : ℝ)) +
          2 * Real.exp (-2 * (eta / 4) ^ 2 * M) +
          (C * Real.exp (-D * Real.log 3) + A * (M + 1 : ℝ) ^ B) *
            Real.exp (-r * M)) := by
      simpa [A, B, r] using hstart
    _ ≤ (4 * ((eta * Real.log 2 / 16)⁻¹) + 2 + C +
          A * ((2 : ℝ) ^ B * (((1 - zeta) * r / B) ^ (-B)))) *
          Real.exp (-rs * M) := by
      exact (add_le_add (add_le_add hlateAbs hparity) hcentral).trans_eq (by ring)
    _ = sharpCentralRenyiLargeShellConstant C theta eta transport D *
          Real.exp (-centralRenyiShellRate theta transport D * M) := by
      dsimp [sharpCentralRenyiLargeShellConstant, A, B, r, zeta, rs]
      ring

end


end FixedTotal

end CollatzEndpointTransport
