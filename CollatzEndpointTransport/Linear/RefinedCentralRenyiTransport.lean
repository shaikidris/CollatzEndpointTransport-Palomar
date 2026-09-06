/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/
import CollatzEndpointTransport.Linear.SharpCentralRenyiPullback
import Mathlib.Analysis.MeanInequalities

/-!
# Refined central Renyi transport

This module replaces the heavy/ordinary-fiber split by a direct finite
Holder estimate.  The resulting target dependence is sublinear in the input
density constant.  The sharper fixed-size-separator moment is developed in a
separate module and will feed the same interface.
-/

namespace CollatzEndpointTransport

namespace FixedTotal

open Nat Finset
open scoped Real

noncomputable section

/-- Weighted finite Holder in the exponent coordinates used by the endpoint
transport argument. -/
theorem sum_weight_mul_rpow_mul_rpow_le
    {ι : Type*} (U : Finset ι) (w a b : ι → ℝ)
    {theta : ℝ} (htheta : 0 < theta)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i ∈ U,
        w i * (a i) ^ (theta / (1 + theta)) *
          (b i) ^ (1 / (1 + theta)) ≤
      (∑ i ∈ U, w i * a i) ^ (theta / (1 + theta)) *
        (∑ i ∈ U, w i * b i) ^ (1 / (1 + theta)) := by
  let p := (1 + theta) / theta
  let q := 1 + theta
  have hq : 0 < q := by dsimp [q]; linarith
  have hp : 1 < p := by
    dsimp [p]
    rw [lt_div_iff₀ htheta]
    linarith
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    dsimp [p, q]
    field_simp [htheta.ne', hq.ne']
    ring
  let f : ι → ℝ := fun i => (w i * a i) ^ (theta / (1 + theta))
  let g : ι → ℝ := fun i => (w i * b i) ^ (1 / (1 + theta))
  have hf : ∀ i ∈ U, 0 ≤ f i := by
    intro i hi
    exact Real.rpow_nonneg (mul_nonneg (hw i) (ha i)) _
  have hg : ∀ i ∈ U, 0 ≤ g i := by
    intro i hi
    exact Real.rpow_nonneg (mul_nonneg (hw i) (hb i)) _
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg
    (s := U) (f := f) (g := g) hpq hf hg
  have hfpow : ∀ i ∈ U, (f i) ^ p = w i * a i := by
    intro i hi
    dsimp [f, p]
    rw [← Real.rpow_mul (mul_nonneg (hw i) (ha i))]
    have hthetaOne : 1 + theta ≠ 0 := hq.ne'
    have hexp : theta / (1 + theta) * ((1 + theta) / theta) = 1 := by
      field_simp [htheta.ne', hthetaOne]
    rw [hexp, Real.rpow_one]
  have hgpow : ∀ i ∈ U, (g i) ^ q = w i * b i := by
    intro i hi
    dsimp [g, q]
    rw [← Real.rpow_mul (mul_nonneg (hw i) (hb i))]
    have hexp : 1 / (1 + theta) * (1 + theta) = 1 := by
      field_simp [hq.ne']
    rw [hexp, Real.rpow_one]
  have hproduct : ∀ i ∈ U,
      f i * g i =
        w i * (a i) ^ (theta / (1 + theta)) *
          (b i) ^ (1 / (1 + theta)) := by
    intro i hi
    dsimp [f, g]
    rw [Real.mul_rpow (hw i) (ha i), Real.mul_rpow (hw i) (hb i)]
    have hsum : theta / (1 + theta) + 1 / (1 + theta) = 1 := by
      field_simp [hq.ne']
      ring
    calc
      w i ^ (theta / (1 + theta)) * a i ^ (theta / (1 + theta)) *
          (w i ^ (1 / (1 + theta)) * b i ^ (1 / (1 + theta))) =
          (w i ^ (theta / (1 + theta)) *
            w i ^ (1 / (1 + theta))) *
              a i ^ (theta / (1 + theta)) *
                b i ^ (1 / (1 + theta)) := by ring
      _ = w i ^ (theta / (1 + theta) + 1 / (1 + theta)) *
              a i ^ (theta / (1 + theta)) *
                b i ^ (1 / (1 + theta)) := by
            rw [Real.rpow_add_of_nonneg (hw i) (by positivity) (by positivity)]
      _ = w i * a i ^ (theta / (1 + theta)) *
              b i ^ (1 / (1 + theta)) := by
            rw [hsum, Real.rpow_one]
  calc
    ∑ i ∈ U,
        w i * (a i) ^ (theta / (1 + theta)) *
          (b i) ^ (1 / (1 + theta)) =
        ∑ i ∈ U, f i * g i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (hproduct i hi).symm
    _ ≤ (∑ i ∈ U, (f i) ^ p) ^ (1 / p) *
          (∑ i ∈ U, (g i) ^ q) ^ (1 / q) := hholder
    _ = (∑ i ∈ U, w i * a i) ^ (theta / (1 + theta)) *
          (∑ i ∈ U, w i * b i) ^ (1 / (1 + theta)) := by
      have hfsum : ∑ i ∈ U, (f i) ^ p = ∑ i ∈ U, w i * a i := by
        apply Finset.sum_congr rfl
        exact hfpow
      have hgsum : ∑ i ∈ U, (g i) ^ q = ∑ i ∈ U, w i * b i := by
        apply Finset.sum_congr rfl
        exact hgpow
      rw [hfsum, hgsum]
      dsimp [p, q]
      have hexp : 1 / ((1 + theta) / theta) = theta / (1 + theta) := by
        field_simp [htheta.ne', hq.ne']
      rw [hexp]

/-- Direct finite Holder bound for the bad endpoint fibers at one odd-count
level.  This is the replacement for the heavy/ordinary split. -/
theorem centralLevelBadMass_cast_le_holder_raw
    (S : Set ℕ) (M s : ℕ) (theta eta : ℝ)
    (htheta : 0 < theta) :
    (centralLevelBadMass S M s theta eta : ℝ) ≤
      ((centralLevelBadEndpointSet S M s theta eta).card : ℝ) ^
          (theta / (1 + theta)) *
        (∑ y ∈ centralLevelEndpointSet M s theta eta,
          (centralLevelFiberCard M s theta eta y : ℝ) ^ (1 + theta)) ^
            (1 / (1 + theta)) := by
  classical
  let E := centralLevelBadEndpointSet S M s theta eta
  let V := centralLevelEndpointSet M s theta eta
  let p := (1 + theta) / theta
  let q := 1 + theta
  have hq : 0 < q := by dsimp [q]; linarith
  have hp : 1 < p := by
    dsimp [p]
    rw [lt_div_iff₀ htheta]
    linarith
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    dsimp [p, q]
    field_simp [htheta.ne', hq.ne']
    ring
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg
    (s := E) (f := fun _y => (1 : ℝ))
    (g := fun y => (centralLevelFiberCard M s theta eta y : ℝ))
    hpq (by intro i hi; positivity) (by intro i hi; positivity)
  have hsumFiber :
      (∑ y ∈ E, (1 : ℝ) *
          (centralLevelFiberCard M s theta eta y : ℝ)) =
        (centralLevelBadMass S M s theta eta : ℝ) := by
    rw [centralLevelBadMass_eq_sum_bad]
    push_cast
    simp [E]
  have hones : ∑ _y ∈ E, (1 : ℝ) ^ p = (E.card : ℝ) := by simp
  have hmomentSubset :
      (∑ y ∈ E,
          (centralLevelFiberCard M s theta eta y : ℝ) ^ q) ≤
        ∑ y ∈ V,
          (centralLevelFiberCard M s theta eta y : ℝ) ^ q := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro y hy
      exact (Finset.mem_filter.mp hy).1
    · intro y hyV hyE
      positivity
  have hrootMono :
      (∑ y ∈ E,
          (centralLevelFiberCard M s theta eta y : ℝ) ^ q) ^ (1 / q) ≤
        (∑ y ∈ V,
          (centralLevelFiberCard M s theta eta y : ℝ) ^ q) ^ (1 / q) := by
    exact Real.rpow_le_rpow (sum_nonneg fun _ _ => by positivity)
      hmomentSubset (by positivity)
  have hexp : 1 / p = theta / (1 + theta) := by
    dsimp [p]
    field_simp [htheta.ne', hq.ne']
  rw [hsumFiber, hones, hexp] at hholder
  calc
    (centralLevelBadMass S M s theta eta : ℝ) ≤
        (E.card : ℝ) ^ (theta / (1 + theta)) *
          (∑ y ∈ E,
            (centralLevelFiberCard M s theta eta y : ℝ) ^ q) ^
              (1 / q) := hholder
    _ ≤ (E.card : ℝ) ^ (theta / (1 + theta)) *
          (∑ y ∈ V,
            (centralLevelFiberCard M s theta eta y : ℝ) ^ q) ^
              (1 / q) :=
      mul_le_mul_of_nonneg_left hrootMono
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by simp [E, V, q]

/-- The target density bound normalized by the ambient endpoint interval at
one odd-count level. -/
theorem centralLevelBadEndpointDensity_le
    {S : Set ℕ} {C D : ℝ}
    (hS : QuantitativeDensity.IsCDDense S C D)
    (M s : ℕ) (theta eta : ℝ) :
    ((centralLevelBadEndpointSet S M s theta eta).card : ℝ) /
        (3 : ℝ) ^ (s + 1) ≤
      C * (Real.exp (-D * Real.log 3)) ^ (s + 1) := by
  have hcard := card_centralLevelBadEndpointSet_le hS M s theta eta
  have hpow : 0 < (3 : ℝ) ^ (s + 1) := by positivity
  calc
    ((centralLevelBadEndpointSet S M s theta eta).card : ℝ) /
          (3 : ℝ) ^ (s + 1) ≤
        (C * ((3 : ℝ) ^ (s + 1)) ^ (1 - D)) /
          (3 : ℝ) ^ (s + 1) :=
      div_le_div_of_nonneg_right hcard hpow.le
    _ = C * ((((3 : ℝ) ^ (s + 1)) ^ (1 - D)) /
          (3 : ℝ) ^ (s + 1)) := by ring
    _ = C * (Real.exp (-D * Real.log 3)) ^ (s + 1) := by
      rw [three_pow_rpow_one_sub_div]

/-- Algebraic normalization of a Holder product when the moment has been
rescaled by `(R / N)^theta`. -/
theorem holder_product_normalization
    {E moment info N R P theta : ℝ}
    (hN : 0 < N) (hR : 0 < R) (hP : 0 < P)
    (hE : 0 ≤ E) (hmoment : 0 ≤ moment)
    (hinfo : info = (R / N) ^ theta * moment)
    (htheta : 0 < theta) :
    E ^ (theta / (1 + theta)) *
          moment ^ (1 / (1 + theta)) / P =
      (N / P) * (E / R) ^ (theta / (1 + theta)) *
        (info / N) ^ (1 / (1 + theta)) := by
  have hq : 0 < 1 + theta := by linarith
  have hRN : 0 ≤ R / N := (div_pos hR hN).le
  have hinfo0 : 0 ≤ info := by rw [hinfo]; positivity
  rw [hinfo]
  rw [Real.div_rpow hE hR.le]
  rw [Real.div_rpow (mul_nonneg (Real.rpow_nonneg hRN _) hmoment) hN.le]
  rw [Real.mul_rpow (Real.rpow_nonneg hRN _) hmoment]
  rw [← Real.rpow_mul hRN]
  have hmul : theta * (1 / (1 + theta)) = theta / (1 + theta) := by ring
  rw [hmul]
  rw [Real.div_rpow hR.le hN.le]
  field_simp [hN.ne', hR.ne', hP.ne']
  have hsum :
      theta / (1 + theta) + 1 / (1 + theta) = 1 := by
    field_simp [hq.ne']
    ring
  have hNpow :
      N ^ (theta / (1 + theta)) * N ^ (1 / (1 + theta)) = N := by
    rw [← Real.rpow_add hN, hsum, Real.rpow_one]
  rw [show
    E ^ (theta / (1 + theta)) * moment ^ (1 / (1 + theta)) *
          N ^ (theta / (1 + theta)) * N ^ (1 / (1 + theta)) =
        (E ^ (theta / (1 + theta)) * moment ^ (1 / (1 + theta))) *
          (N ^ (theta / (1 + theta)) * N ^ (1 / (1 + theta))) by ring]
  rw [hNpow]

/-- Direct Holder transport at one odd-count level, normalized by the dyadic
shell size. -/
theorem centralLevelBadMass_div_pow_le_holder
    {S : Set ℕ} {C D : ℝ}
    (hS : QuantitativeDensity.IsCDDense S C D)
    (M s : ℕ) (theta eta : ℝ)
    (htheta : 0 < theta) (hs : s ≤ M) :
    (centralLevelBadMass S M s theta eta : ℝ) / (2 : ℝ) ^ M ≤
      (((sourceOddLevel M s).card : ℝ) / (2 : ℝ) ^ M) *
        (C * (Real.exp (-D * Real.log 3)) ^ (s + 1)) ^
          (theta / (1 + theta)) *
        (centralLevelRenyiInformation M s theta eta /
          (sourceOddLevel M s).card) ^ (1 / (1 + theta)) := by
  have hNnat : 0 < (sourceOddLevel M s).card := by
    rw [card_sourceOddLevel]
    exact Nat.choose_pos hs
  have hN : 0 < ((sourceOddLevel M s).card : ℝ) := by exact_mod_cast hNnat
  have hR : 0 < (3 : ℝ) ^ (s + 1) := by positivity
  have hP : 0 < (2 : ℝ) ^ M := by positivity
  have hraw := centralLevelBadMass_cast_le_holder_raw
    S M s theta eta htheta
  have hnormalize := holder_product_normalization
    (E := ((centralLevelBadEndpointSet S M s theta eta).card : ℝ))
    (moment := ∑ y ∈ centralLevelEndpointSet M s theta eta,
      (centralLevelFiberCard M s theta eta y : ℝ) ^ (1 + theta))
    (info := centralLevelRenyiInformation M s theta eta)
    (N := ((sourceOddLevel M s).card : ℝ))
    (R := (3 : ℝ) ^ (s + 1)) (P := (2 : ℝ) ^ M)
    hN hR hP (Nat.cast_nonneg _)
    (sum_nonneg fun _ _ => by positivity)
    (centralLevelRenyiFactor_eq M s theta eta).symm htheta
  have hdensity := centralLevelBadEndpointDensity_le hS M s theta eta
  have hrho : 0 ≤ theta / (1 + theta) := by positivity
  have hinfoNonneg :
      0 ≤ centralLevelRenyiInformation M s theta eta := by
    unfold centralLevelRenyiInformation
    positivity
  calc
    (centralLevelBadMass S M s theta eta : ℝ) / (2 : ℝ) ^ M ≤
        (((centralLevelBadEndpointSet S M s theta eta).card : ℝ) ^
            (theta / (1 + theta)) *
          (∑ y ∈ centralLevelEndpointSet M s theta eta,
            (centralLevelFiberCard M s theta eta y : ℝ) ^ (1 + theta)) ^
              (1 / (1 + theta))) / (2 : ℝ) ^ M :=
      div_le_div_of_nonneg_right hraw hP.le
    _ = (((sourceOddLevel M s).card : ℝ) / (2 : ℝ) ^ M) *
          (((centralLevelBadEndpointSet S M s theta eta).card : ℝ) /
            (3 : ℝ) ^ (s + 1)) ^ (theta / (1 + theta)) *
          (centralLevelRenyiInformation M s theta eta /
            (sourceOddLevel M s).card) ^ (1 / (1 + theta)) := hnormalize
    _ ≤ (((sourceOddLevel M s).card : ℝ) / (2 : ℝ) ^ M) *
          (C * (Real.exp (-D * Real.log 3)) ^ (s + 1)) ^
            (theta / (1 + theta)) *
          (centralLevelRenyiInformation M s theta eta /
            (sourceOddLevel M s).card) ^ (1 / (1 + theta)) := by
      apply mul_le_mul_of_nonneg_right _
        (Real.rpow_nonneg (div_nonneg hinfoNonneg hN.le) _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow (by positivity) hdensity hrho

end

end FixedTotal

end CollatzEndpointTransport
