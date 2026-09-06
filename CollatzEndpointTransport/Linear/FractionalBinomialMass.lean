/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/
import CollatzEndpointTransport.Common.TerrasBinomialTail
import Mathlib.Analysis.Real.Sqrt

/-!
# Fractional Binomial Mass

The symmetric binomial law on `H` bits is decomposed into annuli of width
`Nat.sqrt H + 3` about its integer center.  Every annulus contains at most
twice that many levels, while Hoeffding gives a geometric bound for its total
mass after the annular index is squared.  Concavity on each annulus then gives
the `H^(theta / 2)` fractional-mass estimate used by endpoint transport.
-/

namespace CollatzEndpointTransport

namespace FixedTotal

open Nat Finset
open scoped Real

noncomputable section

set_option maxHeartbeats 200000

/-- Symmetric-binomial mass at weight `k` among `H` bits. -/
def symmetricBinomialMass (H k : ℕ) : ℝ :=
  (H.choose k : ℝ) / (2 : ℝ) ^ H

/-- Integer distance from the lower of the two central weights. -/
def binomialCenterDistance (H k : ℕ) : ℕ :=
  if k ≤ H / 2 then H / 2 - k else k - H / 2

/-- Annular width.  The additive slack makes the Hoeffding exponent uniform
across even and odd `H`. -/
def binomialAnnulusWidth (H : ℕ) : ℕ := Nat.sqrt H + 3

/-- The `j`th annulus of binomial weights about `H / 2`. -/
def binomialAnnulus (H j : ℕ) : Finset ℕ :=
  (Finset.range (H + 1)).filter fun k =>
    j * binomialAnnulusWidth H ≤ binomialCenterDistance H k ∧
      binomialCenterDistance H k < (j + 1) * binomialAnnulusWidth H

/-- Side and distance determine the weight uniquely. -/
def binomialAnnulusCode (H k : ℕ) : Bool × ℕ :=
  (decide (k ≤ H / 2), binomialCenterDistance H k)

theorem binomialAnnulusCode_injective (H : ℕ) :
    Function.Injective (binomialAnnulusCode H) := by
  intro k l hkl
  have hside := congrArg Prod.fst hkl
  have hdist := congrArg Prod.snd hkl
  by_cases hk : k ≤ H / 2 <;> by_cases hl : l ≤ H / 2
  · simp [binomialAnnulusCode, binomialCenterDistance, hk, hl] at hdist
    omega
  · simp [binomialAnnulusCode, hk, hl] at hside
  · simp [binomialAnnulusCode, hk, hl] at hside
  · simp [binomialAnnulusCode, binomialCenterDistance, hk, hl] at hdist
    omega

theorem binomialCenterDistance_le
    {H k : ℕ} (hk : k ≤ H) :
    binomialCenterDistance H k ≤ H := by
  unfold binomialCenterDistance
  split_ifs <;> omega

theorem binomialAnnulusWidth_pos (H : ℕ) :
    0 < binomialAnnulusWidth H := by
  unfold binomialAnnulusWidth
  omega

theorem binomialAnnulus_card_le (H j : ℕ) :
    (binomialAnnulus H j).card ≤ 2 * binomialAnnulusWidth H := by
  classical
  let A := binomialAnnulus H j
  let W := binomialAnnulusWidth H
  let code := binomialAnnulusCode H
  let codes : Finset (Bool × ℕ) :=
    Finset.univ.product (Finset.Ico (j * W) ((j + 1) * W))
  have himage : A.image code ⊆ codes := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨k, hkA, rfl⟩ := hz
    have hkData :
        j * W ≤ binomialCenterDistance H k ∧
          binomialCenterDistance H k < (j + 1) * W := by
      simpa [A, W, binomialAnnulus] using (Finset.mem_filter.mp hkA).2
    change binomialAnnulusCode H k ∈
      Finset.univ.product (Finset.Ico (j * W) ((j + 1) * W))
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [binomialAnnulusCode] using (Finset.mem_Ico.mpr hkData)
  have hcardImage : (A.image code).card = A.card := by
    exact Finset.card_image_of_injective A
      (binomialAnnulusCode_injective H)
  calc
    (binomialAnnulus H j).card = (A.image code).card := by
      simpa [A] using hcardImage.symm
    _ ≤ codes.card := Finset.card_le_card himage
    _ = 2 * W := by
      simp [codes, W, Nat.add_mul]
    _ = 2 * binomialAnnulusWidth H := rfl

/-- Every binomial weight belongs to the annulus indexed by integer division
of its central distance by the annular width. -/
theorem mem_binomialAnnulus_index
    {H k : ℕ} (hk : k ∈ Finset.range (H + 1)) :
    k ∈ binomialAnnulus H
      (binomialCenterDistance H k / binomialAnnulusWidth H) := by
  rw [binomialAnnulus, Finset.mem_filter]
  refine ⟨hk, ?_⟩
  let d := binomialCenterDistance H k
  let W := binomialAnnulusWidth H
  have hW : 0 < W := binomialAnnulusWidth_pos H
  constructor
  · exact Nat.div_mul_le_self d W
  · exact (Nat.div_lt_iff_lt_mul hW).mp (Nat.lt_succ_self (d / W))

theorem binomialAnnulus_index_mem_range
    {H k : ℕ} (hk : k ∈ Finset.range (H + 1)) :
    binomialCenterDistance H k / binomialAnnulusWidth H ∈
      Finset.range (H + 1) := by
  rw [Finset.mem_range]
  have hkH : k ≤ H := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hdH := binomialCenterDistance_le hkH
  have hW : 0 < binomialAnnulusWidth H := binomialAnnulusWidth_pos H
  have hdiv : binomialCenterDistance H k / binomialAnnulusWidth H ≤
      binomialCenterDistance H k := Nat.div_le_self _ _
  omega

/-- The annuli partition the complete binomial support. -/
theorem sum_binomialAnnuli
    {H : ℕ} (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (H + 1), f k) =
      ∑ j ∈ Finset.range (H + 1), ∑ k ∈ binomialAnnulus H j, f k := by
  classical
  let index := fun k : ℕ =>
    binomialCenterDistance H k / binomialAnnulusWidth H
  have hmaps : ∀ k ∈ Finset.range (H + 1),
      index k ∈ Finset.range (H + 1) := by
    intro k hk
    exact binomialAnnulus_index_mem_range hk
  calc
    (∑ k ∈ Finset.range (H + 1), f k) =
        ∑ j ∈ Finset.range (H + 1),
          ∑ k ∈ Finset.range (H + 1) with index k = j, f k := by
      exact (Finset.sum_fiberwise_of_maps_to hmaps f).symm
    _ = ∑ j ∈ Finset.range (H + 1),
          ∑ k ∈ binomialAnnulus H j, f k := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr
      · ext k
        simp only [Finset.mem_filter, binomialAnnulus, index]
        constructor
        · rintro ⟨hk, hindex⟩
          refine ⟨hk, ?_⟩
          have hmem := mem_binomialAnnulus_index hk
          simpa [hindex] using (Finset.mem_filter.mp hmem).2
        · rintro ⟨hk, hkann⟩
          refine ⟨hk, ?_⟩
          exact Nat.div_eq_of_lt_le hkann.1 hkann.2
      · intro k hk
        rfl

/-- The symmetric binomial masses sum to one. -/
theorem sum_symmetricBinomialMass (H : ℕ) :
    ∑ k ∈ Finset.range (H + 1), symmetricBinomialMass H k = 1 := by
  unfold symmetricBinomialMass
  rw [← Finset.sum_div]
  have hsum :
      (∑ k ∈ Finset.range (H + 1), (H.choose k : ℝ)) = (2 : ℝ) ^ H := by
    exact_mod_cast Nat.sum_range_choose H
  rw [hsum]
  field_simp

theorem sum_choose_lower_tail (H K : ℕ) :
    (∑ k ∈ Finset.Ico 0 (K + 1), (H.choose k : ℝ)) =
      CollatzEndpointTransport.Terras.lowerBinomialSum H K := by
  simp [CollatzEndpointTransport.Terras.lowerBinomialSum,
    Nat.Ico_zero_eq_range]

theorem sum_choose_upper_tail
    {H K : ℕ} (hKH : K ≤ H) :
    (∑ k ∈ Finset.Ico (H - K) (H + 1), (H.choose k : ℝ)) =
      CollatzEndpointTransport.Terras.lowerBinomialSum H K := by
  calc
    (∑ k ∈ Finset.Ico (H - K) (H + 1), (H.choose k : ℝ)) =
        ∑ k ∈ Finset.Ico 0 (K + 1), (H.choose (H - k) : ℝ) := by
      symm
      simpa using
        (Finset.sum_Ico_reflect (fun k => (H.choose k : ℝ)) 0
          (show K + 1 ≤ H + 1 by omega))
    _ = ∑ k ∈ Finset.Ico 0 (K + 1), (H.choose k : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Nat.choose_symm]
      have hkK : k ≤ K := by
        have := (Finset.mem_Ico.mp hk).2
        omega
      exact hkK.trans hKH
    _ = CollatzEndpointTransport.Terras.lowerBinomialSum H K :=
      sum_choose_lower_tail H K

/-- The cutoff whose symmetric tails cover annulus `j`. -/
def binomialAnnulusCutoff (H j : ℕ) : ℕ :=
  H / 2 + 1 - j * binomialAnnulusWidth H

theorem binomialCenterDistance_le_half_add_one
    {H k : ℕ} (hk : k ≤ H) :
    binomialCenterDistance H k ≤ H / 2 + 1 := by
  unfold binomialCenterDistance
  split_ifs <;> omega

/-- Every noncentral annulus lies in a pair of symmetric binomial tails. -/
theorem binomialAnnulus_subset_tails
    {H j : ℕ} (_hj : 0 < j) :
    binomialAnnulus H j ⊆
      Finset.Ico 0 (binomialAnnulusCutoff H j + 1) ∪
        Finset.Ico (H - binomialAnnulusCutoff H j) (H + 1) := by
  intro k hk
  have hkData := (Finset.mem_filter.mp hk)
  have hkH : k ≤ H := by
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hkData.1)
  have hdistLower := hkData.2.1
  have hdistUpper := binomialCenterDistance_le_half_add_one hkH
  let W := binomialAnnulusWidth H
  let d := j * W
  have hdBound : d ≤ H / 2 + 1 := by
    simpa [d, W] using hdistLower.trans hdistUpper
  have htwoc : 2 * (H / 2) ≤ H := by
    simpa [mul_comm] using Nat.div_mul_le_self H 2
  have hHc : H ≤ 2 * (H / 2) + 1 := by omega
  rw [Finset.mem_union]
  by_cases hside : k ≤ H / 2
  · left
    rw [Finset.mem_Ico]
    constructor
    · omega
    · unfold binomialCenterDistance at hdistLower
      rw [if_pos hside] at hdistLower
      simp only [binomialAnnulusCutoff]
      omega
  · right
    rw [Finset.mem_Ico]
    constructor
    · unfold binomialCenterDistance at hdistLower
      rw [if_neg hside] at hdistLower
      simp only [binomialAnnulusCutoff]
      omega
    · omega

theorem binomialAnnulus_tails_disjoint
    {H j : ℕ} (hH : 0 < H) (hj : 0 < j) :
    Disjoint
      (Finset.Ico 0 (binomialAnnulusCutoff H j + 1))
      (Finset.Ico (H - binomialAnnulusCutoff H j) (H + 1)) := by
  rw [Finset.disjoint_left]
  intro k hkl hku
  have hW : 3 ≤ binomialAnnulusWidth H := by
    unfold binomialAnnulusWidth
    omega
  have hWle : binomialAnnulusWidth H ≤
      j * binomialAnnulusWidth H := by
    simpa using Nat.mul_le_mul_right (binomialAnnulusWidth H)
      (Nat.succ_le_iff.mpr hj)
  have hd3 : 3 ≤ j * binomialAnnulusWidth H := hW.trans hWle
  have hKlt : binomialAnnulusCutoff H j <
      H - binomialAnnulusCutoff H j := by
    by_cases hd : j * binomialAnnulusWidth H ≤ H / 2 + 1
    · have hsum : binomialAnnulusCutoff H j +
          j * binomialAnnulusWidth H = H / 2 + 1 := by
        exact Nat.sub_add_cancel hd
      have htwoc : 2 * (H / 2) ≤ H := by
        simpa [mul_comm] using Nat.div_mul_le_self H 2
      have htwok : 2 * binomialAnnulusCutoff H j < H := by omega
      have hKleH : binomialAnnulusCutoff H j ≤ H := by omega
      have hcancel := Nat.sub_add_cancel hKleH
      omega
    · have hKzero : binomialAnnulusCutoff H j = 0 := by
        exact Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hd)
      simp [hKzero, hH]
  have hl := Finset.mem_Ico.mp hkl
  have hu := Finset.mem_Ico.mp hku
  omega

/-- The total mass of annulus `j` is bounded by a fixed Gaussian profile.
The case `j = 0` uses only total mass one. -/
theorem sum_symmetricBinomialMass_annulus_le
    {H j : ℕ} (hH : 0 < H) :
    (∑ k ∈ binomialAnnulus H j, symmetricBinomialMass H k) ≤
      2 * Real.exp (-2 * (j : ℝ) ^ 2) := by
  by_cases hj0 : j = 0
  · subst j
    have hsub : binomialAnnulus H 0 ⊆ Finset.range (H + 1) := by
      intro k hk
      exact (Finset.mem_filter.mp hk).1
    calc
      (∑ k ∈ binomialAnnulus H 0, symmetricBinomialMass H k) ≤
          ∑ k ∈ Finset.range (H + 1), symmetricBinomialMass H k := by
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun k _ _ => by unfold symmetricBinomialMass; positivity)
      _ = 1 := sum_symmetricBinomialMass H
      _ ≤ 2 * Real.exp (-2 * ((0 : ℕ) : ℝ) ^ 2) := by norm_num
  · have hj : 0 < j := Nat.pos_of_ne_zero hj0
    let W := binomialAnnulusWidth H
    let d := j * W
    let K := binomialAnnulusCutoff H j
    let t : ℝ := ((d : ℝ) - 2) / H
    by_cases hdBound : d ≤ H / 2 + 1
    · have hd2 : 2 ≤ d := by
        have hW : 3 ≤ W := by
          dsimp [W, binomialAnnulusWidth]
          omega
        have hWle : W ≤ d := by
          dsimp [d]
          simpa using Nat.mul_le_mul_right W (Nat.succ_le_iff.mpr hj)
        omega
      have hKH : K ≤ H := by
        dsimp [K, binomialAnnulusCutoff]
        omega
      have ht0 : 0 ≤ t := by
        dsimp [t]
        exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hd2))
          (Nat.cast_nonneg H)
      have hcut : (K : ℝ) ≤ (1 / 2 - t) * H := by
        have hcastK : (K : ℝ) = (H / 2 + 1 : ℕ) - d := by
          dsimp [K, binomialAnnulusCutoff]
          rw [Nat.cast_sub hdBound]
        rw [hcastK]
        push_cast
        dsimp [t]
        have hHR : (0 : ℝ) < H := by exact_mod_cast hH
        field_simp
        have hfloor : (2 : ℝ) * (H / 2 : ℕ) ≤ H := by
          exact_mod_cast (show 2 * (H / 2) ≤ H by
            simpa [mul_comm] using Nat.div_mul_le_self H 2)
        nlinarith
      have htail := CollatzEndpointTransport.Terras.lowerBinomialSum_le_hoeffding
        ht0 hcut
      have hsubset := binomialAnnulus_subset_tails (H := H) hj
      have hdisjoint := binomialAnnulus_tails_disjoint (H := H) hH hj
      have hchoose :
          (∑ k ∈ binomialAnnulus H j, (H.choose k : ℝ)) ≤
            2 * ((2 : ℝ) ^ H * Real.exp (-2 * t ^ 2 * H)) := by
        calc
          (∑ k ∈ binomialAnnulus H j, (H.choose k : ℝ)) ≤
              ∑ k ∈
                  Finset.Ico 0 (K + 1) ∪ Finset.Ico (H - K) (H + 1),
                (H.choose k : ℝ) := by
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (by simpa [K] using hsubset)
              (fun k _ _ => Nat.cast_nonneg _)
          _ = 2 * CollatzEndpointTransport.Terras.lowerBinomialSum H K := by
            rw [Finset.sum_union (by simpa [K] using hdisjoint),
              sum_choose_lower_tail, sum_choose_upper_tail hKH]
            ring
          _ ≤ 2 * ((2 : ℝ) ^ H * Real.exp (-2 * t ^ 2 * H)) := by
            gcongr
      have hsqrt : Real.sqrt (H : ℝ) < (Nat.sqrt H : ℝ) + 1 :=
        Real.real_sqrt_lt_nat_sqrt_succ
      have hdroot : (j : ℝ) * Real.sqrt H ≤ (d : ℝ) - 2 := by
        have hnat : j * (Nat.sqrt H + 1) ≤ d - 2 := by
          apply Nat.le_sub_of_add_le
          dsimp [d, W, binomialAnnulusWidth]
          calc
            j * (Nat.sqrt H + 1) + 2 ≤
                j * (Nat.sqrt H + 1) + 2 * j := by omega
            _ = j * (Nat.sqrt H + 3) := by ring
        have hcast : (j : ℝ) * (Nat.sqrt H + 1 : ℕ) ≤ (d : ℝ) - 2 := by
          exact_mod_cast hnat
        have hmul : (j : ℝ) * Real.sqrt H <
            (j : ℝ) * ((Nat.sqrt H : ℝ) + 1) :=
          mul_lt_mul_of_pos_left hsqrt
            (by exact_mod_cast hj : (0 : ℝ) < j)
        exact hmul.le.trans (by simpa using hcast)
      have hsqroot : (Real.sqrt (H : ℝ)) ^ 2 = H :=
        Real.sq_sqrt (by positivity)
      have hsq : (j : ℝ) ^ 2 * H ≤ ((d : ℝ) - 2) ^ 2 := by
        have hleft0 : 0 ≤ (j : ℝ) * Real.sqrt H := by positivity
        have hright0 : 0 ≤ (d : ℝ) - 2 :=
          sub_nonneg.mpr (by exact_mod_cast hd2)
        nlinarith [sq_nonneg ((d : ℝ) - 2 - (j : ℝ) * Real.sqrt H)]
      have htSquare : (j : ℝ) ^ 2 ≤ t ^ 2 * H := by
        have hHR : (0 : ℝ) < H := by exact_mod_cast hH
        dsimp [t]
        calc
          (j : ℝ) ^ 2 ≤ ((d : ℝ) - 2) ^ 2 / H :=
            (le_div_iff₀ hHR).2 hsq
          _ = (((d : ℝ) - 2) / H) ^ 2 * H := by
            field_simp
      have hexp : Real.exp (-2 * t ^ 2 * H) ≤
          Real.exp (-2 * (j : ℝ) ^ 2) := by
        exact Real.exp_le_exp.mpr (by nlinarith)
      unfold symmetricBinomialMass
      rw [← Finset.sum_div]
      calc
        (∑ k ∈ binomialAnnulus H j, (H.choose k : ℝ)) / (2 : ℝ) ^ H ≤
            (2 * ((2 : ℝ) ^ H * Real.exp (-2 * t ^ 2 * H))) /
              (2 : ℝ) ^ H := by
          exact div_le_div_of_nonneg_right hchoose (by positivity)
        _ = 2 * Real.exp (-2 * t ^ 2 * H) := by field_simp
        _ ≤ 2 * Real.exp (-2 * (j : ℝ) ^ 2) := by gcongr
    · have hempty : binomialAnnulus H j = ∅ := by
        unfold binomialAnnulus
        apply Finset.filter_false_of_mem
        intro k hk
        rintro ⟨hmin, _⟩
        have hkH : k ≤ H := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        have hmax := binomialCenterDistance_le_half_add_one hkH
        exact hdBound (hmin.trans hmax)
      rw [hempty]
      simp
      positivity

end

end FixedTotal

end CollatzEndpointTransport
