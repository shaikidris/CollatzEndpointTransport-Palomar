/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/
import CollatzEndpointTransport.Linear.CentralRenyiCore
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Fixed-Size Separator Moment

Combinatorial estimates for a uniformly chosen subset of prescribed size.
They replace the Bernoulli-conditioning comparison in the fixed-total
composition argument and therefore avoid its extra factor of the population
size.
-/

namespace CollatzEndpointTransport

namespace FixedTotal

open Nat Finset
open scoped Real

noncomputable section

variable {α : Type*} [DecidableEq α]

/-- A falling-factorial ratio for sampling without replacement is bounded by
the corresponding power for independent sampling. -/
theorem descFactorial_div_descFactorial_le_pow_div
    {n k j : ℕ} (hn : 0 < n) (hkn : k ≤ n) (hjk : j ≤ k) :
    ((k.descFactorial j : ℕ) : ℝ) /
        ((n.descFactorial j : ℕ) : ℝ) ≤
      ((k : ℝ) / n) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hjk' : j < k := Nat.lt_of_succ_le hjk
      have hjn' : j < n := hjk'.trans_le hkn
      have hjnR : (j : ℝ) < n := by exact_mod_cast hjn'
      have hnj : 0 < (n : ℝ) - j := by linarith
      have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
      have hfactor :
          ((k - j : ℕ) : ℝ) / (n - j : ℕ) ≤
            (k : ℝ) / n := by
        rw [Nat.cast_sub (Nat.le_of_lt hjk'),
          Nat.cast_sub (Nat.le_of_lt hjn')]
        apply (div_le_div_iff₀ hnj hn0).2
        have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
        have hjmul : (j : ℝ) * k ≤ (j : ℝ) * n :=
          mul_le_mul_of_nonneg_left hknR (Nat.cast_nonneg j)
        calc
          ((k : ℝ) - j) * n = k * n - j * n := by ring
          _ ≤ k * n - j * k := sub_le_sub_left hjmul (k * n)
          _ = k * (n - j) := by ring
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul,
        Nat.cast_mul, pow_succ]
      rw [mul_div_mul_comm]
      simpa [mul_comm] using
        (mul_le_mul hfactor (ih (Nat.le_of_lt hjk'))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (by positivity))

/-- The probability that a uniform subset of size k in a set of size n
contains j prescribed points is at most the corresponding independent
probability. -/
theorem choose_sub_div_choose_le_pow_div
    {n k j : ℕ} (hn : 0 < n) (hkn : k ≤ n) (hjk : j ≤ k) :
    (((n - j).choose (k - j) : ℕ) : ℝ) / (n.choose k : ℕ) ≤
      ((k : ℝ) / n) ^ j := by
  have hjn : j ≤ n := hjk.trans hkn
  have hchooseNK : (n.choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hkn).ne'
  have hchooseNJ : (n.choose j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hjn).ne'
  have hfactorial : (j.factorial : ℝ) ≠ 0 := by positivity
  have hchoose :
      (n.choose k : ℝ) * (k.choose j : ℝ) =
        (n.choose j : ℝ) * ((n - j).choose (k - j) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := n) (k := k) hjk
  have hratioChoose :
      (((n - j).choose (k - j) : ℕ) : ℝ) / (n.choose k : ℕ) =
        (k.choose j : ℝ) / (n.choose j : ℝ) := by
    apply (div_eq_div_iff hchooseNK hchooseNJ).2
    simpa [mul_comm] using hchoose.symm
  have hkDesc :
      (k.descFactorial j : ℝ) = (j.factorial : ℝ) * (k.choose j : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k j
  have hnDesc :
      (n.descFactorial j : ℝ) = (j.factorial : ℝ) * (n.choose j : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n j
  rw [hratioChoose]
  calc
    (k.choose j : ℝ) / (n.choose j : ℝ) =
        (k.descFactorial j : ℝ) / (n.descFactorial j : ℝ) := by
      rw [hkDesc, hnDesc]
      field_simp
    _ ≤ ((k : ℝ) / n) ^ j :=
      descFactorial_div_descFactorial_le_pow_div hn hkn hjk

/-- The factorial-moment expansion for a fixed-size sample is bounded by
the binomial moment with the same one-point marginal. -/
theorem fixedSizeFactorialMoment_le_binomial
    {n k m : ℕ} {t : ℝ}
    (hn : 0 < n) (hkn : k ≤ n) (ht : 0 ≤ t) :
    (∑ j ∈ range (m + 1),
        if hjk : j ≤ k then
          (m.choose j : ℝ) *
            (((n - j).choose (k - j) : ℕ) : ℝ) /
              (n.choose k : ℕ) * t ^ j
        else 0) ≤
      (1 + ((k : ℝ) / n) * t) ^ m := by
  have hp : 0 ≤ (k : ℝ) / n := by positivity
  have hsum :
      (1 + ((k : ℝ) / n) * t) ^ m =
        ∑ j ∈ range (m + 1),
          (((k : ℝ) / n) * t) ^ j *
            1 ^ (m - j) * (m.choose j : ℝ) := by
    simpa [add_comm] using
      (add_pow (((k : ℝ) / n) * t) 1 m)
  rw [hsum]
  apply sum_le_sum
  intro j hj
  split_ifs with hjk
  · have hratio :=
      choose_sub_div_choose_le_pow_div hn hkn hjk
    calc
      (m.choose j : ℝ) *
            (((n - j).choose (k - j) : ℕ) : ℝ) /
              (n.choose k : ℕ) * t ^ j =
          (m.choose j : ℝ) *
            ((((n - j).choose (k - j) : ℕ) : ℝ) /
              (n.choose k : ℕ)) * t ^ j := by ring
      _ ≤ (m.choose j : ℝ) * (((k : ℝ) / n) ^ j) * t ^ j := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _))
          (pow_nonneg ht j)
      _ = ((((k : ℝ) / n) * t) ^ j) *
            1 ^ (m - j) * (m.choose j : ℝ) := by
        rw [mul_pow]
        simp
        ring
  · positivity

/-- Summing a weight depending only on subset cardinality gives the ordinary
binomial expansion. -/
theorem sum_powerset_pow_card (U : Finset α) (t : ℝ) :
    ∑ J ∈ U.powerset, t ^ J.card = (1 + t) ^ U.card := by
  rw [Finset.sum_powerset_apply_card]
  simpa [nsmul_eq_mul, mul_comm, add_comm] using
    (add_pow t 1 U.card).symm

/-- Exact factorial-moment expansion for the number of selected marked
positions. -/
theorem subsetMomentExpansion
    (U S : Finset α) (t : ℝ) :
    (1 + t) ^ (U ∩ S).card =
      ∑ J ∈ U.powerset, if J ⊆ S then t ^ J.card else 0 := by
  classical
  rw [← sum_powerset_pow_card (U ∩ S) t]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext J
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro h
      exact ⟨fun x hx => (Finset.mem_inter.mp (h hx)).1,
        fun x hx => (Finset.mem_inter.mp (h hx)).2⟩
    · rintro ⟨hJU, hJS⟩
      exact fun x hx => Finset.mem_inter.mpr ⟨hJU hx, hJS hx⟩
  · intro J hJ
    rfl

/-- Moment domination for sampling a fixed-size subset. The marked-count
moment is no larger than for independent selectors with the same one-point
marginal. -/
theorem average_fixedSize_subsetMoment_le
    (V U : Finset α) {k : ℕ} {t : ℝ}
    (hUV : U ⊆ V) (hkV : k ≤ V.card) (hV : V.Nonempty)
    (ht : 0 ≤ t) :
    (∑ S ∈ V.powersetCard k, (1 + t) ^ (U ∩ S).card) /
        (V.card.choose k : ℝ) ≤
      (1 + ((k : ℝ) / V.card) * t) ^ U.card := by
  classical
  let Ω := V.powersetCard k
  have hVcard : 0 < V.card := Finset.card_pos.mpr hV
  have hden : 0 < (V.card.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkV
  have hsum :
      (∑ S ∈ Ω, (1 + t) ^ (U ∩ S).card) =
        ∑ J ∈ U.powerset,
          ((Ω.filter (J ⊆ ·)).card : ℝ) * t ^ J.card := by
    calc
      (∑ S ∈ Ω, (1 + t) ^ (U ∩ S).card) =
          ∑ S ∈ Ω,
            ∑ J ∈ U.powerset, if J ⊆ S then t ^ J.card else 0 := by
        apply sum_congr rfl
        intro S hS
        exact subsetMomentExpansion U S t
      _ = ∑ J ∈ U.powerset,
          ∑ S ∈ Ω, if J ⊆ S then t ^ J.card else 0 := by
        rw [sum_comm]
      _ = ∑ J ∈ U.powerset,
          ((Ω.filter (J ⊆ ·)).card : ℝ) * t ^ J.card := by
        apply sum_congr rfl
        intro J hJ
        rw [← Finset.sum_filter]
        simp
  rw [hsum, div_eq_mul_inv, Finset.sum_mul]
  calc
    (∑ J ∈ U.powerset,
        (((Ω.filter (J ⊆ ·)).card : ℝ) * t ^ J.card) *
          (V.card.choose k : ℝ)⁻¹) ≤
        ∑ J ∈ U.powerset,
          (((k : ℝ) / V.card) * t) ^ J.card := by
      apply sum_le_sum
      intro J hJ
      have hJU : J ⊆ U := Finset.mem_powerset.mp hJ
      have hJV : J ⊆ V := hJU.trans hUV
      by_cases hJk : J.card ≤ k
      · rw [show (Ω.filter (J ⊆ ·)).card =
            (V.card - J.card).choose (k - J.card) by
          exact Finset.card_filter_powersetCard_subset J V k hJV hJk]
        have hratio :=
          choose_sub_div_choose_le_pow_div hVcard hkV hJk
        calc
          ((((V.card - J.card).choose (k - J.card) : ℕ) : ℝ) *
                t ^ J.card) * (V.card.choose k : ℝ)⁻¹ =
            ((((V.card - J.card).choose (k - J.card) : ℕ) : ℝ) /
              (V.card.choose k : ℝ)) * t ^ J.card := by ring
          _ ≤ (((k : ℝ) / V.card) ^ J.card) * t ^ J.card :=
            mul_le_mul_of_nonneg_right hratio (pow_nonneg ht _)
          _ = (((k : ℝ) / V.card) * t) ^ J.card := by
            rw [mul_pow]
      · have hempty : Ω.filter (J ⊆ ·) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro S hSmem hJS
          have hScard : S.card = k :=
            (Finset.mem_powersetCard.mp hSmem).2
          exact hJk (by simpa [hScard] using Finset.card_le_card hJS)
        rw [hempty]
        simp
        positivity
    _ = (1 + ((k : ℝ) / V.card) * t) ^ U.card :=
      sum_powerset_pow_card U (((k : ℝ) / V.card) * t)

/-- Subsets of fixed size and fixed marked intersection split uniquely into
their marked and unmarked parts. -/
theorem card_filter_powersetCard_inter
    (V U : Finset α) {k j : ℕ}
    (hUV : U ⊆ V) (hjk : j ≤ k) :
    ((V.powersetCard k).filter fun S => (U ∩ S).card = j).card =
      U.card.choose j * (V.card - U.card).choose (k - j) := by
  classical
  let source :=
    (V.powersetCard k).filter fun S => (U ∩ S).card = j
  let target :=
    (U.powersetCard j).product ((V \ U).powersetCard (k - j))
  have hcard :
      source.card = target.card := by
    refine Finset.card_bij'
      (fun S _ => (U ∩ S, S \ U))
      (fun AB _ => AB.1 ∪ AB.2) ?_ ?_ ?_ ?_
    · intro S hS
      have hSmem := Finset.mem_filter.mp hS
      have hSV := (Finset.mem_powersetCard.mp hSmem.1).1
      have hScard := (Finset.mem_powersetCard.mp hSmem.1).2
      apply Finset.mem_product.mpr
      constructor
      · exact Finset.mem_powersetCard.mpr
          ⟨Finset.inter_subset_left, hSmem.2⟩
      · apply Finset.mem_powersetCard.mpr
        constructor
        · intro x hx
          have hx' := Finset.mem_sdiff.mp hx
          exact Finset.mem_sdiff.mpr ⟨hSV hx'.1, hx'.2⟩
        · have hsplit := Finset.card_sdiff_add_card_inter S U
          rw [hScard, show (S ∩ U).card = (U ∩ S).card by
            rw [Finset.inter_comm], hSmem.2] at hsplit
          exact eq_tsub_of_add_eq hsplit
    · intro AB hAB
      have hA := (Finset.mem_product.mp hAB).1
      have hB := (Finset.mem_product.mp hAB).2
      have hAU := (Finset.mem_powersetCard.mp hA).1
      have hAcard := (Finset.mem_powersetCard.mp hA).2
      have hBVdiff := (Finset.mem_powersetCard.mp hB).1
      have hBcard := (Finset.mem_powersetCard.mp hB).2
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_powersetCard.mpr
        constructor
        · exact Finset.union_subset (hAU.trans hUV)
            (hBVdiff.trans Finset.sdiff_subset)
        · have hdisj : Disjoint AB.1 AB.2 := by
            refine Finset.disjoint_left.mpr ?_
            intro x hxA hxB
            have hxU := hAU hxA
            have hxNotU := (Finset.mem_sdiff.mp (hBVdiff hxB)).2
            exact hxNotU hxU
          rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard,
            Nat.add_sub_of_le hjk]
      · have hinter : U ∩ (AB.1 ∪ AB.2) = AB.1 := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxU, hxA | hxB⟩
            · exact hxA
            · exact False.elim
                ((Finset.mem_sdiff.mp (hBVdiff hxB)).2 hxU)
          · intro hxA
            exact ⟨hAU hxA, Or.inl hxA⟩
        rw [hinter, hAcard]
    · intro S hS
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro (⟨hxU, hxS⟩ | ⟨hxS, hxNotU⟩) <;> exact hxS
      · intro hxS
        by_cases hxU : x ∈ U
        · exact Or.inl ⟨hxU, hxS⟩
        · exact Or.inr ⟨hxS, hxU⟩
    · intro AB hAB
      have hA := (Finset.mem_product.mp hAB).1
      have hB := (Finset.mem_product.mp hAB).2
      have hAU := (Finset.mem_powersetCard.mp hA).1
      have hBVdiff := (Finset.mem_powersetCard.mp hB).1
      apply Prod.ext
      · ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxU, hxA | hxB⟩
          · exact hxA
          · exact False.elim
              ((Finset.mem_sdiff.mp (hBVdiff hxB)).2 hxU)
        · intro hxA
          exact ⟨hAU hxA, Or.inl hxA⟩
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxA | hxB, hxNotU⟩
          · exact False.elim (hxNotU (hAU hxA))
          · exact hxB
        · intro hxB
          exact ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hBVdiff hxB)).2⟩
  calc
    ((V.powersetCard k).filter fun S => (U ∩ S).card = j).card =
        source.card := rfl
    _ = target.card := hcard
    _ = U.card.choose j * (V.card - U.card).choose (k - j) := by
      simp [target, Finset.card_sdiff_of_subset hUV]

/-- Numerical hypergeometric moment bound, obtained by grouping the generic
fixed-size subset moment according to the marked intersection size. -/
theorem fixedSizeHypergeometricMoment_le
    (V U : Finset α) {k : ℕ} {t : ℝ}
    (hUV : U ⊆ V) (hkV : k ≤ V.card) (hV : V.Nonempty)
    (ht : 0 ≤ t) :
    (∑ j ∈ range (U.card + 1),
        if hjk : j ≤ k then
          (U.card.choose j : ℝ) *
            ((V.card - U.card).choose (k - j) : ℝ) *
              (1 + t) ^ j
        else 0) / (V.card.choose k : ℝ) ≤
      (1 + ((k : ℝ) / V.card) * t) ^ U.card := by
  classical
  let Ω := V.powersetCard k
  have hmap :
      ∀ S ∈ Ω, (U ∩ S).card ∈ range (U.card + 1) := by
    intro S hS
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_left))
  have hpartition :
      (∑ j ∈ range (U.card + 1),
          ∑ S ∈ Ω with (U ∩ S).card = j,
            (1 + t) ^ (U ∩ S).card) =
        ∑ S ∈ Ω, (1 + t) ^ (U ∩ S).card := by
    simpa using
      (Finset.sum_fiberwise_of_maps_to
        (s := Ω) (t := range (U.card + 1))
        (g := fun S : Finset α => (U ∩ S).card)
        hmap (fun S => (1 + t) ^ (U ∩ S).card))
  have hgroup :
      (∑ j ∈ range (U.card + 1),
          if hjk : j ≤ k then
            (U.card.choose j : ℝ) *
              ((V.card - U.card).choose (k - j) : ℝ) *
                (1 + t) ^ j
          else 0) =
        ∑ S ∈ Ω, (1 + t) ^ (U ∩ S).card := by
    rw [← hpartition]
    apply sum_congr rfl
    intro j hj
    by_cases hjk : j ≤ k
    · rw [dif_pos hjk]
      have hcardNat :=
        card_filter_powersetCard_inter V U hUV hjk
      have hcardReal :
          (((V.powersetCard k).filter fun S =>
              (U ∩ S).card = j).card : ℝ) =
            (U.card.choose j : ℝ) *
              ((V.card - U.card).choose (k - j) : ℝ) := by
        exact_mod_cast hcardNat
      rw [← hcardReal]
      simp only [Ω]
      rw [show
          (∑ S ∈ V.powersetCard k with (U ∩ S).card = j,
              (1 + t) ^ (U ∩ S).card) =
            (((V.powersetCard k).filter fun S => (U ∩ S).card = j).card : ℝ) *
              (1 + t) ^ j by
        calc
          (∑ S ∈ V.powersetCard k with (U ∩ S).card = j,
              (1 + t) ^ (U ∩ S).card) =
              ∑ _S ∈
                (V.powersetCard k).filter (fun S => (U ∩ S).card = j),
                (1 + t) ^ j := by
                  apply Finset.sum_congr rfl
                  intro S hS
                  rw [(Finset.mem_filter.mp hS).2]
          _ = (((V.powersetCard k).filter fun S =>
                (U ∩ S).card = j).card : ℝ) * (1 + t) ^ j := by
                  simp]
    · rw [dif_neg hjk]
      have hempty :
          (V.powersetCard k).filter (fun S => (U ∩ S).card = j) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro S hS hEq
        have hScard := (Finset.mem_powersetCard.mp hS).2
        have hle : (U ∩ S).card ≤ S.card :=
          Finset.card_le_card Finset.inter_subset_right
        exact hjk (by simpa [hScard, hEq] using hle)
      rw [show
          (∑ S ∈ V.powersetCard k with (U ∩ S).card = j,
              (1 + t) ^ (U ∩ S).card) = 0 by
        rw [show
          (V.powersetCard k).filter (fun S => (U ∩ S).card = j) = ∅ from hempty]
        simp]
  rw [hgroup]
  exact average_fixedSize_subsetMoment_le V U hUV hkV hV ht

/-- Cardinal form of the fixed-size hypergeometric moment bound. -/
theorem hypergeometricChooseMoment_le
    {n k m : ℕ} {t : ℝ}
    (hmn : m ≤ n) (hkn : k ≤ n) (hn : 0 < n) (ht : 0 ≤ t) :
    (∑ j ∈ range (m + 1),
        if _hjk : j ≤ k then
          (m.choose j : ℝ) * ((n - m).choose (k - j) : ℝ) *
            (1 + t) ^ j
        else 0) / (n.choose k : ℝ) ≤
      (1 + ((k : ℝ) / n) * t) ^ m := by
  have hsubset : range m ⊆ range n :=
    Finset.range_subset_range.mpr hmn
  have hnonempty : (range n).Nonempty := by
    exact Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn)
  simpa using
    (fixedSizeHypergeometricMoment_le
      (V := range n) (U := range m) (k := k) (t := t)
      hsubset (by simpa using hkn) hnonempty ht)

/-- The same cardinal bound on the full ambient range; the additional terms
vanish because their marked-set binomial coefficient is zero. -/
theorem hypergeometricChooseMoment_ambient_le
    {n k m : ℕ} {t : ℝ}
    (hmn : m ≤ n) (hkn : k ≤ n) (hn : 0 < n) (ht : 0 ≤ t) :
    (∑ j ∈ range (n + 1),
        if _hjk : j ≤ k then
          (m.choose j : ℝ) * ((n - m).choose (k - j) : ℝ) *
            (1 + t) ^ j
        else 0) / (n.choose k : ℝ) ≤
      (1 + ((k : ℝ) / n) * t) ^ m := by
  let f : ℕ → ℝ := fun j =>
    if _hjk : j ≤ k then
      (m.choose j : ℝ) * ((n - m).choose (k - j) : ℝ) *
        (1 + t) ^ j
    else 0
  have hsubset : range (m + 1) ⊆ range (n + 1) :=
    Finset.range_subset_range.mpr (Nat.succ_le_succ hmn)
  have hsum :
      ∑ j ∈ range (m + 1), f j = ∑ j ∈ range (n + 1), f j := by
    apply Finset.sum_subset hsubset
    intro j hj hnot
    have hmj : m < j := by
      have hnotlt : ¬j < m + 1 := by
        simpa only [Finset.mem_range] using hnot
      omega
    simp [f, Nat.choose_eq_zero_of_lt hmj]
  rw [← hsum]
  exact hypergeometricChooseMoment_le hmn hkn hn ht

end

end FixedTotal

end CollatzEndpointTransport
