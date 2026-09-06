/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/
import CollatzEndpointTransport.Linear.CentralRenyiReverse
import CollatzEndpointTransport.Linear.FixedSizeSeparatorMoment

/-!
# Fixed-Size Separator Reverse Bound

This module inserts the exact fixed-size separator moment into the
reverse-spend expansion.  Unlike the Bernoulli comparison used by the original
formalization, the resulting bound has no population-size conditioning factor.
-/

namespace CollatzEndpointTransport

namespace FixedTotal

open Nat Finset
open scoped Real

noncomputable section

/-- The contribution at one terminal spend, summed over every nonterminal
terminal-block length. -/
def fixedReverseSpendSum
    (N s : ℕ) (theta : ℝ) (D : ℕ) : ℝ :=
  ∑ r ∈ Ico 1 s,
    ∑ d ∈ terminalPatternSet N s r D,
      (terminalFiber N s r d).card *
        realTerminalPatternTerm theta r d

/-- The exact fixed-size separator moment bounds one terminal-spend slice
without the population-size loss from Bernoulli conditioning. -/
theorem fixedReverseSpendSum_le_hypergeometric
    {N s D : ℕ} {theta : ℝ}
    (htheta : 0 < theta)
    (hN : 2 < N) (hs1 : 1 < s) (hsN : s < N)
    (hD0 : 0 < D) (hDN : D < N) :
    fixedReverseSpendSum N s theta D ≤
      ((N - 2).choose (s - 2) : ℝ) *
        (1 + (((s - 2 : ℕ) : ℝ) / (N - 2 : ℕ)) *
          ((3 : ℝ) ^ theta - 1)) ^ (D - 1) /
        (((2 : ℝ) ^ D) ^ theta) := by
  let H : ℕ → ℝ := fun j =>
    if _hjk : j ≤ s - 2 then
      ((D - 1).choose j : ℝ) *
        ((N - 2 - (D - 1)).choose (s - 2 - j) : ℝ) *
          ((3 : ℝ) ^ theta) ^ j
    else 0
  have ht0 : 0 ≤ (3 : ℝ) ^ theta - 1 := by
    linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 3) htheta.le]
  have hmoment :=
    hypergeometricChooseMoment_ambient_le
      (n := N - 2) (k := s - 2) (m := D - 1)
      (t := (3 : ℝ) ^ theta - 1)
      (by omega) (by omega) (by omega) ht0
  have hchoosePos : 0 < (((N - 2).choose (s - 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : s - 2 ≤ N - 2)
  have hambient :
      (∑ j ∈ range (N - 1), H j) ≤
        ((N - 2).choose (s - 2) : ℝ) *
          (1 + (((s - 2 : ℕ) : ℝ) / (N - 2 : ℕ)) *
            ((3 : ℝ) ^ theta - 1)) ^ (D - 1) := by
    have hraw := (div_le_iff₀ hchoosePos).mp hmoment
    simpa [H, show N - 2 + 1 = N - 1 by omega, mul_comm] using hraw
  have hsub : range (s - 1) ⊆ range (N - 1) :=
    Finset.range_subset_range.mpr (by omega)
  have hextend :
      (∑ j ∈ range (s - 1), H j) =
        ∑ j ∈ range (N - 1), H j := by
    apply Finset.sum_subset hsub
    intro j hj hnot
    have hsj : s - 2 < j := by
      have hnotlt : ¬j < s - 1 := by
        simpa only [Finset.mem_range] using hnot
      omega
    simp [H, Nat.not_le.mpr hsj]
  have hslice :
      fixedReverseSpendSum N s theta D ≤
        (∑ j ∈ range (s - 1), H j) /
          (((2 : ℝ) ^ D) ^ theta) := by
    unfold fixedReverseSpendSum
    rw [Finset.sum_Ico_eq_sum_range]
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply sum_le_sum
    intro j hj
    have hjBound : j ≤ s - 2 := by
      exact Nat.le_pred_of_lt (Finset.mem_range.mp hj)
    have hraw := terminalSpendSlice_le
      (N := N) (s := s) (r := 1 + j) (D := D) theta
      (by omega) (by omega)
    calc
      (∑ d ∈ terminalPatternSet N s (1 + j) D,
          (terminalFiber N s (1 + j) d).card *
            realTerminalPatternTerm theta (1 + j) d) ≤
          ((D - 1).choose ((1 + j) - 1) : ℝ) *
            ((N - D - 1).choose (s - (1 + j) - 1) : ℝ) *
              realTerminalSpendTerm theta (1 + j) D := hraw
      _ = H j / (((2 : ℝ) ^ D) ^ theta) := by
        have hindexOne : 1 + j - 1 = j := by omega
        have hindexTwo : N - D - 1 = N - 2 - (D - 1) := by omega
        have hindexThree : s - (1 + j) - 1 = s - 2 - j := by omega
        simp only [H, dif_pos hjBound, realTerminalSpendTerm]
        rw [hindexOne, hindexTwo, hindexThree]
        ring
  rw [hextend] at hslice
  exact hslice.trans
    (div_le_div_of_nonneg_right hambient (by positivity))

/-- Removing one forced separator leaves exactly the one-point separator
probability. -/
theorem choose_two_sub_div_fixedSet_eq_separator
    {N s : ℕ} (hN : 2 < N) (hs1 : 1 < s) (hsN : s < N) :
    (((N - 2).choose (s - 2) : ℕ) : ℝ) /
        ((fixedSet N s).card : ℝ) =
      centralSeparatorProportion N s := by
  have hidentityNat :
      (N - 1) * (N - 2).choose (s - 2) =
        (N - 1).choose (s - 1) * (s - 1) := by
    simpa [show N - 2 + 1 = N - 1 by omega,
      show s - 2 + 1 = s - 1 by omega] using
      (Nat.add_one_mul_choose_eq (N - 2) (s - 2))
  have hidentity :
      (((N - 1 : ℕ) : ℝ)) * ((N - 2).choose (s - 2) : ℝ) =
        ((N - 1).choose (s - 1) : ℝ) * (((s - 1 : ℕ) : ℝ)) := by
    exact_mod_cast hidentityNat
  have hchooseTotal :
      0 < (((N - 1).choose (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : s - 1 ≤ N - 1)
  have hNm1 : 0 < (((N - 1 : ℕ) : ℝ)) := by
    exact_mod_cast Nat.sub_pos_of_lt (by omega : 1 < N)
  rw [card_fixedSet N s (by omega) (by omega)]
  unfold centralSeparatorProportion
  apply (div_eq_div_iff (ne_of_gt hchooseTotal) (ne_of_gt hNm1)).2
  nlinarith [hidentity]

/-- The conditional separator density after one forced separator does not
exceed the original separator density. -/
theorem conditionalSeparatorProportion_le
    {N s : ℕ} (hN : 2 < N) (hs1 : 1 < s) (hsN : s < N) :
    (((s - 2 : ℕ) : ℝ) / (N - 2 : ℕ)) ≤
      centralSeparatorProportion N s := by
  unfold centralSeparatorProportion
  rw [Nat.cast_sub (by omega : 2 ≤ s), Nat.cast_sub (by omega : 2 ≤ N),
    Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (by omega : 1 ≤ N)]
  norm_num
  have hNR : (2 : ℝ) < N := by exact_mod_cast hN
  have hdenSmall : 0 < (N : ℝ) - 2 := by linarith
  have hdenLarge : 0 < (N : ℝ) - 1 := by linarith
  apply (div_le_div_iff₀ hdenSmall hdenLarge).2
  have hsNR : (s : ℝ) ≤ N := by exact_mod_cast hsN.le
  nlinarith

/-- Fixed-spend estimate in terms of the original separator density. -/
theorem fixedReverseSpendSum_div_card_le_fixedSize
    {N s D : ℕ} {theta : ℝ}
    (htheta : 0 < theta)
    (hN : 2 < N) (hs1 : 1 < s) (hsN : s < N)
    (hD0 : 0 < D) (hDN : D < N) :
    fixedReverseSpendSum N s theta D /
        ((fixedSet N s).card : ℝ) ≤
      centralSeparatorProportion N s *
        (1 + centralSeparatorProportion N s *
          ((3 : ℝ) ^ theta - 1)) ^ (D - 1) /
        (((2 : ℝ) ^ D) ^ theta) := by
  have hcard : 0 < ((fixedSet N s).card : ℝ) := by
    rw [card_fixedSet N s (by omega) (by omega)]
    exact_mod_cast Nat.choose_pos (by omega : s - 1 ≤ N - 1)
  have hbase := fixedReverseSpendSum_le_hypergeometric
    htheta hN hs1 hsN hD0 hDN
  have ht0 : 0 ≤ (3 : ℝ) ^ theta - 1 := by
    linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 3) htheta.le]
  have hpi0 : 0 ≤ centralSeparatorProportion N s := by
    unfold centralSeparatorProportion
    positivity
  have hconditional := conditionalSeparatorProportion_le hN hs1 hsN
  have hinside :
      1 + (((s - 2 : ℕ) : ℝ) / (N - 2 : ℕ)) *
          ((3 : ℝ) ^ theta - 1) ≤
        1 + centralSeparatorProportion N s *
          ((3 : ℝ) ^ theta - 1) := by
    simpa [add_comm] using
      (add_le_add_left
        (mul_le_mul_of_nonneg_right hconditional ht0) 1)
  have hpow :
      (1 + (((s - 2 : ℕ) : ℝ) / (N - 2 : ℕ)) *
          ((3 : ℝ) ^ theta - 1)) ^ (D - 1) ≤
        (1 + centralSeparatorProportion N s *
          ((3 : ℝ) ^ theta - 1)) ^ (D - 1) :=
    pow_le_pow_left₀ (by positivity) hinside (D - 1)
  have hratio :=
    choose_two_sub_div_fixedSet_eq_separator hN hs1 hsN
  calc
    fixedReverseSpendSum N s theta D /
          ((fixedSet N s).card : ℝ) ≤
        (((N - 2).choose (s - 2) : ℕ) : ℝ) *
          (1 + (((s - 2 : ℕ) : ℝ) / (N - 2 : ℕ)) *
            ((3 : ℝ) ^ theta - 1)) ^ (D - 1) /
          (((2 : ℝ) ^ D) ^ theta) /
          ((fixedSet N s).card : ℝ) := by
      exact div_le_div_of_nonneg_right hbase hcard.le
    _ = centralSeparatorProportion N s *
          (1 + (((s - 2 : ℕ) : ℝ) / (N - 2 : ℕ)) *
            ((3 : ℝ) ^ theta - 1)) ^ (D - 1) /
          (((2 : ℝ) ^ D) ^ theta) := by
      rw [← hratio]
      ring
    _ ≤ centralSeparatorProportion N s *
          (1 + centralSeparatorProportion N s *
            ((3 : ℝ) ^ theta - 1)) ^ (D - 1) /
          (((2 : ℝ) ^ D) ^ theta) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hpi0) (by positivity)

/-- Geometric ratio produced by the exact fixed-size separator moment. -/
def fixedSizeReverseRatio (theta pi : ℝ) : ℝ :=
  (1 + pi * ((3 : ℝ) ^ theta - 1)) / (2 : ℝ) ^ theta

theorem fixedSizeReverseRatio_nonneg
    {theta pi : ℝ} (htheta : 0 < theta) (hpi : 0 ≤ pi) :
    0 ≤ fixedSizeReverseRatio theta pi := by
  unfold fixedSizeReverseRatio
  have hthree : 0 ≤ (3 : ℝ) ^ theta - 1 := by
    linarith [one_lt_three_rpow htheta]
  exact div_nonneg (by positivity) (by positivity)

/-- The fixed-size ratio is subcritical on the same sharp central window. -/
theorem fixedSizeReverseRatio_lt_one
    {theta pi : ℝ} (htheta : 0 < theta)
    (hpiAlpha : pi < centralRenyiAlpha theta) :
    fixedSizeReverseRatio theta pi < 1 := by
  have hden : 0 < (3 : ℝ) ^ theta - 1 :=
    centralRenyiAlpha_den_pos htheta
  have hscaled :
      pi * ((3 : ℝ) ^ theta - 1) < (2 : ℝ) ^ theta - 1 := by
    unfold centralRenyiAlpha at hpiAlpha
    simpa [mul_comm] using (lt_div_iff₀ hden).mp hpiAlpha
  unfold fixedSizeReverseRatio
  rw [div_lt_one (by positivity : 0 < (2 : ℝ) ^ theta)]
  linarith

/-- Reordering first by terminal-block length and then by terminal spend. -/
theorem fixedReverseNonterminalSum_eq_sum_spend
    (N s : ℕ) (theta : ℝ) :
    fixedReverseNonterminalSum N s theta =
      ∑ D ∈ range (N + 1), fixedReverseSpendSum N s theta D := by
  unfold fixedReverseNonterminalSum fixedReverseSpendSum
  calc
    (∑ r ∈ Ico 1 s, fixedReverseTermSum N s theta r) =
        ∑ r ∈ Ico 1 s,
          ∑ D ∈ range (N + 1),
            ∑ d ∈ terminalPatternSet N s r D,
              (terminalFiber N s r d).card *
                realTerminalPatternTerm theta r d := by
      apply sum_congr rfl
      intro r hr
      exact fixedReverseTermSum_eq_spend N s theta r
    _ = ∑ D ∈ range (N + 1),
          ∑ r ∈ Ico 1 s,
            ∑ d ∈ terminalPatternSet N s r D,
              (terminalFiber N s r d).card *
                realTerminalPatternTerm theta r d := by
      rw [Finset.sum_comm]

theorem fixedReverseSpendSum_zero
    {N s : ℕ} {theta : ℝ} :
    fixedReverseSpendSum N s theta 0 = 0 := by
  unfold fixedReverseSpendSum
  apply sum_eq_zero
  intro r hr
  have hrData := mem_Ico.mp hr
  have hempty := terminalPatternSet_eq_empty_of_spend_lt
    (N := N) hrData.2.le (by omega : 0 < r)
  rw [hempty]
  simp

theorem fixedReverseSpendSum_total
    {N s : ℕ} {theta : ℝ} :
    fixedReverseSpendSum N s theta N = 0 := by
  unfold fixedReverseSpendSum
  apply sum_eq_zero
  intro r hr
  have hrData := mem_Ico.mp hr
  have hempty : terminalPatternSet N s r N = ∅ := by
    by_contra hne
    obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hlt := terminalPatternSet_spend_lt hrData.2 hd
    omega
  rw [hempty]
  simp

/-- The complete nonterminal reverse-spend average with no
population-size conditioning loss. -/
theorem fixedReverseNonterminalSum_div_card_le_fixedSize
    {N s : ℕ} {theta : ℝ}
    (htheta : 0 < theta)
    (hN : 2 < N) (hs1 : 1 < s) (hsN : s < N)
    (hpiAlpha :
      centralSeparatorProportion N s < centralRenyiAlpha theta) :
    fixedReverseNonterminalSum N s theta /
        ((fixedSet N s).card : ℝ) ≤
      centralSeparatorProportion N s /
        ((2 : ℝ) ^ theta - 1 -
          centralSeparatorProportion N s * ((3 : ℝ) ^ theta - 1)) := by
  let pi := centralSeparatorProportion N s
  let Q := fixedSizeReverseRatio theta pi
  have hpi0 : 0 < pi := by
    dsimp [pi, centralSeparatorProportion]
    exact div_pos
      (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hs1))
      (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (by omega : 1 < N)))
  have hQ0 : 0 ≤ Q := fixedSizeReverseRatio_nonneg htheta hpi0.le
  have hQ1 : Q < 1 := fixedSizeReverseRatio_lt_one htheta hpiAlpha
  have hsummable : Summable fun j : ℕ =>
      pi / (2 : ℝ) ^ theta * Q ^ j :=
    (summable_geometric_of_lt_one hQ0 hQ1).mul_left
      (pi / (2 : ℝ) ^ theta)
  rw [fixedReverseNonterminalSum_eq_sum_spend,
    div_eq_mul_inv, Finset.sum_mul]
  calc
    (∑ D ∈ range (N + 1),
        fixedReverseSpendSum N s theta D /
          ((fixedSet N s).card : ℝ)) ≤
        ∑ D ∈ range (N + 1),
          if 0 < D ∧ D < N then
            pi * (1 + pi * ((3 : ℝ) ^ theta - 1)) ^ (D - 1) /
              (((2 : ℝ) ^ D) ^ theta)
          else 0 := by
      apply sum_le_sum
      intro D hD
      by_cases hvalid : 0 < D ∧ D < N
      · rw [if_pos hvalid]
        simpa [pi] using
          fixedReverseSpendSum_div_card_le_fixedSize
            htheta hN hs1 hsN hvalid.1 hvalid.2
      · rw [if_neg hvalid]
        have hDle : D ≤ N := Nat.le_of_lt_succ (mem_range.mp hD)
        rcases not_and_or.mp hvalid with hD0 | hDN
        · have hDz : D = 0 := Nat.eq_zero_of_not_pos hD0
          subst D
          simp [fixedReverseSpendSum_zero (theta := theta) (N := N)]
        · have hDeq : D = N := by omega
          subst D
          simp [fixedReverseSpendSum_total (theta := theta)]
    _ = ∑ D ∈ Ico 1 N,
          pi * (1 + pi * ((3 : ℝ) ^ theta - 1)) ^ (D - 1) /
            (((2 : ℝ) ^ D) ^ theta) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext D
        simp only [mem_filter, mem_range, mem_Ico]
        omega
      · intro D hD
        rfl
    _ = ∑ j ∈ range (N - 1),
          pi / (2 : ℝ) ^ theta * Q ^ j := by
      rw [Finset.sum_Ico_eq_sum_range]
      apply sum_congr rfl
      intro j hj
      have htwo : 0 < (2 : ℝ) ^ theta := by positivity
      rw [natPow_rpow_eq_rpow_natPow (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [Q, fixedSizeReverseRatio]
      rw [show 1 + j - 1 = j by omega, show 1 + j = j + 1 by omega,
        pow_succ, div_pow]
      field_simp [ne_of_gt htwo]
    _ ≤ ∑' j : ℕ, pi / (2 : ℝ) ^ theta * Q ^ j := by
      exact hsummable.sum_le_tsum (range (N - 1))
        (fun j _ => by positivity)
    _ = pi /
        ((2 : ℝ) ^ theta - 1 - pi * ((3 : ℝ) ^ theta - 1)) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hQ0 hQ1]
      have htwo : 0 < (2 : ℝ) ^ theta := by positivity
      have hden : 0 < (2 : ℝ) ^ theta - 1 -
          pi * ((3 : ℝ) ^ theta - 1) := by
        have hscaled :
            pi * ((3 : ℝ) ^ theta - 1) < (2 : ℝ) ^ theta - 1 := by
          have hgap := centralRenyiAlpha_den_pos htheta
          unfold centralRenyiAlpha at hpiAlpha
          simpa [mul_comm] using (lt_div_iff₀ hgap).mp hpiAlpha
        linarith
      dsimp [Q, fixedSizeReverseRatio]
      rw [show
        1 - (1 + pi * ((3 : ℝ) ^ theta - 1)) / (2 : ℝ) ^ theta =
          ((2 : ℝ) ^ theta - 1 -
            pi * ((3 : ℝ) ^ theta - 1)) / (2 : ℝ) ^ theta by
        field_simp [ne_of_gt htwo]
        ring]
      rw [inv_div]
      field_simp [ne_of_gt htwo, ne_of_gt hden]
    _ = centralSeparatorProportion N s /
        ((2 : ℝ) ^ theta - 1 -
          centralSeparatorProportion N s * ((3 : ℝ) ^ theta - 1)) := by
      rfl

end

end FixedTotal

end CollatzEndpointTransport
