/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/
import CollatzEndpointTransport.Linear.FixedSizeCentralRenyiMoment
import CollatzEndpointTransport.Linear.FractionalBinomialMassBound

/-!
# Refined Central Fixed-Total Aggregate

The fixed-size separator moment has a constant levelwise prefactor.  Combining
it with the square-root fractional mass of the binomial level law gives the
central aggregate of order `N^(theta / 2)`.
-/

namespace CollatzEndpointTransport

namespace FixedTotal

open Nat Finset
open scoped Real

noncomputable section

set_option maxHeartbeats 400000

/-- The composition-length law is exactly the symmetric binomial law on
`N - 1` separators. -/
theorem fixedLengthProbability_eq_symmetricBinomialMass
    {N s : ℕ} (hN : 0 < N) (hs : 0 < s) :
    fixedLengthProbability N s =
      symmetricBinomialMass (N - 1) (s - 1) := by
  unfold fixedLengthProbability symmetricBinomialMass
  rw [card_fixedSet N s hN hs]

/-- The source weight used by the endpoint mixture is one half of the
composition-length probability. -/
theorem fixedSourceWeight_eq_half_fixedLengthProbability
    {N s : ℕ} (hN : 0 < N) :
    fixedSourceWeight N s = fixedLengthProbability N s / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  unfold fixedSourceWeight fixedLengthProbability
  simp only [Nat.succ_sub_one, pow_succ]
  ring

/-- Fractional masses of all possible composition lengths have square-root
order. -/
theorem sum_fixedLengthProbability_rpow_le
    {N : ℕ} {theta : ℝ}
    (hN : 1 < N) (htheta0 : 0 < theta) (htheta1 : theta < 1) :
    (∑ s ∈ Finset.Icc 1 N,
        (fixedLengthProbability N s) ^ (1 - theta)) ≤
      fractionalBinomialMassConstant theta *
        (N : ℝ) ^ (theta / 2) := by
  have hbinomial := sum_fractional_symmetricBinomialMass_le
    (H := N - 1) (by omega : 0 < N - 1) htheta0 htheta1
  have hbinomial' :
      (∑ k ∈ Finset.range N,
          (symmetricBinomialMass (N - 1) k) ^ (1 - theta)) ≤
        fractionalBinomialMassConstant theta *
          (N : ℝ) ^ (theta / 2) := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ N),
      Nat.cast_sub (by omega : 1 ≤ N)] using hbinomial
  have hreindex :
      (∑ s ∈ Finset.Icc 1 N,
          (symmetricBinomialMass (N - 1) (s - 1)) ^ (1 - theta)) =
        ∑ k ∈ Finset.range N,
          (symmetricBinomialMass (N - 1) k) ^ (1 - theta) := by
    rw [← Finset.Ico_add_one_right_eq_Icc]
    rw [Finset.sum_Ico_eq_sum_range]
    simp
  calc
    (∑ s ∈ Finset.Icc 1 N,
        (fixedLengthProbability N s) ^ (1 - theta)) =
        ∑ s ∈ Finset.Icc 1 N,
          (symmetricBinomialMass (N - 1) (s - 1)) ^ (1 - theta) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [fixedLengthProbability_eq_symmetricBinomialMass
        (by omega) (Finset.mem_Icc.mp hs).1]
    _ = ∑ k ∈ Finset.range N,
          (symmetricBinomialMass (N - 1) k) ^ (1 - theta) := hreindex
    _ ≤ fractionalBinomialMassConstant theta *
          (N : ℝ) ^ (theta / 2) := hbinomial'

/-- The fractional source weights on the central length window have the same
square-root bound. -/
theorem sum_fixedSourceWeight_rpow_central_le
    {N : ℕ} {theta eta : ℝ}
    (hN : 1 < N) (htheta0 : 0 < theta) (htheta1 : theta < 1) :
    (∑ s ∈ centralLengthSet N eta,
        (fixedSourceWeight N s) ^ (1 - theta)) ≤
      fractionalBinomialMassConstant theta *
        (N : ℝ) ^ (theta / 2) := by
  classical
  have hsub : centralLengthSet N eta ⊆ Finset.Icc 1 N := by
    intro s hs
    exact (Finset.mem_filter.mp hs).1
  have hrestrict :
      (∑ s ∈ centralLengthSet N eta,
          (fixedSourceWeight N s) ^ (1 - theta)) ≤
        ∑ s ∈ Finset.Icc 1 N,
          (fixedSourceWeight N s) ^ (1 - theta) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun s hs hnot => Real.rpow_nonneg (fixedSourceWeight_nonneg N s) _)
  have hpoint : ∀ s ∈ Finset.Icc 1 N,
      (fixedSourceWeight N s) ^ (1 - theta) ≤
        (fixedLengthProbability N s) ^ (1 - theta) := by
    intro s hs
    have hprob0 : 0 ≤ fixedLengthProbability N s := by
      unfold fixedLengthProbability
      positivity
    have hhalf := fixedSourceWeight_eq_half_fixedLengthProbability
      (N := N) (s := s) (by omega : 0 < N)
    have hweightLe : fixedSourceWeight N s ≤ fixedLengthProbability N s := by
      rw [hhalf]
      linarith
    exact Real.rpow_le_rpow (fixedSourceWeight_nonneg N s)
      hweightLe (by linarith)
  calc
    (∑ s ∈ centralLengthSet N eta,
        (fixedSourceWeight N s) ^ (1 - theta)) ≤
        ∑ s ∈ Finset.Icc 1 N,
          (fixedSourceWeight N s) ^ (1 - theta) := hrestrict
    _ ≤ ∑ s ∈ Finset.Icc 1 N,
          (fixedLengthProbability N s) ^ (1 - theta) :=
      Finset.sum_le_sum hpoint
    _ ≤ fractionalBinomialMassConstant theta *
          (N : ℝ) ^ (theta / 2) :=
      sum_fixedLengthProbability_rpow_le hN htheta0 htheta1

/-- Refined central aggregate with the manuscript's `N^(theta / 2)` scale. -/
theorem central_fixed_total_aggregate_le_fixedSize
    {N : ℕ} {theta eta : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (hN : 2 < N)
    (hsizePi :
      2 * eta ≤ centralRenyiGap theta eta * ((N : ℝ) - 1))
    (hsizeDrift :
      (1 / 2 : ℝ) ≤
        (Real.log 2 / Real.log 3 - (1 / 2 + eta)) * N)
    (hinterior :
      ∀ s ∈ centralLengthSet N eta, 1 < s ∧ s < N) :
    (∑ s ∈ centralLengthSet N eta,
        fixedSourceWeight N s * fixedRenyiMoment N s theta) ≤
      (fixedSizeCentralMomentConstant theta eta *
          fractionalBinomialMassConstant theta) *
        (N : ℝ) ^ (theta / 2) := by
  classical
  let K := fixedSizeCentralMomentConstant theta eta
  have hK0 : 0 ≤ K :=
    (fixedSizeCentralMomentConstant_pos htheta0 htheta1 heta0 heta1).le
  have hlevel : ∀ s ∈ centralLengthSet N eta,
      fixedSourceWeight N s * fixedRenyiMoment N s theta ≤
        K * (fixedSourceWeight N s) ^ (1 - theta) := by
    intro s hs
    have hsData := hinterior s hs
    have hcen := (Finset.mem_filter.mp hs).2
    exact fixedSourceWeight_mul_fixedRenyiMoment_le_fixedSize
      htheta0 htheta1 heta0 heta1 (by omega)
      hsData.1 hsData.2 hcen hsizePi hsizeDrift
  have hpowers := sum_fixedSourceWeight_rpow_central_le
    (N := N) (theta := theta) (eta := eta) (by omega) htheta0 htheta1
  calc
    (∑ s ∈ centralLengthSet N eta,
        fixedSourceWeight N s * fixedRenyiMoment N s theta) ≤
        ∑ s ∈ centralLengthSet N eta,
          K * (fixedSourceWeight N s) ^ (1 - theta) :=
      Finset.sum_le_sum hlevel
    _ = K * ∑ s ∈ centralLengthSet N eta,
          (fixedSourceWeight N s) ^ (1 - theta) := by
      rw [Finset.mul_sum]
    _ ≤ K * (fractionalBinomialMassConstant theta *
          (N : ℝ) ^ (theta / 2)) :=
      mul_le_mul_of_nonneg_left hpowers hK0
    _ = (fixedSizeCentralMomentConstant theta eta *
          fractionalBinomialMassConstant theta) *
        (N : ℝ) ^ (theta / 2) := by
      dsimp [K]
      ring

end

end FixedTotal

end CollatzEndpointTransport
