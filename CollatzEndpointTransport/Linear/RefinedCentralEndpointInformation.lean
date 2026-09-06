/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/
import CollatzEndpointTransport.Linear.RefinedCentralAggregate
import CollatzEndpointTransport.Linear.SharpCentralRenyiPullback

/-!
# Refined Central Endpoint Information

This module transports the square-root fixed-total aggregate through the
first-odd-position cohort decomposition.  The resulting endpoint information
has polynomial scale `(M + 1)^(theta / 2)`.
-/

namespace CollatzEndpointTransport

namespace FixedTotal

open Nat Finset
open scoped Real

noncomputable section

set_option maxHeartbeats 600000

/-- The shell-admissible fixed-total levels inherit the refined aggregate. -/
theorem shell_admissible_fixed_total_aggregate_le_fixedSize
    {M N : ℕ} {theta eta : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (hN : 0 < N) :
    (∑ s ∈ shellAdmissibleLengthSet M N theta eta,
        fixedSourceWeight N s * fixedRenyiMoment N s theta) ≤
      (fixedSizeCentralMomentConstant theta eta *
          fractionalBinomialMassConstant theta) *
        (N : ℝ) ^ (theta / 2) := by
  classical
  let U := shellAdmissibleLengthSet M N theta eta
  let K := fixedSizeCentralMomentConstant theta eta
  by_cases hU : U = ∅
  · simp [U, hU]
    exact mul_nonneg
      (mul_nonneg
        (fixedSizeCentralMomentConstant_pos htheta0 htheta1 heta0 heta1).le
        (fractionalBinomialMassConstant_pos htheta0 htheta1).le)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hUNonempty : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU
  obtain ⟨s0, hs0⟩ := hUNonempty
  have hadm0 : CentralRenyiAdmissible N s0 theta eta :=
    (Finset.mem_filter.mp hs0).2
  have hN2 : 2 < N := by
    unfold CentralRenyiAdmissible at hadm0
    omega
  have hK0 : 0 ≤ K :=
    (fixedSizeCentralMomentConstant_pos htheta0 htheta1 heta0 heta1).le
  have hlevel : ∀ s ∈ U,
      fixedSourceWeight N s * fixedRenyiMoment N s theta ≤
        K * (fixedSourceWeight N s) ^ (1 - theta) := by
    intro s hs
    have hadm : CentralRenyiAdmissible N s theta eta :=
      (Finset.mem_filter.mp hs).2
    exact fixedSourceWeight_mul_fixedRenyiMoment_le_fixedSize
      htheta0 htheta1 heta0 heta1 hN2
      hadm.2.1 hadm.2.2.1 hadm.2.2.2.1
      hadm.2.2.2.2.1 hadm.2.2.2.2.2
  have hsub : U ⊆ centralLengthSet N eta := by
    intro s hs
    have hadm : CentralRenyiAdmissible N s theta eta :=
      (Finset.mem_filter.mp hs).2
    rw [centralLengthSet, Finset.mem_filter]
    exact ⟨Finset.mem_Icc.mpr
      ⟨Nat.le_of_lt hadm.2.1, Nat.le_of_lt hadm.2.2.1⟩,
      hadm.2.2.2.1⟩
  have hpowersSubset :
      (∑ s ∈ U, (fixedSourceWeight N s) ^ (1 - theta)) ≤
        ∑ s ∈ centralLengthSet N eta,
          (fixedSourceWeight N s) ^ (1 - theta) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun s hs hnot => Real.rpow_nonneg (fixedSourceWeight_nonneg N s) _)
  have hpowersCentral := sum_fixedSourceWeight_rpow_central_le
    (N := N) (theta := theta) (eta := eta) (by omega) htheta0 htheta1
  have hpowers :
      (∑ s ∈ U, (fixedSourceWeight N s) ^ (1 - theta)) ≤
        fractionalBinomialMassConstant theta *
          (N : ℝ) ^ (theta / 2) :=
    hpowersSubset.trans hpowersCentral
  calc
    (∑ s ∈ shellAdmissibleLengthSet M N theta eta,
        fixedSourceWeight N s * fixedRenyiMoment N s theta) ≤
        ∑ s ∈ U, K * (fixedSourceWeight N s) ^ (1 - theta) := by
      simpa [U] using Finset.sum_le_sum hlevel
    _ = K * ∑ s ∈ U, (fixedSourceWeight N s) ^ (1 - theta) := by
      rw [Finset.mul_sum]
    _ ≤ K * (fractionalBinomialMassConstant theta *
          (N : ℝ) ^ (theta / 2)) :=
      mul_le_mul_of_nonneg_left hpowers hK0
    _ = (fixedSizeCentralMomentConstant theta eta *
          fractionalBinomialMassConstant theta) *
        (N : ℝ) ^ (theta / 2) := by
      dsimp [K]
      ring

/-- One first-odd cohort after dyadic normalization and the refined aggregate. -/
theorem admissible_cohort_sum_div_pow_le_fixedSize
    {M : ℕ} (u : Fin M) {theta eta : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2) :
    (∑ s ∈ shellAdmissibleLengthSet M (M - (u : ℕ)) theta eta,
        ((fixedSet (M - (u : ℕ)) s).card : ℝ) *
          fixedRenyiMoment (M - (u : ℕ)) s theta) /
        (2 : ℝ) ^ M ≤
      ((2 : ℝ) ^ (u : ℕ))⁻¹ *
        ((fixedSizeCentralMomentConstant theta eta *
            fractionalBinomialMassConstant theta) *
          (M + 1 : ℝ) ^ (theta / 2)) := by
  let N := M - (u : ℕ)
  let K := fixedSizeCentralMomentConstant theta eta *
    fractionalBinomialMassConstant theta
  have huM : (u : ℕ) ≤ M := Nat.le_of_lt u.isLt
  have hNM : N + (u : ℕ) = M := Nat.sub_add_cancel huM
  have hN : 0 < N := by dsimp [N]; omega
  have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ (u : ℕ) * (2 : ℝ) ^ N := by
    rw [← pow_add, add_comm, hNM]
  have hnormalize :
      (∑ s ∈ shellAdmissibleLengthSet M N theta eta,
          ((fixedSet N s).card : ℝ) * fixedRenyiMoment N s theta) /
          (2 : ℝ) ^ M =
        ((2 : ℝ) ^ (u : ℕ))⁻¹ *
          (∑ s ∈ shellAdmissibleLengthSet M N theta eta,
            fixedSourceWeight N s * fixedRenyiMoment N s theta) := by
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    unfold fixedSourceWeight
    rw [hpow]
    field_simp [show (2 : ℝ) ^ (u : ℕ) ≠ 0 by positivity,
      show (2 : ℝ) ^ N ≠ 0 by positivity]
  have hagg := shell_admissible_fixed_total_aggregate_le_fixedSize
    (M := M) (N := N) htheta0 htheta1 heta0 heta1 hN
  have hNle : (N : ℝ) ≤ (M + 1 : ℝ) := by
    exact_mod_cast (Nat.sub_le M (u : ℕ)).trans (Nat.le_succ M)
  have hpowLe : (N : ℝ) ^ (theta / 2) ≤
      (M + 1 : ℝ) ^ (theta / 2) :=
    Real.rpow_le_rpow (by positivity) hNle (by positivity)
  have hK0 : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg
      (fixedSizeCentralMomentConstant_pos htheta0 htheta1 heta0 heta1).le
      (fractionalBinomialMassConstant_pos htheta0 htheta1).le
  have hagg' :
      (∑ s ∈ shellAdmissibleLengthSet M N theta eta,
        fixedSourceWeight N s * fixedRenyiMoment N s theta) ≤
        K * (M + 1 : ℝ) ^ (theta / 2) := by
    calc
      _ ≤ K * (N : ℝ) ^ (theta / 2) := by simpa [K] using hagg
      _ ≤ K * (M + 1 : ℝ) ^ (theta / 2) :=
        mul_le_mul_of_nonneg_left hpowLe hK0
  rw [hnormalize]
  exact mul_le_mul_of_nonneg_left hagg' (inv_nonneg.mpr (by positivity))

/-- Refined central endpoint information in literal shell coordinates. -/
theorem centralEndpointInformation_le_fixedSize
    {M : ℕ} {theta eta : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2) :
    centralEndpointInformation M theta eta ≤
      2 * (3 : ℝ) ^ theta *
        (fixedSizeCentralMomentConstant theta eta *
          fractionalBinomialMassConstant theta) *
        (M + 1 : ℝ) ^ (theta / 2) := by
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
  let K := fixedSizeCentralMomentConstant theta eta *
    fractionalBinomialMassConstant theta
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
          ((2 : ℝ) ^ M * (((2 : ℝ) ^ (u : ℕ))⁻¹ *
            (K * (M + 1 : ℝ) ^ (theta / 2)))) := by
      gcongr with u
      have hu := admissible_cohort_sum_div_pow_le_fixedSize u
        htheta0 htheta1 heta0 heta1
      simpa [K, mul_assoc, mul_comm, mul_left_comm] using
        (div_le_iff₀ hpow).mp hu
    _ = (2 : ℝ) ^ M *
        ((3 : ℝ) ^ theta * (K * (M + 1 : ℝ) ^ (theta / 2)) *
          (∑ u : Fin M, ((2 : ℝ) ^ (u : ℕ))⁻¹)) := by
      conv_lhs => rw [Finset.mul_sum]
      calc
        ∑ u : Fin M,
            (3 : ℝ) ^ theta *
              ((2 : ℝ) ^ M * (((2 : ℝ) ^ (u : ℕ))⁻¹ *
                (K * (M + 1 : ℝ) ^ (theta / 2)))) =
          ∑ u : Fin M,
            ((2 : ℝ) ^ M * ((3 : ℝ) ^ theta *
              (K * (M + 1 : ℝ) ^ (theta / 2)))) *
              ((2 : ℝ) ^ (u : ℕ))⁻¹ := by
            apply Finset.sum_congr rfl
            intro u hu
            ring
        _ = ((2 : ℝ) ^ M * ((3 : ℝ) ^ theta *
              (K * (M + 1 : ℝ) ^ (theta / 2)))) *
              (∑ u : Fin M, ((2 : ℝ) ^ (u : ℕ))⁻¹) := by
            rw [Finset.mul_sum]
        _ = _ := by ring
    _ ≤ (2 : ℝ) ^ M *
        (2 * (3 : ℝ) ^ theta * K *
          (M + 1 : ℝ) ^ (theta / 2)) := by
      have hsum := sum_fin_two_pow_inv_le_two M
      have hcoef : 0 ≤ (3 : ℝ) ^ theta *
          (K * (M + 1 : ℝ) ^ (theta / 2)) := by
        have hK0 : 0 ≤ K := by
          dsimp [K]
          exact mul_nonneg
            (fixedSizeCentralMomentConstant_pos
              htheta0 htheta1 heta0 heta1).le
            (fractionalBinomialMassConstant_pos htheta0 htheta1).le
        exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (mul_nonneg hK0 (Real.rpow_nonneg (by positivity) _))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        (3 : ℝ) ^ theta * (K * (M + 1 : ℝ) ^ (theta / 2)) *
            (∑ u : Fin M, ((2 : ℝ) ^ (u : ℕ))⁻¹) ≤
          (3 : ℝ) ^ theta * (K * (M + 1 : ℝ) ^ (theta / 2)) * 2 :=
        mul_le_mul_of_nonneg_left hsum hcoef
        _ = 2 * (3 : ℝ) ^ theta * K *
            (M + 1 : ℝ) ^ (theta / 2) := by ring
    _ = (2 * (3 : ℝ) ^ theta *
          (fixedSizeCentralMomentConstant theta eta *
            fractionalBinomialMassConstant theta) *
          (M + 1 : ℝ) ^ (theta / 2)) * (2 : ℝ) ^ M := by
      dsimp [K]
      ring

end

end FixedTotal

end CollatzEndpointTransport
