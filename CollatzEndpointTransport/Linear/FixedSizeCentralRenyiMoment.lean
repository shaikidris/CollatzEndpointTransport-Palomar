/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/
import CollatzEndpointTransport.Linear.FixedSizeSeparatorReverse

/-!
# Fixed-Size Central Renyi Moment

The exact separator estimate is propagated through the reverse majorant and
the fixed-total quotient-order bound.  The resulting central fixed-level
moment has a constant prefactor rather than the earlier linear one.
-/

namespace CollatzEndpointTransport

namespace FixedTotal

open Nat Finset
open scoped Real

noncomputable section

/-- Reverse-majorant average with the fixed-size separator constant. -/
theorem fixedReverseMajorantAverage_le_fixedSize
    {N s : ℕ} {theta : ℝ}
    (htheta : 0 < theta)
    (hN : 2 < N) (hs1 : 1 < s) (hsN : s < N)
    (hpiAlpha :
      centralSeparatorProportion N s < centralRenyiAlpha theta)
    (hcontract : 3 ^ s ≤ 2 ^ N) :
    fixedReverseMajorantAverage N s theta ≤
      centralSeparatorProportion N s /
        ((2 : ℝ) ^ theta - 1 -
          centralSeparatorProportion N s * ((3 : ℝ) ^ theta - 1)) + 2 := by
  have hcard : 0 < ((fixedSet N s).card : ℝ) := by
    rw [card_fixedSet N s (by omega) (by omega)]
    exact_mod_cast Nat.choose_pos (by omega : s - 1 ≤ N - 1)
  have hpoint :
      (∑ c ∈ fixedSet N s, realReverseMajorant theta c) ≤
        fixedReverseNonterminalSum N s theta +
          2 * ((fixedSet N s).card : ℝ) := by
    calc
      (∑ c ∈ fixedSet N s, realReverseMajorant theta c) ≤
          ∑ c ∈ fixedSet N s,
            ((∑ r ∈ Ico 1 s, realReverseMomentTerm theta c r) + 2) := by
        apply sum_le_sum
        intro c hc
        exact realReverseMajorant_le_nonterminal_add_two
          htheta.le (by omega) hcontract c hc
      _ = fixedReverseNonterminalSum N s theta +
          2 * ((fixedSet N s).card : ℝ) := by
        simp only [sum_add_distrib, sum_const, card_attach, nsmul_eq_mul]
        unfold fixedReverseNonterminalSum fixedReverseTermSum
        rw [Finset.sum_comm]
        ring
  unfold fixedReverseMajorantAverage
  calc
    (∑ c ∈ fixedSet N s, realReverseMajorant theta c) /
          ((fixedSet N s).card : ℝ) ≤
        (fixedReverseNonterminalSum N s theta +
          2 * ((fixedSet N s).card : ℝ)) /
            ((fixedSet N s).card : ℝ) :=
      div_le_div_of_nonneg_right hpoint hcard.le
    _ = fixedReverseNonterminalSum N s theta /
          ((fixedSet N s).card : ℝ) + 2 := by
      field_simp
    _ ≤ centralSeparatorProportion N s /
          ((2 : ℝ) ^ theta - 1 -
            centralSeparatorProportion N s * ((3 : ℝ) ^ theta - 1)) + 2 := by
      linarith [fixedReverseNonterminalSum_div_card_le_fixedSize
        htheta hN hs1 hsN hpiAlpha]

/-- Uniform constant for the fixed-size central moment. -/
def fixedSizeCentralMomentConstant (theta eta : ℝ) : ℝ :=
  4 * (centralRenyiPiStar theta eta /
      ((2 : ℝ) ^ theta - 1 -
        centralRenyiPiStar theta eta * ((3 : ℝ) ^ theta - 1)) + 2)

theorem fixedSizeCentralMomentConstant_pos
    {theta eta : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2) :
    0 < fixedSizeCentralMomentConstant theta eta := by
  have hstar0 : 0 < centralRenyiPiStar theta eta :=
    centralRenyiPiStar_pos htheta0 htheta1 heta0 heta1
  have hstarAlpha : centralRenyiPiStar theta eta <
      centralRenyiAlpha theta :=
    centralRenyiPiStar_lt_alpha heta1
  have hgap := centralRenyiAlpha_den_pos htheta0
  have hden : 0 < (2 : ℝ) ^ theta - 1 -
      centralRenyiPiStar theta eta * ((3 : ℝ) ^ theta - 1) := by
    have hscaled :
        centralRenyiPiStar theta eta * ((3 : ℝ) ^ theta - 1) <
          (2 : ℝ) ^ theta - 1 := by
      unfold centralRenyiAlpha at hstarAlpha
      simpa [mul_comm] using (lt_div_iff₀ hgap).mp hstarAlpha
    linarith
  unfold fixedSizeCentralMomentConstant
  exact mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg (div_pos hstar0 hden) (by norm_num))

/-- Central fixed-level moment with a uniform constant and no factor of N. -/
theorem fixedRenyiMoment_central_uniform_le_fixedSize
    {N s : ℕ} {theta eta : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (hN : 2 < N) (hs1 : 1 < s) (hsN : s < N)
    (hcen : InCentralRenyiWindow N s eta)
    (hsizePi :
      2 * eta ≤ centralRenyiGap theta eta * ((N : ℝ) - 1))
    (hsizeDrift :
      (1 / 2 : ℝ) ≤
        (Real.log 2 / Real.log 3 - (1 / 2 + eta)) * N) :
    fixedRenyiMoment N s theta ≤
      fixedSizeCentralMomentConstant theta eta *
        ((((2 : ℝ) ^ N) ^ theta) /
          (((fixedSet N s).card : ℝ) ^ theta)) := by
  have hpi := centralSeparatorProportion_le_piStar
    (by omega : 1 < N) (by omega : 0 < s) hcen hsizePi
  have hpi0 : 0 < centralSeparatorProportion N s := by
    unfold centralSeparatorProportion
    exact div_pos
      (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hs1))
      (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (by omega : 1 < N)))
  have hpiAlpha := hpi.trans_lt (centralRenyiPiStar_lt_alpha heta1)
  have hcontract := three_pow_le_two_pow_of_cast_le_log_ratio
    (central_window_le_log_ratio hcen hsizeDrift)
  have hcard : 0 < (fixedSet N s).card := by
    rw [card_fixedSet N s (by omega) (by omega)]
    exact Nat.choose_pos (by omega)
  have hbase := fixedRenyiMoment_le_reverseAverage
    htheta0 htheta1.le hcard
  have havg := fixedReverseMajorantAverage_le_fixedSize
    htheta0 hN hs1 hsN hpiAlpha hcontract
  let B := (2 : ℝ) ^ theta - 1
  let G := (3 : ℝ) ^ theta - 1
  let pi := centralSeparatorProportion N s
  let star := centralRenyiPiStar theta eta
  have hB0 : 0 < B := by
    dsimp [B]
    linarith [one_lt_two_rpow htheta0]
  have hG0 : 0 < G := by
    dsimp [G]
    exact centralRenyiAlpha_den_pos htheta0
  have hdenPi : 0 < B - pi * G := by
    have hscaled : pi * G < B := by
      dsimp [pi, B, G]
      unfold centralRenyiAlpha at hpiAlpha
      simpa [mul_comm] using (lt_div_iff₀
        (centralRenyiAlpha_den_pos htheta0)).mp hpiAlpha
    linarith
  have hdenStar : 0 < B - star * G := by
    have hstarAlpha := centralRenyiPiStar_lt_alpha heta1
    have hscaled : star * G < B := by
      dsimp [star, B, G]
      unfold centralRenyiAlpha at hstarAlpha
      simpa [mul_comm] using (lt_div_iff₀
        (centralRenyiAlpha_den_pos htheta0)).mp hstarAlpha
    linarith
  have hfrac : pi / (B - pi * G) ≤ star / (B - star * G) := by
    rw [div_le_div_iff₀ hdenPi hdenStar]
    have hpistar : pi ≤ star := by simpa [pi, star] using hpi
    nlinarith [mul_nonneg hB0.le (sub_nonneg.mpr hpistar)]
  have hscale0 :
      0 ≤ (((2 : ℝ) ^ N) ^ theta) /
        (((fixedSet N s).card : ℝ) ^ theta) := by positivity
  calc
    fixedRenyiMoment N s theta ≤
        4 * (((2 : ℝ) ^ N) ^ theta) *
          fixedReverseMajorantAverage N s theta /
            (((fixedSet N s).card : ℝ) ^ theta) := hbase
    _ ≤ 4 * (((2 : ℝ) ^ N) ^ theta) *
          (pi / (B - pi * G) + 2) /
            (((fixedSet N s).card : ℝ) ^ theta) := by
      gcongr
    _ ≤ 4 * (((2 : ℝ) ^ N) ^ theta) *
          (star / (B - star * G) + 2) /
            (((fixedSet N s).card : ℝ) ^ theta) := by
      have hfourScale : 0 ≤
          4 * ((((2 : ℝ) ^ N) ^ theta) /
            (((fixedSet N s).card : ℝ) ^ theta)) := by positivity
      calc
        4 * (((2 : ℝ) ^ N) ^ theta) *
            (pi / (B - pi * G) + 2) /
              (((fixedSet N s).card : ℝ) ^ theta) =
            (4 * ((((2 : ℝ) ^ N) ^ theta) /
              (((fixedSet N s).card : ℝ) ^ theta))) *
              (pi / (B - pi * G) + 2) := by ring
        _ ≤ (4 * ((((2 : ℝ) ^ N) ^ theta) /
              (((fixedSet N s).card : ℝ) ^ theta))) *
              (star / (B - star * G) + 2) := by
          exact mul_le_mul_of_nonneg_left (by linarith) hfourScale
        _ = 4 * (((2 : ℝ) ^ N) ^ theta) *
            (star / (B - star * G) + 2) /
              (((fixedSet N s).card : ℝ) ^ theta) := by ring
    _ = fixedSizeCentralMomentConstant theta eta *
          ((((2 : ℝ) ^ N) ^ theta) /
            (((fixedSet N s).card : ℝ) ^ theta)) := by
      unfold fixedSizeCentralMomentConstant
      dsimp [star, B, G]
      ring

/-- One central level weighted by its exact source probability. -/
theorem fixedSourceWeight_mul_fixedRenyiMoment_le_fixedSize
    {N s : ℕ} {theta eta : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta)
    (heta1 : eta < centralRenyiAlpha theta - 1 / 2)
    (hN : 2 < N) (hs1 : 1 < s) (hsN : s < N)
    (hcen : InCentralRenyiWindow N s eta)
    (hsizePi :
      2 * eta ≤ centralRenyiGap theta eta * ((N : ℝ) - 1))
    (hsizeDrift :
      (1 / 2 : ℝ) ≤
        (Real.log 2 / Real.log 3 - (1 / 2 + eta)) * N) :
    fixedSourceWeight N s * fixedRenyiMoment N s theta ≤
      fixedSizeCentralMomentConstant theta eta *
        (fixedSourceWeight N s) ^ (1 - theta) := by
  have hcard : 0 < (fixedSet N s).card := by
    rw [card_fixedSet N s (by omega) (by omega)]
    exact Nat.choose_pos (by omega)
  have hmoment := fixedRenyiMoment_central_uniform_le_fixedSize
    htheta0 htheta1 heta0 heta1 hN hs1 hsN hcen hsizePi hsizeDrift
  have hweight0 := fixedSourceWeight_nonneg N s
  calc
    fixedSourceWeight N s * fixedRenyiMoment N s theta ≤
        fixedSourceWeight N s *
          (fixedSizeCentralMomentConstant theta eta *
            ((((2 : ℝ) ^ N) ^ theta) /
              (((fixedSet N s).card : ℝ) ^ theta))) :=
      mul_le_mul_of_nonneg_left hmoment hweight0
    _ = fixedSizeCentralMomentConstant theta eta *
          (fixedSourceWeight N s *
            ((((2 : ℝ) ^ N) ^ theta) /
              (((fixedSet N s).card : ℝ) ^ theta))) := by ring
    _ = fixedSizeCentralMomentConstant theta eta *
          (fixedSourceWeight N s) ^ (1 - theta) := by
      rw [source_weight_scale_eq hcard htheta1]

end

end FixedTotal

end CollatzEndpointTransport
