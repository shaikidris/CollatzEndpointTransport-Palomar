import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Interval.Finset.Nat

/-!
# Fixed-total Renyi endpoint transport for the Collatz map

This statement isolates a reusable one-block theorem rather than an eventual
descent conclusion.  Let `S` be any set of positive integers whose complement
up to `N` has size at most `C * N^(1-D)`.  Pull `S` back through one shortcut
Collatz block of length `floor(log₂ n)`.  For every central Renyi order
`1/2 < theta < 1`, every admissible central window, and every transport
coefficient below the displayed asymptotic slope, the pullback again has a
power-saving complement.  Its exponent is `transport * D`, uniformly over
the target set `S` and its parameters `C,D` once `D` is sufficiently small.

The polynomial `D⁻⁶` cost is a uniform majorant.  The underlying development
also retains the sharper parameter-dependent one-stage constant.  This
quantitative transport theorem is the reusable input from which the earlier
stretched-logarithmic descent result was derived; the later first-passage
formalization is logically independent and does not import this project.
-/

namespace CollatzEndpointTransportPalomar

open scoped Real

noncomputable section

/-- The shortcut Collatz map, totalized at zero. -/
def shortcut (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The endpoint after one dyadic logarithmic block. -/
def logBlockEndpoint (n : ℕ) : ℕ :=
  (shortcut^[Nat.log 2 n]) n

/-- Pull a target set back through one logarithmic Collatz endpoint. -/
def endpointPullback (S : Set ℕ) : Set ℕ :=
  {n | logBlockEndpoint n ∈ S}

/-- Nonmembers of `S` among the positive integers at most `N`. -/
def badPrefix (S : Set ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun n => n ∉ S

/-- Quantitative natural-density input: at most `C * N^(1-D)` exceptions
among the positive integers at most `N`. -/
def IsCDDense (S : Set ℕ) (C D : ℝ) : Prop :=
  0 < C ∧ 0 < D ∧ D ≤ 1 ∧
    ∀ N : ℕ, 0 < N →
      ((badPrefix S N).card : ℝ) ≤ C * (N : ℝ) ^ (1 - D)

/-- Critical part-density threshold for the central `(1+theta)`-moment. -/
def centralRenyiAlpha (theta : ℝ) : ℝ :=
  ((2 : ℝ) ^ theta - 1) / ((3 : ℝ) ^ theta - 1)

/-- Limiting density-transport slope supplied by that moment. -/
def centralRenyiAsymptoticRate (theta : ℝ) : ℝ :=
  theta / (1 + theta) * (Real.log 3 / (2 * Real.log 2))

/-- Every sufficiently small quantitative density exponent is transported
linearly through one logarithmic Collatz endpoint, for every target set. -/
theorem central_renyi_quantitative_endpoint_transport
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
        IsCDDense S C D →
        D ≤ Dcut →
        IsCDDense
          (endpointPullback S)
          (K * (C + 1) * (D⁻¹) ^ 6)
          (transport * D) := by
  sorry

end

end CollatzEndpointTransportPalomar
