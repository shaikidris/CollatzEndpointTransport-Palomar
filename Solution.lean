import CollatzEndpointTransport.Linear.RefinedArbitraryTargetEndpointTransport

/-!
# Proved refined arbitrary-target transport through Collatz endpoints

Comparator builds this module separately from `Challenge.lean` and checks that
the theorem below has exactly the advertised type under the permitted axiom
surface.
-/

namespace CollatzEndpointTransportPalomar

open scoped Real

noncomputable section

def shortcut (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def logBlockEndpoint (n : ℕ) : ℕ :=
  (shortcut^[Nat.log 2 n]) n

def endpointPullback (S : Set ℕ) : Set ℕ :=
  {n | logBlockEndpoint n ∈ S}

def badPrefix (S : Set ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun n => n ∉ S

def IsCDDense (S : Set ℕ) (C D : ℝ) : Prop :=
  0 < C ∧ 0 < D ∧ D ≤ 1 ∧
    ∀ N : ℕ, 0 < N →
      ((badPrefix S N).card : ℝ) ≤ C * (N : ℝ) ^ (1 - D)

def centralRenyiAlpha (theta : ℝ) : ℝ :=
  ((2 : ℝ) ^ theta - 1) / ((3 : ℝ) ^ theta - 1)

def centralRenyiAsymptoticRate (theta : ℝ) : ℝ :=
  theta / (1 + theta) * (Real.log 3 / (2 * Real.log 2))

def holderTargetExponent (theta : ℝ) : ℝ :=
  theta / (1 + theta)

def holderScaleExponent (theta : ℝ) : ℝ :=
  theta / (2 * (1 + theta))

theorem quantitative_arbitrary_target_endpoint_transport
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
          (K * (1 + C ^ holderTargetExponent theta) *
            (D⁻¹) ^ holderScaleExponent theta)
          (transport * D) := by
  have heta1' : eta <
      CollatzEndpointTransport.FixedTotal.centralRenyiAlpha theta - 1 / 2 := by
    simpa [centralRenyiAlpha,
      CollatzEndpointTransport.FixedTotal.centralRenyiAlpha] using heta1
  have htransport' : transport <
      CollatzEndpointTransport.FixedTotal.centralRenyiAsymptoticRate theta := by
    simpa [centralRenyiAsymptoticRate,
      CollatzEndpointTransport.FixedTotal.centralRenyiAsymptoticRate] using
        htransport
  obtain ⟨Dcut, K, hDcut0, hDcut1, hK, hpull⟩ :=
    CollatzEndpointTransport.FixedTotal.quantitativeArbitraryTargetEndpointTransportRefined
      htheta0 htheta1 heta0 heta1' htransport0 htransport'
  refine ⟨Dcut, K, hDcut0, hDcut1, hK, ?_⟩
  intro S C D hS hDcut
  change CollatzEndpointTransport.QuantitativeDensity.IsCDDense S C D at hS
  change CollatzEndpointTransport.QuantitativeDensity.IsCDDense
    (CollatzEndpointTransport.QuantitativeDensity.collatzPullback S)
    (K * (1 + C ^
      CollatzEndpointTransport.FixedTotal.holderTargetExponent theta) *
      (D⁻¹) ^ CollatzEndpointTransport.FixedTotal.holderScaleExponent theta)
    (transport * D)
  exact hpull hS hDcut

end

end CollatzEndpointTransportPalomar
