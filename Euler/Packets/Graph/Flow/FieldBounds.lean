/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Physical.Graph.FlowBounds

/-!
# Eventual jet bounds for the graph flow

The frequency estimates apply directly to the rescaled graph flow fields,
with an arbitrarily small loss `ε` in the frequency exponent: for large `k`
the displacement and velocity have jet bounds `k^(-1/2+ε)` and the
acceleration `k^ε`, at radius `ell⁻¹ k^(1+ε)`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6 and 11.
-/

public section

noncomputable section


namespace Euler.PhysicalGraphFlowBounds

open Set Filter Euler.SmoothFlowGevrey Euler.CylinderGraphGevrey EulerLpTranslation.SmoothL2Field

variable (P T : ℝ) [Fact (0 < P)]

/-- The three graph flow jet bounds from the five cost inequalities of the
physical flow, for any amplitudes `a`, `b` and radius `r`. The constant
`√(2/P + 2P)` is the cost factor of the graph flow bounds. -/
theorem data_field_bounds_of_costs (G : Data P T) (k a b r : ℝ)
    (hC : G.C = G.B) (hS : G.S = G.R) (hS₁ : G.S₁ = G.R) (hk : 0 ≤ k)
    (m : ℝ^3) (hm : ‖m‖ = 1) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (t : Icc (0 : ℝ) T)
    (hn : Real.sqrt (2 / P + 2 * P) * (T * G.B) * (1 + flowRadius G.B G.R T G.R) ≤ a ∧
      Real.sqrt (2 / P + 2 * P) * G.B * (1 + flowRadius G.B G.R T G.R) ≤ a ∧
      Real.sqrt (2 / P + 2 * P) * (G.C₁ + 3 * G.B ^ 2 * G.R) *
          (1 + flowRadius G.B G.R T (6 * G.R)) ≤ b ∧
      ell⁻¹ * (4 * flowRadius G.B G.R T G.R * (1 + k)) ≤ r ∧
      ell⁻¹ * (4 * flowRadius G.B G.R T (6 * G.R) * (1 + k)) ≤ r) :
    (G.displacementField k m ell hell t).HasJetBound a r ∧
    (G.velocityField k m ell hell t).HasJetBound a r ∧
    (G.accelerationFieldL2 k m ell hell t).HasJetBound b r := by
  have hvr : G.velocityRadius=flowRadius G.B G.R T G.R := by rw [Data.velocityRadius, hS]
  have har : G.accelerationRadius=flowRadius G.B G.R T (6*G.R) := by
    rw [Data.accelerationRadius, hS, hS₁]
    congr 1
    ring
  have haa : G.accelerationAmplitude=G.C₁+3*G.B^2*G.R := by
    rw [Data.accelerationAmplitude, hC]
    ring
  have hgf : graphFactor k m=1+k := by
    rw [graphFactor, hm, abs_of_nonneg hk, mul_one]
  have hv0 := G.velocityRadius_nonneg
  have ha0 := G.accelerationRadius_nonneg
  have hc0 := G.C_nonneg
  have ht0 := G.time_nonneg
  have hac0 := G.accelerationAmplitude_nonneg
  have hg0 := graphFactor_nonneg k m
  refine ⟨?_, ?_, ?_⟩
  · apply (G.displacementField_bound k m ell hell hell1 t).mono
    · positivity
    · positivity
    · simpa only [hC, hvr] using hn.1
    · simpa only [hvr, hgf] using hn.2.2.2.1
  · apply (G.velocityField_bound k m ell hell hell1 t).mono
    · positivity
    · positivity
    · simpa only [hC, hvr] using hn.2.1
    · simpa only [hvr, hgf] using hn.2.2.2.1
  · apply (G.accelerationField_bound k m ell hell hell1 t).mono
    · positivity
    · positivity
    · simpa only [haa, har] using hn.2.2.1
    · simpa only [har, hgf] using hn.2.2.2.2


end Euler.PhysicalGraphFlowBounds
