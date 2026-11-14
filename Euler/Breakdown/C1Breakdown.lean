/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Continuation.Maximal.Basic
import Euler.LocalTheory.Continuation.Basic

/-!
# Gradient breakdown at the maximal time

For a smooth solution on its maximal lifespan `[0, T*)`, the three spatial suprema that appear in
Theorem 1.1 of the paper are `sup |u(t)|`, `sup |∇u(t)|` and their sum. Each is the norm of a
bounded continuous function at a fixed time, so no measurability of the space-time field is needed.

The continuation argument (§6.3) shows that `sup |∇u(t)|` cannot stay bounded near `T*`: after every
earlier time it exceeds every real bound. The same then holds for the C¹ norm.
`Euler.Breakdown.C1Limsup` turns these statements into infinite upper limits.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.3 and Theorem 1.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 20.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev.FiniteLifespan

open Set EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSobolevBoundedField

variable {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A)

/-- `sup_x |u(x,t)|` for the maximal solution at time `t`. -/
def maximalVelocityNorm (t : L.Time) : ℝ := ‖finiteField (L.maximalField t)‖

/-- `sup_x ‖∇u(x,t)‖` for the maximal solution at time `t`, with the operator norm on
the Jacobian. -/
def maximalGradientNorm (t : L.Time) : ℝ := ‖finiteField (L.maximalField t).derivative‖

/-- The C¹ norm `sup_x |u(x,t)| + sup_x ‖∇u(x,t)‖`. -/
def maximalC1Norm (t : L.Time) : ℝ := L.maximalVelocityNorm t + L.maximalGradientNorm t

/-- The gradient norm is the least uniform bound on `‖∇u(·,t)‖`. -/
private theorem maximalGradientNorm_le_iff (t : L.Time) (K : ℝ) :
    L.maximalGradientNorm t ≤ K ↔ ∀ x, ‖fderiv ℝ (L.maximalVelocity t) x‖ ≤ K := by
  rw [maximalGradientNorm, BoundedContinuousFunction.norm_le_of_nonempty]
  simp only [finiteField_apply]
  rfl

/-- The gradient norm is continuous on `[0, T*)`. -/
private theorem maximalGradientNorm_continuous : Continuous L.maximalGradientNorm :=
  (continuous_finiteField (fun t ↦ (L.maximalField t).derivative)
    (continuous_jetLp_derivative L.maximalField L.maximalField_jet_continuous)).norm

/-- The C¹ norm is continuous on `[0, T*)`. -/
theorem maximalC1Norm_continuous : Continuous L.maximalC1Norm :=
  (continuous_finiteField L.maximalField L.maximalField_jet_continuous).norm.add
    L.maximalGradientNorm_continuous

/-- Pointwise form of breakdown: after every time `τ < T*` there are a later time and a
point where `‖∇u‖` exceeds `K`. -/
private theorem maximalVelocity_gradient_unbounded_near_endpoint (τ K : ℝ) (hτ : τ < L.duration) :
    ∃ (t : L.Time) (x : ℝ^3), τ < t ∧ K < ‖fderiv ℝ (L.maximalVelocity t) x‖ := by
  obtain ⟨S, hS, hSL, t, x, ht, hx⟩ := L.gradient_unbounded_near_endpoint τ K hτ
  refine ⟨L.shorterTime S hSL t, x, ht, ?_⟩
  rwa [L.maximalVelocity_eq_evolution S hS hSL t]

/-- After every time `τ < T*`, the gradient norm exceeds every real bound `K`. -/
theorem maximalGradientNorm_unbounded_near_endpoint (τ K : ℝ) (hτ : τ < L.duration) :
    ∃ t : L.Time, τ < t ∧ K < L.maximalGradientNorm t := by
  obtain ⟨t, x, ht, hx⟩ := L.maximalVelocity_gradient_unbounded_near_endpoint τ K hτ
  exact ⟨t, ht, hx.trans_le ((L.maximalGradientNorm_le_iff t _).mp le_rfl x)⟩

/-- After every time `τ < T*`, the C¹ norm exceeds every real bound `K`. -/
theorem maximalC1Norm_unbounded_near_endpoint (τ K : ℝ) (hτ : τ < L.duration) :
    ∃ t : L.Time, τ < t ∧ K < L.maximalC1Norm t := by
  obtain ⟨t, ht, hK⟩ := L.maximalGradientNorm_unbounded_near_endpoint τ K hτ
  exact ⟨t, ht, hK.trans_le (le_add_of_nonneg_left (norm_nonneg _))⟩

end EulerOrdinarySobolev.FiniteLifespan
