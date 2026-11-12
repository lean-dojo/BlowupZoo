/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Energy with a moving metric

The time derivative of `⟪K(t)e(t), e(t)⟫`, the cancellation that leaves only the metric change
and the forcing, and the resulting pointwise bound on the derivative.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.MetricEnergyEvolution

open InnerProductSpace Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The time derivative of a quadratic energy with a moving metric. -/
theorem metric_energy_hasDerivAt (K : ℝ → H →L[ℝ] H) (e : ℝ → H)
    (t : ℝ) (K' : H →L[ℝ] H) (e' : H)
    (hK : HasDerivAt K K' t) (he : HasDerivAt e e' t)
    (hsym : ∀ v w, ⟪K t v, w⟫_ℝ = ⟪v, K t w⟫_ℝ) :
    HasDerivAt (fun s ↦ ⟪K s (e s), e s⟫_ℝ)
      (⟪K' (e t), e t⟫_ℝ + 2 * ⟪K t (e t), e'⟫_ℝ) t := by
  refine ((hK.clm_apply he).inner ℝ he).congr_deriv ?_
  rw [inner_add_left, hsym e' (e t), real_inner_comm e' (K t (e t))]
  ring

/-- Cancellation of pressure and integration by parts for transport leave only
metric variation and the forcing in the time derivative. -/
theorem metric_energy_evolution (K : ℝ → H →L[ℝ] H) (e : ℝ → H)
    (t : ℝ) (K' : H →L[ℝ] H) (e' transport pressure forcing : H)
    (hK : HasDerivAt K K' t) (he : HasDerivAt e e' t)
    (hsym : ∀ v w, ⟪K t v, w⟫_ℝ = ⟪v, K t w⟫_ℝ)
    (heq : e' + transport + pressure = forcing)
    (hp : ⟪K t (e t), pressure⟫_ℝ = 0) :
    HasDerivAt (fun s ↦ ⟪K s (e s), e s⟫_ℝ)
      (⟪K' (e t), e t⟫_ℝ + 2 * ⟪K t (e t), forcing⟫_ℝ -
        2 * ⟪K t (e t), transport⟫_ℝ) t := by
  refine (metric_energy_hasDerivAt K e t K' e' hK he hsym).congr_deriv ?_
  have h := congrArg (fun v ↦ ⟪K t (e t), v⟫_ℝ) heq
  simp only [inner_add_right, hp, add_zero] at h
  linarith

/-- Pointwise bound for the derivative of the metric energy `⟪Ke, e⟫` given a transport
bound. -/
theorem energy_derivative_bound (K K' : H →L[ℝ] H) (e transport forcing : H)
    (B : ℝ) (ht : |⟪K e, transport⟫_ℝ| ≤ B * ‖e‖ ^ 2) :
    ⟪K' e, e⟫_ℝ + 2 * ⟪K e, forcing⟫_ℝ - 2 * ⟪K e, transport⟫_ℝ ≤
      (‖K'‖ + 2 * B) * ‖e‖ ^ 2 + 2 * ‖K‖ * ‖e‖ * ‖forcing‖ := by
  have hk : ⟪K' e, e⟫_ℝ ≤ ‖K'‖ * ‖e‖ ^ 2 := by
    calc
      _ ≤ ‖K' e‖ * ‖e‖ := real_inner_le_norm _ _
      _ ≤ (‖K'‖ * ‖e‖) * ‖e‖ := by gcongr; exact K'.le_opNorm e
      _ = _ := by ring
  have hf : ⟪K e, forcing⟫_ℝ ≤ ‖K‖ * ‖e‖ * ‖forcing‖ := by
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (K.le_opNorm e) (norm_nonneg _))
  have ht' := (abs_le.mp ht).1
  nlinarith

end Euler.MetricEnergyEvolution

end
