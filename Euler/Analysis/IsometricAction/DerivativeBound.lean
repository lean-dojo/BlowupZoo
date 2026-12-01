/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.IsometricAction.Calculus
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# An increment bound along isometric orbits

If the orbit of `u` under an additive isometric action has derivative `D` at zero, then `‖τ_a u - u‖
≤ ‖D‖ ‖a‖` for every parameter `a`. The proof uses the translated derivative at every point and the
mean value inequality.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.IsometricAction

variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global increment bound `‖τ_a u - u‖ ≤ ‖D‖ ‖a‖` along an orbit. -/
theorem norm_sub_le_of_hasFDerivAt (τ : P → E →ₗᵢ[ℝ] E)
    (hadd : ∀ a b u, τ a (τ b u) = τ (a + b) u) (hzero : ∀ u, τ 0 u = u)
    (u : E) (D : P →L[ℝ] E) (h : HasFDerivAt (fun a ↦ τ a u) D 0) (a : P) :
    ‖τ a u - u‖ ≤ ‖D‖ * ‖a‖ := by
  have hb (b : P) : ‖(τ b).toContinuousLinearMap.comp D‖ ≤ ‖D‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map] using D.le_opNorm v
  have hh :=
      (convex_univ : Convex ℝ (Set.univ : Set P)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun b _ ↦ (hasFDerivAt_all τ hadd u D h b).hasFDerivWithinAt)
    (fun b _ ↦ hb b) (Set.mem_univ (0 : P)) (Set.mem_univ a)
  simpa only [hzero, sub_zero] using hh

end Euler.IsometricAction
