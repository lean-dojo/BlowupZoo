/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Comparison.Setup

/-!
# The differential operator norm and the coordinate gradient energy

The three coordinate derivatives control the operator norm of the full
derivative. These pointwise estimates do not require differentiability: Lean's
totalized `fderiv` is a continuous linear map for every function.

## Main results

* `norm_fderiv_le_sqrt_gradientSq`: the operator norm of the derivative is at most
  `√(∑ᵢ ‖∂ᵢw‖²)`.
-/

noncomputable section

open scoped BigOperators ContDiff

namespace NavierStokesR3.GradientOperator

open ProblemStatement Comparison PDE

/-- The gradient energy density is nonnegative. -/
theorem gradientSq_nonneg (w : ℝ^3 → ℝ^3) (x : ℝ^3) :
    0 ≤ gradientSq w x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The operator norm of the derivative is at most the Frobenius norm
`√(∑ᵢ ‖∂ᵢw‖²)`, by Cauchy-Schwarz over the three coordinates. -/
theorem norm_fderiv_le_sqrt_gradientSq (w : ℝ^3 → ℝ^3) (x : ℝ^3) :
    ‖fderiv ℝ w x‖ ≤ Real.sqrt (gradientSq w x) := by
  apply (fderiv ℝ w x).opNorm_le_bound (Real.sqrt_nonneg _)
  intro v
  rw [fderiv_apply_eq_sum_smul_partialDeriv]
  calc
    ‖∑ i : Fin 3, v i • ∂[i] w x‖
        ≤ ∑ i : Fin 3, ‖v i‖ * ‖∂[i] w x‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp only [norm_smul]
    _ ≤ Real.sqrt (∑ i : Fin 3, ‖v i‖ ^ 2) *
        Real.sqrt (∑ i : Fin 3, ‖∂[i] w x‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = Real.sqrt (gradientSq w x) * ‖v‖ := by
      rw [EuclideanSpace.norm_eq, mul_comm]
      rfl

/-- The gradient energy density of a `C¹` field is continuous. -/
theorem continuous_gradientSq {w : ℝ^3 → ℝ^3} (hw : ContDiff ℝ 1 w) :
    Continuous (gradientSq w) := by
  unfold gradientSq
  exact continuous_finsetSum _ fun i _ ↦
    (hw.continuous_partialDeriv i).norm.pow 2

end NavierStokesR3.GradientOperator
