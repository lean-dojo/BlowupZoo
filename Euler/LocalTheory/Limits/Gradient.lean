/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Stability.Gradient
import Euler.LocalTheory.Limits.Cauchy

/-!
# Euler limits under a gradient integral bound

The energy inequality (5.2) bounds the `H³` norm by the initial norm times the exponential of the
time integral of `‖∇u‖_∞`. For ordinary Euler evolutions, an `H³` bound `R` on the data and a bound
`G` on the gradient integral give a uniform `H³` bound on the whole interval. The higher bounds and
the Cauchy convergence of paths then follow from the equations.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open Set Filter MeasureTheory
open scoped Topology

/-- The `H³` bound `N √(N R² e^{C G})` from initial size `R` and gradient integral `G`, with
`N` the number of words of length at most three. -/
def gradientTensorBound (R G : ℝ) : ℝ :=
  wordCount 3 * Real.sqrt (wordCount 3 * R ^ 2 * Real.exp (gradientEnergyConstant * G))

namespace Evolution

variable {T : ℝ} {hT : 0 ≤ T}

/-- An `H³` bound on the data and a bound on the gradient integral bound the `H³` norm at every
time by `gradientTensorBound`. -/
theorem h3_tensorNorm_gradient_uniform (U : Evolution T hT) (R G : ℝ)
    (hR : tensorNorm 3 (U.velocity ⟨0, le_rfl, hT⟩) ≤ R)
    (hG : ∀ t, U.gradientIntegral t ≤ G) (t : Icc (0 : ℝ) T) :
    tensorNorm 3 (U.velocity t) ≤ gradientTensorBound R G := by
  apply (U.h3_tensorNorm_of_gradientIntegral G hG t).trans
  apply mul_le_mul_of_nonneg_left _ (wordCount_nonneg 3)
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact (wordEnergy_le_tensorNorm _ 3).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (tensorNorm_nonneg 3 _) hR 2) (wordCount_nonneg 3))

end Evolution

variable {T : ℝ} {hT : 0 ≤ T}

end EulerOrdinarySobolev
