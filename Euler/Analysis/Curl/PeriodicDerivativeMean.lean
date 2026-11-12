/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public import Euler.Analysis.Cylinder.Angle.MeanZeroPrimitive

/-!
# Mean of the derivative of a periodic function

The integral of `f'` over one period of a periodic function `f` is zero. This is used for the phase
variable `θ` of the oscillatory expansion in §3.5, where derivatives in `θ` have zero mean.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PeriodicDerivativeMean

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- `∫₀ᴾ f' = 0` for a `P`-periodic `C¹` function `f`. -/
private theorem integral_derivative_eq_zero (P : ℝ) (f f' : ℝ → E)
    (hf : ∀ θ, HasDerivAt f (f' θ) θ) (hf' : Continuous f')
    (hper : Function.Periodic f P) : (∫ θ in 0..P, f' θ) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hf θ)
    (hf'.intervalIntegrable 0 P)]
  simpa only [zero_add] using sub_eq_zero.mpr (hper 0)

/-- A coefficient independent of angle cannot change this zero-mean conclusion. -/
theorem integral_constant_smul_derivative_eq_zero (P c : ℝ) (f f' : ℝ → E)
    (hf : ∀ θ, HasDerivAt f (f' θ) θ) (hf' : Continuous f')
    (hper : Function.Periodic f P) : (∫ θ in 0..P, c • f' θ) = 0 := by
  rw [intervalIntegral.integral_smul, integral_derivative_eq_zero P f f' hf hf' hper,
    smul_zero]

end Euler.PeriodicDerivativeMean
