/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Operations

public import Euler.Analysis.Time.Lp.Gram.Gevrey
import Euler.Analysis.Time.Lp.Coefficient.Map

/-!
# The forcing in the projected acceleration equation

Both the mean and transverse strong equations use `Q* (f - 2 Q₁ v)`. Its parameter regularity and
factorial estimate carry the explicit amplitude needed by the Gram inverse.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

open scoped ContDiff

namespace Euler.TimeLpAccelerationForcing

open Set ContinuousLinearMap Euler.TimeLp Euler.TransverseGramInverse Euler.TimeLpCoefficientMap

variable {P U E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The right side of the projected strong acceleration equation. -/
@[expose] def forcing (T : ℝ) (hT : 0 ≤ T)
    (Q Q₁ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (f : P → TimeLp T E) (v : P → TimeLp T U) (x : P) : TimeLp T U :=
  (timeMultiplier T hT (Q x)).adjoint
    (f x - (2 : ℝ) • timeMultiplier T hT (Q₁ x) (v x))

/-- The strong forcing is smoothly parameterized whenever its inputs are. -/
theorem forcing_contDiff (T : ℝ) (hT : 0 ≤ T)
    (Q Q₁ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (f : P → TimeLp T E) (v : P → TimeLp T U) {n : ℕ∞ω}
    (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁)
    (hf : ContDiff ℝ n f) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (forcing T hT Q Q₁ f v) :=
  ((realAdjoint (U := TimeLp T U) (E := TimeLp T E)).contDiff.comp
    (contDiff_timeMultiplier T hT Q hQ)).clm_apply
    (hf.sub (((contDiff_timeMultiplier T hT Q₁ hQ₁).clm_apply hv).const_smul (2 : ℝ)))

end Euler.TimeLpAccelerationForcing
