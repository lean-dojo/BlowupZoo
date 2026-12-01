/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

public import Euler.Analysis.Cylinder.Angle.MeanZeroPrimitive

/-! # Parity of the angular primitive

The mean-zero angular primitive intertwines the odd reflection `f ↦ -f(-·)` with the reflection
`g ↦ g(-·)`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.AngleMeanZeroPrimitive

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Reflection of the argument contributes one minus sign to a primitive. -/
theorem primitive_reflection (P : ℝ) (hP : P ≠ 0) (f : ℝ → E) (hf : Continuous f)
    (hper : Function.Periodic f P) (hmean : ∫ θ in 0..P, f θ = 0) :
    primitive P (fun θ ↦ -f (-θ))=fun θ ↦ primitive P f (-θ) := by
  symm
  apply primitive_unique P hP (fun θ ↦ -f (-θ)) (hf.comp continuous_neg).neg
  · intro θ
    simpa only [Function.comp_def, id_eq, neg_smul, one_smul] using
      (primitive_hasDerivAt P f hf (-θ)).scomp θ ((hasDerivAt_id θ).neg)
  · rw [intervalIntegral.integral_comp_neg, neg_zero]
    have h := (primitive_periodic P f hf hper hmean).intervalIntegral_add_eq (-P) 0
    simp only [neg_add_cancel, zero_add] at h
    exact h.trans (primitive_mean_zero P hP f hf)

end Euler.AngleMeanZeroPrimitive
