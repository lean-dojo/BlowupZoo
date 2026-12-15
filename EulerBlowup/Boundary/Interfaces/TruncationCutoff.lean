/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Interfaces.Statements
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A cutoff for the frozen planar profile in wall coordinates

## Motivation

In Part I (6.64)–(6.66), `χ̃(‖x‖ / ν)²` multiplies the frozen vorticity and the shifted
temperature in rescaled wall coordinates. For `ν > 0` it equals one on `‖x‖ ≤ ν` and vanishes
on `‖x‖ ≥ 2ν`. The stability theorem allows any `χ̃` satisfying `IsTruncationCutoff`.
Here we construct one.

## The idea

Mathlib's smooth transition `s` is smooth and nondecreasing, vanishes on `(-∞, 0]` and equals `1`
on `[1, ∞)`. The product `χ̃(z) = s(2 - z) s(2 + z)` is smooth and even. For `z ≥ 0` the second
factor is `1`, so `χ̃(z) = s(2 - z)`, which is nonincreasing, equals `1` for `z ≤ 1` and vanishes
for `z ≥ 2`.

## Main results

* `stepCutoff`: the function `z ↦ s(2 - z) s(2 + z)` (one construction).
* `isTruncationCutoff_stepCutoff`: it is a truncation cutoff (one example, which shows that
  the theorems are not about an empty class of cutoffs).

## Relations

`Euler.BoundaryBlowup.Stability` and `StableCylinderBlowup` (`Interfaces/Statements.lean`), the
conclusions of the theorems of `EulerBlowup/Boundary/Outline.lean`, quantify over all truncation
cutoffs, and this one shows that such cutoffs exist. The one-datum form
`Euler.BoundaryBlowup.finiteTimeBlowup_of_certificates` takes a cutoff as a hypothesis.

## What stays open

Nothing here. The constants of the proof that depend on the cutoff are not computed.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set
open scoped ContDiff

/-- The truncation cutoff `χ̃(z) = s(2 - z) s(2 + z)`, with `s` the smooth transition from `0`
on `(-∞, 0]` to `1` on `[1, ∞)`. -/
def stepCutoff (z : ℝ) : ℝ :=
  Real.smoothTransition (2 - z) * Real.smoothTransition (2 + z)

/-- For `z ≥ 0` the cutoff is `s(2 - z)`. -/
theorem stepCutoff_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    stepCutoff z = Real.smoothTransition (2 - z) := by
  rw [stepCutoff, Real.smoothTransition.one_of_one_le (x := 2 + z) (by linarith), mul_one]

/-- **A truncation cutoff exists**: `stepCutoff` is smooth, even, nonincreasing on
`[0, ∞)`, equal to `1` on `[-1, 1]` and to `0` outside `(-2, 2)`, with values in `[0, 1]`. So the
hypothesis `IsTruncationCutoff` of the Euler theorems has an instance. The proof reads each
property off the smooth transition. -/
theorem isTruncationCutoff_stepCutoff : IsTruncationCutoff stepCutoff where
  contDiff :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))
  even z := by
    simp only [stepCutoff, sub_neg_eq_add, ← sub_eq_add_neg]
    exact mul_comm _ _
  antitoneOn a ha b hb hab := by
    rw [stepCutoff_of_nonneg (mem_Ici.1 ha), stepCutoff_of_nonneg (mem_Ici.1 hb)]
    exact Real.smoothTransition.monotone (by linarith)
  eq_one z hz := by
    have h := abs_le.1 hz
    rw [stepCutoff, Real.smoothTransition.one_of_one_le (x := 2 - z) (by linarith),
      Real.smoothTransition.one_of_one_le (x := 2 + z) (by linarith), mul_one]
  eq_zero z hz := by
    rcases le_abs'.1 hz with h | h
    · rw [stepCutoff, Real.smoothTransition.zero_of_nonpos (x := 2 + z) (by linarith),
        mul_zero]
    · rw [stepCutoff, Real.smoothTransition.zero_of_nonpos (x := 2 - z) (by linarith),
        zero_mul]
  mem_Icc z :=
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (mul_one 1)⟩

end Euler.BoundaryBlowup
