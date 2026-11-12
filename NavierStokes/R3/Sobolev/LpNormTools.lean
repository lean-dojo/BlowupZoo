/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Comparison.Setup
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Real-valued whole-space `Lᵖ` norms

Mathlib supplies the real-valued norm operations. The squared real `L²` norm
is the whole-space energy, and the `Lᵖ` norm is monotone under pointwise norm
domination by an `Lᵖ` function with a possibly different codomain.

## Main results

* `lpNorm_two_sq_eq_l2Sq`: the squared real `L²` norm is the energy.
* `lpNorm_mono_of_norm_le_ae`: monotonicity of the `Lᵖ` norm.
-/


noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NavierStokesR3.LpNormTools

open ProblemStatement Comparison

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- The `Lᵖ` norm is monotone under an almost everywhere pointwise bound. -/
private theorem lpNorm_mono_of_norm_le_ae {p : ℝ≥0∞} {f : ℝ^3 → E} {g : ℝ^3 → F}
    (hg : MemLp g p volume) (hfg : ∀ᵐ x ∂volume, ‖f x‖ ≤ ‖g x‖) :
    comparisonLpNorm p f ≤ comparisonLpNorm p g := by
  by_cases hf : AEStronglyMeasurable f volume
  · exact ENNReal.toReal_mono hg.eLpNorm_lt_top.ne (eLpNorm_mono_ae hf hfg)
  · simp [comparisonLpNorm, hf]

/-- The `Lᵖ` norm is monotone under a pointwise bound. -/
theorem lpNorm_mono_of_norm_le {p : ℝ≥0∞} {f : ℝ^3 → E} {g : ℝ^3 → F}
    (hg : MemLp g p volume) (hfg : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    comparisonLpNorm p f ≤ comparisonLpNorm p g :=
  lpNorm_mono_of_norm_le_ae hg (Filter.Eventually.of_forall hfg)

/-- Squaring the real `L²` norm recovers energy in any normed codomain;
neither an inner product nor a bundled `L²` representative is needed. -/
theorem lpNorm_two_sq_eq_l2Sq {f : ℝ^3 → E} (hf : AEStronglyMeasurable f volume) :
    comparisonLpNorm 2 f ^ 2 = l2Sq f := by
  rw [comparisonLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf]
  norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg (fun x ↦ sq_nonneg ‖f x‖))]
  norm_num [l2Sq]

/-- Energy determines the nonnegative real `L²` norm. -/
theorem lpNorm_two_eq_sqrt_l2Sq {f : ℝ^3 → E} (hf : AEStronglyMeasurable f volume) :
    comparisonLpNorm 2 f = Real.sqrt (l2Sq f) := by
  rw [← lpNorm_two_sq_eq_l2Sq hf, Real.sqrt_sq lpNorm_nonneg]

end NavierStokesR3.LpNormTools
