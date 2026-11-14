/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic.Positivity.Finset

/-!
# Currying a field of derivatives

An `Lᵖ` field of derivatives `D(x) ∈ P →L V` defines a bounded operator `P →L Lᵖ(V)` by evaluating
at a fixed direction, for `1 ≤ p`. Its norm is at most the `Lᵖ` norm of `D`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpDerivative

open MeasureTheory
open scoped ENNReal

variable {X P V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (μ : Measure X) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Evaluate each derivative field on a fixed direction, then exchange the field and direction
arguments. Mathlib's bilinear Lᵖ lift supplies linearity and continuity in both arguments. -/
@[expose] def derivativeMap (D : Lp (P →L[ℝ] V) p μ) : P →L[ℝ] Lp V p μ :=
  ((ContinuousLinearMap.apply ℝ V).compLpL₂ p μ).flip D

/-- The curried operator evaluates the field pointwise almost everywhere. -/
theorem derivativeMap_ae (D : Lp (P →L[ℝ] V) p μ) (a : P) :
    derivativeMap μ D a =ᵐ[μ] fun x ↦ D x a :=
  (ContinuousLinearMap.apply ℝ V a).coeFn_compLp D

/-- The curried operator has norm at most the `Lᵖ` norm of the field. -/
theorem derivativeMap_norm_le (D : Lp (P →L[ℝ] V) p μ) :
    ‖derivativeMap μ D‖ ≤ ‖D‖ := by
  apply (derivativeMap μ D).opNorm_le_bound (norm_nonneg D)
  intro a
  rw [mul_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [derivativeMap_ae μ D a] with x hx
  rw [hx, mul_comm]
  exact (D x).le_opNorm a

end Euler.LpDerivative
