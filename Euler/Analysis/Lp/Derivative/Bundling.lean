/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Lp.Derivative.Map

/-!
# Bundled currying of derivative fields

Currying an `Lᵖ` field of derivatives `D(x) ∈ P →L V` into the operator `a ↦ D(·) a` is a linear map
of norm at most one, for `1 ≤ p`. It is the bundled form of `Euler.Analysis.Lp.Derivative.Map`, used
to identify Fréchet derivatives of translation orbits.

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

/-- The same pointwise evaluation, bundled in the derivative-field argument. -/
@[expose] def derivativeBundling : Lp (P →L[ℝ] V) p μ →L[ℝ] (P →L[ℝ] Lp V p μ) :=
  ((ContinuousLinearMap.apply ℝ V).compLpL₂ p μ).flip

/-- The bundled derivative map sends `D` to the derivative map of `D`. -/
@[simp] theorem derivativeBundling_apply (D : Lp (P →L[ℝ] V) p μ) :
    derivativeBundling μ D = derivativeMap μ D := by rfl

/-- Currying of derivative fields has norm at most one. -/
theorem derivativeBundling_norm_le_one :
    ‖derivativeBundling (P := P) (V := V) (p := p) μ‖ ≤ 1 :=
  (derivativeBundling (P := P) (V := V) (p := p) μ).opNorm_le_bound zero_le_one (fun D ↦ by
    change ‖derivativeMap μ D‖ ≤ 1 * ‖D‖
    simpa only [one_mul] using derivativeMap_norm_le μ D)

end Euler.LpDerivative
