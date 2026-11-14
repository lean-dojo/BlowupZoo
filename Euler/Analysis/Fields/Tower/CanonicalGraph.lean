/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Fields.Tower.Representative
public import Euler.Analysis.Fields.Tower.Graph.Basic

/-!
# Canonical graph restrictions of field towers

For a continuous phase `θ`, the graph restriction `x ↦ ∂_w A(t, x, θ(x))` of every derivative
word is a continuous path in `L²(ℝ³)`. Using the pointwise representative `pointField` fixes the
smooth representative once and for all, so the graph restrictions need no extra representative
or regularity data.

## Main definitions

* `Euler.AllOrderCorrectionData.FieldTower.canonicalGraphWordPath`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.AllOrderCorrectionData.FieldTower

section Canonical

open Set MeasureTheory Euler.CylinderSobolev
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)]
  (A : Euler.AllOrderCorrectionData.FieldTower P T)
  (θ : ℝ^3 → AddCircle P) (hθ : Continuous θ)

/-- The graph restriction `x ↦ ∂_w A.pointField(t, x, θ(x))`, as a continuous path in `L²(ℝ³)`. -/
@[expose] def canonicalGraphWordPath (n : ℕ) (w : Fin n → Fin 4) :
    C(Icc (0 : ℝ) T, Lp (ℝ^3) 2 (volume : Measure (ℝ^3))) :=
  A.graphWordPath A.pointField A.pointField_smooth A.pointField_ae θ hθ n w

/-- The canonical graph word path is a.e. the graph restriction of the pointwise derivative. -/
theorem canonicalGraphWordPath_ae (n : ℕ) (w : Fin n → Fin 4) (t : Icc (0 : ℝ) T) :
    (A.canonicalGraphWordPath θ hθ n w t : ℝ^3 → ℝ^3) =ᵐ[volume]
      fun x ↦ iteratedFieldDerivative P w (A.pointField t) (x, θ x) :=
  A.graphWordPath_ae A.pointField A.pointField_smooth A.pointField_ae θ hθ n w t

end Canonical

end Euler.AllOrderCorrectionData.FieldTower
