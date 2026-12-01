/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Smooth.Flow.Deformation.Volume
public import Euler.Analysis.Fields.Tower.Physical.Continuity

/-!
# Inverse flows of determinant-one maps

The inverse of a differentiable bijection of `ℝ³` with Jacobian determinant one preserves
Lebesgue measure. For a continuous family of such maps, the inverses form a continuous path
in `C(ℝ³, ℝ³)` of measure-preserving maps, so composition with them preserves `L²` norms.

## Main definitions

* `Euler.FlowL2Transport.inversePath`: the inverse maps as a continuous path.

## Main results

* `Euler.FlowL2Transport.inverse_measurePreserving`: the inverse preserves Lebesgue measure.
* `Euler.FlowL2Transport.inversePath_measurePreserving`: each map of the path does.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.FlowL2Transport

open Set MeasureTheory

/-- The inverse of a differentiable bijection with Jacobian determinant one preserves
Lebesgue measure. -/
private theorem inverse_measurePreserving (X Y : ℝ^3 → ℝ^3)
    (F : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3)
    (hX : ∀ x, HasFDerivAt X (F x) x)
    (hYX : Function.LeftInverse Y X) (hXY : Function.RightInverse Y X)
    (hdet : ∀ x, (F x).det = 1) :
    MeasurePreserving Y volume volume := by
  have hXc : Continuous X := continuous_iff_continuousAt.mpr (fun x ↦ (hX x).continuousAt)
  -- A continuous injection of `ℝ³` is a measurable embedding (Lusin–Souslin), so its inverse is
  -- measurable.
  have hYm : Measurable Y :=
    (hXc.measurableEmbedding hYX.injective).measurable_comp_iff.mp
      (by simpa only [hXY.comp_eq_id] using measurable_id)
  let e : ℝ^3 ≃ᵐ ℝ^3 := ⟨⟨X, Y, hYX, hXY⟩, hXc.measurable, hYm⟩
  have hm : MeasurePreserving e volume volume :=
    Euler.DeformationVolume.measurePreserving_of_det_one volume X F hX
      ⟨hYX.injective, hXY.surjective⟩ hdet
  exact MeasurePreserving.symm e hm

variable {K E : Type*} [TopologicalSpace K] [NormedAddCommGroup E]
  (X Y : K → ℝ^3 → ℝ^3) (F : K → ℝ^3 → ℝ^3 →L[ℝ] ℝ^3)
  (hX : ∀ t x, HasFDerivAt (X t) (F t x) x)
  (hYX : ∀ t, Function.LeftInverse (Y t) (X t))
  (hXY : ∀ t, Function.RightInverse (Y t) (X t))
  (hY : Continuous (Function.uncurry Y)) (hdet : ∀ t x, (F t x).det = 1)

/-- The inverse flow maps `t ↦ Y t`, as a continuous path in `C(ℝ³, ℝ³)`. -/
@[expose] def inversePath : C(K, C(ℝ^3, ℝ^3)) :=
  (⟨Function.uncurry Y, hY⟩ : C(K × ℝ^3, ℝ^3)).curry

include hX hYX hXY hY hdet in
/-- Each inverse flow map preserves Lebesgue measure. -/
theorem inversePath_measurePreserving (t : K) :
    MeasurePreserving (inversePath Y hY t) volume volume :=
  inverse_measurePreserving (X t) (Y t) (F t) (hX t) (hYX t) (hXY t) (hdet t)

end Euler.FlowL2Transport
