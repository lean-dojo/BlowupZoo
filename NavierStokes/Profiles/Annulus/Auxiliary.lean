/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Analysis.Parametric.Extension.RadialExtension
import NavierStokes.Profiles.Radial.Primitives.Transport

/-!
# Smooth auxiliary fields for an annulus

A field that is smooth only on an open positive annulus can be replaced by a globally smooth
auxiliary field that agrees with it there, by composing with a smooth clamp of the radius. The
clamp does not preserve absolute histories from the axis, so edits made to the auxiliary field
are moved back to the original field by adding the difference only: where the edit leaves the
auxiliary field unchanged the transplant is the original field, and where the original and
auxiliary fields agree it is the edited field.

## Main definitions

* `positiveMap`: a smooth positive map equal to the identity on `X ≥ a`.
* `transplant`: the original field plus the difference between an edit and the auxiliary field.

## Main results

* `positiveMap_contDiff`, `positiveMap_eq`, `positiveMap_pos`: the clamp is smooth, the identity
  on `X ≥ a` and positive.
* `transplant_outside`, `transplant_inside`: the two identities of the transplant.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace NavierStokes.AnnularAuxiliary

/-- A smooth map equal to the identity on `X ≥ a` and positive everywhere, obtained by clamping
below `a`. -/
noncomputable def positiveMap (a X : ℝ) : ℝ :=
  a + TransportPrimitive.cutoff (a / 2) a X * (X - a)

/-- The clamping map is smooth. -/
theorem positiveMap_contDiff (a : ℝ) : ContDiff ℝ ∞ (positiveMap a) :=
  contDiff_const.add ((TransportPrimitive.cutoff_contDiff _ _).mul
    (contDiff_id.sub contDiff_const))

/-- The clamping map is the identity on `X ≥ a`. -/
theorem positiveMap_eq {a X : ℝ} (ha : 0 < a) (hX : a ≤ X) : positiveMap a X = X := by
  rw [positiveMap, TransportPrimitive.cutoff_one (by linarith) hX]
  ring

/-- The clamping map is positive for `a > 0`. -/
theorem positiveMap_pos {a : ℝ} (ha : 0 < a) (X : ℝ) : 0 < positiveMap a X := by
  by_cases hX : X ≤ a / 2
  · rw [positiveMap, TransportPrimitive.cutoff_zero (by linarith) hX, zero_mul, add_zero]
    exact ha
  · by_cases hXa : a ≤ X
    · rw [positiveMap_eq ha hXa]
      exact ha.trans_le hXa
    · have hc := (TransportPrimitive.cutoff_mem_Icc (a / 2) a X).2
      have hm := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (le_of_not_ge hXa))
      dsimp [positiveMap]
      nlinarith

section Transplant

variable {α E : Type*} [AddCommGroup E]

/-- The original field `base` plus the edit `replacement - aux`. The original field carries the
history between the axis and the edit window. -/
noncomputable def transplant (base aux replacement : α → E) (x : α) : E :=
  base x + (replacement x - aux x)

/-- Where the edit leaves the auxiliary field unchanged, the transplant is the original field. -/
theorem transplant_outside {base aux replacement : α → E} {x : α}
    (hx : replacement x = aux x) : transplant base aux replacement x = base x := by
  simp only [transplant, hx, sub_self, add_zero]

/-- Where the original and auxiliary fields agree, the transplant is the edited field. -/
theorem transplant_inside {base aux replacement : α → E} {x : α}
    (hx : base x = aux x) : transplant base aux replacement x = replacement x := by
  rw [transplant, hx]
  abel

end Transplant

end NavierStokes.AnnularAuxiliary
