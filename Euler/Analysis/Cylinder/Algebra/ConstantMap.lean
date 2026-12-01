/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Lp.Translation.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Constant bounded maps on cylinder L² fields

A bounded linear map `L : E → F` acts on `L²(ℝ³ × T; E)` pointwise, with norm at most `‖L‖`, and on
continuous paths of such fields. The action commutes with translations, so smooth translation orbits
are preserved.

## Main definitions

* `map`: the pointwise action `u ↦ L ∘ u` of a bounded linear map on cylinder L² classes
* `pathMap`: the pointwise action applied at every time of a continuous path of cylinder L² fields

## Main results

* `map_ae`: the pointwise action is represented almost everywhere by `x ↦ L (u x)`
* `map_norm`: `‖map L‖ ≤ ‖L‖`
* `map_comp`: the pointwise action is multiplicative: `map (L ∘ M) = map L ∘ map M`
* `map_translation`: the pointwise action commutes with translation
* `pathMap_norm`: `‖pathMap L‖ ≤ ‖L‖` in the sup norm over the parameter space
* `pathMap_translation`: the path action commutes with translation of paths
* `pathMap_orbit_contDiff`: if the translation orbit `a ↦ τ_a u` of a path is smooth, so is the
  orbit of `pathMap L u`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderConstantMap

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The pointwise action `u ↦ L ∘ u` of a bounded linear map on cylinder L² classes. -/
@[expose] def map (L : E →L[ℝ] F) : CylinderL2 period E →L[ℝ] CylinderL2 period F :=
  L.compLpL 2 (liftMeasure period)

/-- The pointwise action is represented almost everywhere by `x ↦ L (u x)`. -/
theorem map_ae (L : E →L[ℝ] F) (u : CylinderL2 period E) :
    map period L u =ᵐ[liftMeasure period] fun x ↦ L (u x) := L.coeFn_compLpL u

/-- `‖map L‖ ≤ ‖L‖`. -/
theorem map_norm (L : E →L[ℝ] F) : ‖map period L‖ ≤ ‖L‖ := L.norm_compLpL_le

/-- The pointwise action is multiplicative: `map (L ∘ M) = map L ∘ map M`. -/
theorem map_comp (L : F →L[ℝ] G) (M : E →L[ℝ] F) :
    map period (L.comp M) = (map period L).comp (map period M) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [map_ae period (L.comp M) u,map_ae period L (map period M u),map_ae period M u]
    with x hl hr hm
  exact hl.trans ((congrArg L hm).symm.trans hr.symm)

/-- The pointwise action commutes with translation. -/
theorem map_translation (L : E →L[ℝ] F) (a : LiftTangent) (u : CylinderL2 period E) :
    map period L (translate period a u) = translate period a (map period L u) := by
  apply Lp.ext
  filter_upwards [map_ae period L (translate period a u),translate_ae period a u,
    translate_ae period a (map period L u),
    (measurePreserving_translation period (coveringMap period a)).quasiMeasurePreserving.ae
      (map_ae period L u)] with x hl hu hr hm
  exact hl.trans ((congrArg L hu).trans (hm.symm.trans hr.symm))

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The pointwise action applied at every time of a continuous path of cylinder L² fields. -/
@[expose] def pathMap (L : E →L[ℝ] F) : C(K,CylinderL2 period E) →L[ℝ] C(K,CylinderL2 period F) :=
  (map period L).compLeftContinuous ℝ K

omit [CompactSpace K] in
/-- The path map acts pointwise in time. -/
@[simp] theorem pathMap_apply (L : E →L[ℝ] F) (u : C(K, CylinderL2 period E)) (t : K) :
    pathMap period L u t = map period L (u t) := by rfl

/-- `‖pathMap L‖ ≤ ‖L‖` in the sup norm over the parameter space. -/
theorem pathMap_norm (L : E →L[ℝ] F) : ‖pathMap (K := K) period L‖ ≤ ‖L‖ := by
  apply opNorm_le_bound _ (norm_nonneg L)
  intro u
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg L) (norm_nonneg u))).2
  intro t
  exact ((map period L).le_opNorm (u t)).trans
    ((mul_le_mul_of_nonneg_right (map_norm period L) (norm_nonneg (u t))).trans
      (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm t) (norm_nonneg L)))

omit [CompactSpace K] in
/-- The path action commutes with translation of paths. -/
theorem pathMap_translation (L : E →L[ℝ] F) (a : LiftTangent) (u : C(K, CylinderL2 period E)) :
    pathMap period L (pathTranslate period a u) = pathTranslate period a (pathMap period L u) := by
  apply ContinuousMap.ext
  intro t
  exact map_translation period L a (u t)

/-- If the translation orbit `a ↦ τ_a u` of a path is smooth, so is the orbit of `pathMap L u`. -/
theorem pathMap_orbit_contDiff (L : E →L[ℝ] F) (u : C(K, CylinderL2 period E))
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a u)) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a (pathMap period L u)) := by
  have he : (fun a : LiftTangent ↦ pathTranslate period a (pathMap period L u)) =
      (fun a ↦ pathMap period L (pathTranslate period a u)) :=
    funext (fun a ↦ (pathMap_translation period L a u).symm)
  rw [he]
  exact (pathMap period L).contDiff.comp hu

end Euler.CylinderConstantMap
