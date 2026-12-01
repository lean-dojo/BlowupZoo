/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Sobolev.Embedding.SpatialEmbedding
public import Euler.Analysis.Cylinder.Angle.Average.Basic

/-!
# The spatial mean on the cylinder

`mean P = P⁻¹ E*`, where `E` is the extension of spatial fields constant in the angle, maps cylinder
L² to spatial L² with norm at most `P⁻¹ √P` and is a left inverse of `E`. It commutes with spatial
translations, removes angular translations and is unchanged by angular averaging. The angular
average of `Euler.Analysis.Cylinder.Angle.Average.Basic` is the cylinder-valued counterpart.

## Main definitions

* `mean`: the spatial mean `P⁻¹ E*`

## Main results

* `embedding_translate`: the constant extension commutes with translations
* `mean_norm`: the mean has operator norm at most `P⁻¹ √P`
* `mean_embedding`: the mean is a left inverse of the constant extension
* `cylinder_translation_inner`: cylinder translation is adjoint to the opposite translation
* `spatial_translation_inner`: spatial translation is adjoint to the opposite translation
* `mean_translate`: the mean commutes with spatial translations and removes angular translations
* `mean_average`: angular averaging does not change the spatial mean

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSpatialMean

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.CylinderSpatialEmbedding Euler.CylinderAngleAverage
open EulerLpTranslation (L2Space)

variable (P : ℝ) [Fact (0 < P)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
/-- The constant extension commutes with translations. -/
theorem embedding_translate (a : LiftTangent) (u : L2Space V) :
    translate P a (embedding P u) = embedding P (EulerLpTranslation.translation a.1 u) := by
  apply Lp.ext
  filter_upwards [translate_ae P a (embedding P u),
    (measurePreserving_translation P (coveringMap P a)).quasiMeasurePreserving.ae (lift_ae P u),
    lift_ae P (EulerLpTranslation.translation a.1 u),
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ^3))
      (ν := (volume : Measure (AddCircle P)))).ae (EulerLpTranslation.translation_ae a.1 u)]
      with z ht hu he hs
  change (translate P a (embedding P u)) z = (embedding P (EulerLpTranslation.translation a.1 u)) z
  rw [ht]
  simp only [embedding_apply]
  rw [hu, he, hs]
  rfl

/-- The spatial mean `P⁻¹ E*`. -/
@[expose] def mean : CylinderL2 P V →L[ℝ] L2Space V := P⁻¹ • (embedding P).adjoint

/-- The mean is `P⁻¹` times the adjoint of the constant extension. -/
@[simp] theorem mean_apply (u : CylinderL2 P V) :
    mean P u = P⁻¹ • (embedding P).adjoint u := by rfl

/-- The mean has operator norm at most `P⁻¹ √P`. -/
theorem mean_norm : ‖mean (V := V) P‖ ≤ P⁻¹*Real.sqrt P := by
  change ‖P⁻¹ • (embedding (V := V) P).adjoint‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Fact.out : 0 < P)),
    LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_left (embedding_norm P) (inv_nonneg.mpr (le_of_lt (Fact.out : 0 < P)))

/-- The mean is a left inverse of the constant extension. -/
theorem mean_embedding (u : L2Space V) : mean P (embedding P u) = u := by
  apply ext_inner_right ℝ
  intro v
  rw [mean_apply, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, embedding_inner,
    ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (Fact.out : 0 < P)), one_mul]

omit [CompleteSpace V] in
/-- Cylinder translation is adjoint to the opposite translation. -/
private theorem cylinder_translation_inner (a : LiftTangent) (u v : CylinderL2 P V) :
    inner ℝ (translate P a u) v = inner ℝ u (translate P (-a) v) := by
  have h := (translate P a).inner_map_map u (translate P (-a) v)
  rw [translate_add, add_neg_cancel, translate_zero] at h
  exact h

omit [Fact (0 < P)] [CompleteSpace V] in
/-- Spatial translation is adjoint to the opposite translation. -/
private theorem spatial_translation_inner (a : ℝ^3) (u v : L2Space V) :
    inner ℝ (EulerLpTranslation.translation a u) v =
      inner ℝ u (EulerLpTranslation.translation (-a) v) := by
  have h :=
      (EulerLpTranslation.translation a).inner_map_map u (EulerLpTranslation.translation (-a) v)
  rw [EulerLpTranslation.translation_add, add_neg_cancel, EulerLpTranslation.translation_zero] at h
  exact h

/-- The mean commutes with spatial translations and removes angular translations. -/
theorem mean_translate (a : LiftTangent) (u : CylinderL2 P V) :
    mean P (translate P a u) = EulerLpTranslation.translation a.1 (mean P u) := by
  apply ext_inner_right ℝ
  intro v
  rw [mean_apply, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    cylinder_translation_inner, embedding_translate, spatial_translation_inner]
  change P⁻¹*inner ℝ u (embedding P (EulerLpTranslation.translation (-a.1) v)) =
    inner ℝ (P⁻¹ • (embedding P).adjoint u) (EulerLpTranslation.translation (-a.1) v)
  rw [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]

/-- Angular averaging does not change the spatial mean. -/
theorem mean_average (u : CylinderL2 P V) : mean P (average P u) = mean P u := by
  change mean P (P⁻¹ • (∫ s in (0 : ℝ)..P, angleCurve P u s)) = _
  rw [map_smul, ← (mean (V := V) P).intervalIntegral_comp_comm
    ((angleCurve_continuous P u).intervalIntegrable 0 P)]
  have he : (fun s : ℝ ↦ mean P (angleCurve P u s)) = fun _ : ℝ ↦ mean P u := by
    funext s
    change mean P (translate P (0,s) u) = _
    rw [mean_translate, EulerLpTranslation.translation_zero]
  rw [he, intervalIntegral.integral_const]
  simp only [sub_zero, smul_smul, inv_mul_cancel₀ (ne_of_gt (Fact.out : 0 < P)), one_smul]

end Euler.CylinderSpatialMean
