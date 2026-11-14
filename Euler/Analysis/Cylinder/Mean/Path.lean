/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Mean.Spatial

/-!
# The spatial mean of cylinder paths

The spatial mean acts pointwise on continuous paths with norm at most `P⁻¹ √P`, commutes with
spatial translations and ignores angular ones. Smooth mixed orbits give smooth spatial orbits, and
the mean satisfies same-radius mixed-word estimates.

## Main definitions

* `pathMean`: the spatial mean acting pointwise on continuous paths
* `spatialPathTranslation`: spatial translation acting pointwise on continuous paths

## Main results

* `pathMean_translation`: the path mean turns mixed translations into spatial translations
* `pathMean_norm`: the path mean has operator norm at most `P⁻¹ √P`
* `pathMean_orbit_contDiff`: a smooth mixed orbit gives a smooth spatial orbit of the mean
* `pathMean_block_bound`: mixed-word estimates pass through the path mean

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSpatialMean

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.ParameterWordGevrey
open EulerLpTranslation (L2Space)
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {V K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace K] [CompactSpace K]

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,CylinderL2 P V) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,CylinderL2 P V) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,L2Space V) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,L2Space V) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (C(K,CylinderL2 P V) →L[ℝ] C(K,L2Space V)) :=
  inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (C(K,CylinderL2 P V) →L[ℝ] C(K,L2Space V)) := inferInstance

/-- The spatial mean acting pointwise on continuous paths. -/
@[expose] def pathMean : C(K,CylinderL2 P V) →L[ℝ] C(K,L2Space V) :=
  (mean P).compLeftContinuous ℝ K

omit [CompactSpace K] in
/-- Pointwise formula for the path mean. -/
@[simp] theorem pathMean_apply (p : C(K, CylinderL2 P V)) (t : K) :
    pathMean P p t = mean P (p t) := by rfl

/-- Spatial translation acting pointwise on continuous paths. -/
@[expose] def spatialPathTranslation (a : ℝ^3) : C(K,L2Space V) →L[ℝ] C(K,L2Space V) :=
  (EulerLpTranslation.translation a).toContinuousLinearMap.compLeftContinuous ℝ K

omit [CompactSpace K] in
/-- The path mean turns mixed translations into spatial translations. -/
private theorem pathMean_translation (p : C(K, CylinderL2 P V)) (a : LiftTangent) :
    pathMean P (pathTranslate P a p) = spatialPathTranslation a.1 (pathMean P p) := by
  apply ContinuousMap.ext
  intro t
  exact mean_translate P a (p t)

/-- The path mean has operator norm at most `P⁻¹ √P`. -/
private theorem pathMean_norm : ‖pathMean (K := K) (V := V) P‖ ≤ P⁻¹*Real.sqrt P := by
  have hc : 0 ≤ P⁻¹*Real.sqrt P :=
    mul_nonneg (inv_nonneg.mpr (le_of_lt (Fact.out : 0 < P))) (Real.sqrt_nonneg P)
  apply opNorm_le_bound _ hc
  intro p
  apply (ContinuousMap.norm_le _ (mul_nonneg hc (norm_nonneg p))).mpr
  intro t
  exact ((mean (V := V) P).le_of_opNorm_le (mean_norm P) (p t)).trans
    (mul_le_mul_of_nonneg_left (p.norm_coe_le_norm t) hc)

/-- A smooth mixed orbit gives a smooth spatial orbit of the mean. -/
theorem pathMean_orbit_contDiff (p : C(K, CylinderL2 P V))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p)) :
    ContDiff ℝ ∞ (fun a : ℝ^3 ↦ spatialPathTranslation a (pathMean P p)) := by
  have h := (pathMean (K := K) (V := V) P).contDiff.comp
    (hp.comp (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ^3 ↦ (0 : ℝ)))))
  simpa only [Function.comp_def, pathMean_translation, id_eq] using h

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]

/-- Mixed-word estimates pass through the path mean. -/
theorem pathMean_block_bound (directions : ι → X) (q : ℕ)
    (f : X → C(K, CylinderL2 P V)) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : X) :
    block directions q (fun y ↦ pathMean P (f y)) n x ≤
      (P⁻¹*Real.sqrt P)*block directions q f n x :=
  block_comp_clm_le_of_norm_le (E := C(K,CylinderL2 P V)) (F := C(K,L2Space V))
    directions q (pathMean (K := K) (V := V) P) (pathMean_norm P) f hf n x

end Euler.CylinderSpatialMean
