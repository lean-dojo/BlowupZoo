/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Lp.Translation.Basic
public import Euler.Analysis.Parameters.Sobolev.Algebra.Linear

/-!
# Continuous paths and mixed translations in supported cylinder L²

`Supported period V S hS` is the closed subspace of cylinder L² fields supported in `S × T`.
Inclusion and projection onto it act on continuous L² paths. Projected translations form globally
defined parameter families, and whenever a translated compact support lies in the target region the
projection is the identity, so these families agree there with the mixed translations.

## Main definitions

* `Supported`: cylinder L² fields supported in the spatial set `S × T`
* `includePath`: inclusion of supported paths into cylinder L² paths
* `projectPath`: projection of each ordinary L² value to the fixed supported subspace
* `translatedData`: mixed translation followed by projection onto the supported space
* `translatedForcing`: mixed translation of a forcing path followed by projection onto the supported
  space

## Main results

* `includePath_norm`: time-path inclusion is a contraction (indeed an isometry)
* `projectPath_norm`: supported projection is a contraction also in the uniform time norm
* `project_include`: projecting an already supported continuous path fixes it
* `translatedData_eq_intoLarger`: on the allowed translation neighborhood, projected data are exact
  translations
* `translatedForcing_eq_intoLarger`: the same exact identity holds for whole continuous forcing
  paths
* `translatedData_contDiff`: smoothness is inherited from the true ordinary L² translation orbit
* `translatedForcing_contDiff`: uniform-time orbit smoothness is preserved by the fixed support
  projection

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpCylinderPaths

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpSupportedSubspace
  Euler.LpCylinderTranslation Euler.LpSupportedTranslation Euler.ParameterWordGevrey
open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]

/-- Cylinder L² fields supported in the spatial set `S × T`. -/
abbrev Supported (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : Set ℝ^3) (hS : MeasurableSet S) :=
  supportedSpace (V := V) (liftMeasure period) (spatialSet period S)
      (spatialSet_measurable period S hS)

variable {K V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (S : Set ℝ^3) (hS : MeasurableSet S)

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (CylinderL2 period V) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (CylinderL2 period V) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (Supported period V S hS) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (Supported period V S hS) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,CylinderL2 period V) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,CylinderL2 period V) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,Supported period V S hS) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,Supported period V S hS) := inferInstance

/-- Inclusion of supported paths into cylinder L² paths. -/
@[expose] def includePath : C(K,Supported period V S hS) →L[ℝ] C(K,CylinderL2 period V) :=
  (Supported period V S hS).subtypeL.compLeftContinuous ℝ K

/-- Projection of each ordinary L² value to the fixed supported subspace. -/
@[expose] def projectPath : C(K,CylinderL2 period V) →L[ℝ] C(K,Supported period V S hS) :=
  (projection (liftMeasure period) (spatialSet period S)
      (spatialSet_measurable period S hS)).compLeftContinuous ℝ K

omit [CompactSpace K] in
/-- Pointwise formula for path inclusion. -/
@[simp] theorem includePath_apply (f : C(K, Supported period V S hS)) (t : K) :
    includePath period S hS f t = (f t : CylinderL2 period V) := by rfl

omit [CompactSpace K] in
/-- Pointwise formula for path projection. -/
@[simp] theorem projectPath_apply (f : C(K, CylinderL2 period V)) (t : K) :
    projectPath period S hS f t =
      projection (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS)
      (f t) := by rfl

/-- Time-path inclusion is a contraction (indeed an isometry). -/
private theorem includePath_norm : ‖includePath (K := K) (V := V) period S hS‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).2
  intro t
  exact f.norm_coe_le_norm t

/-- Supported projection is a contraction also in the uniform time norm. -/
private theorem projectPath_norm : ‖projectPath (K := K) (V := V) period S hS‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).2
  intro t
  exact (cutoff_norm (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS)
      (f t)).trans (f.norm_coe_le_norm t)

omit [CompactSpace K] in
/-- Projecting an already supported continuous path fixes it. -/
theorem project_include (f : C(K, Supported period V S hS)) :
    projectPath period S hS (includePath period S hS f) = f := by
  apply ContinuousMap.ext
  intro t
  exact projection_supported (liftMeasure period) (spatialSet period S)
      (spatialSet_measurable period S hS) (f t)

/-- Mixed translation followed by projection onto the supported space. -/
def translatedData (u : CylinderL2 period V) (a : LiftTangent) : Supported period V S hS :=
  projection (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS)
      (translate period a u)

/-- Mixed translation of a forcing path followed by projection onto the supported space. -/
def translatedForcing (f : C(K, CylinderL2 period V)) (a : LiftTangent) :
    C(K,Supported period V S hS) :=
  projectPath period S hS (pathTranslate period a f)

/-- On the allowed translation neighborhood, projected data are exact translations. -/
theorem translatedData_eq_intoLarger (S₀ : Set ℝ^3) (hS₀ : MeasurableSet S₀)
    (u : Supported period V S₀ hS₀) (a : LiftTangent)
    (ha : shiftedSet a.1 S₀ ⊆ S) :
    translatedData period S hS (u : CylinderL2 period V) a =
      Euler.LpCylinderTranslation.intoLarger period a S₀ S hS₀ hS ha u := by
  exact projection_supported (liftMeasure period) (spatialSet period S)
      (spatialSet_measurable period S hS)
          (Euler.LpCylinderTranslation.intoLarger period a S₀ S hS₀ hS ha u)

omit [CompactSpace K] in
/-- The same exact identity holds for whole continuous forcing paths. -/
theorem translatedForcing_eq_intoLarger (S₀ : Set ℝ^3) (hS₀ : MeasurableSet S₀)
    (f : C(K, Supported period V S₀ hS₀)) (a : LiftTangent)
    (ha : shiftedSet a.1 S₀ ⊆ S) :
    translatedForcing period S hS (includePath period S₀ hS₀ f) a =
      (Euler.LpCylinderTranslation.intoLarger period a S₀ S hS₀ hS
        ha).toContinuousLinearMap.compLeftContinuous ℝ K f := by
  apply ContinuousMap.ext
  intro t
  exact translatedData_eq_intoLarger period S hS S₀ hS₀ (f t) a ha

/-- Smoothness is inherited from the true ordinary L² translation orbit. -/
theorem translatedData_contDiff (u : CylinderL2 period V)
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate period a u)) :
    ContDiff ℝ ∞ (translatedData period S hS u) := by
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := CylinderL2 period V)
    (F := Supported period V S hS)
        (projection (liftMeasure period) (spatialSet period S)
            (spatialSet_measurable period S hS))).comp hu

/-- Uniform-time orbit smoothness is preserved by the fixed support projection. -/
theorem translatedForcing_contDiff (f : C(K, CylinderL2 period V))
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a f)) :
    ContDiff ℝ ∞ (translatedForcing period S hS f) := by
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := C(K,CylinderL2 period V))
    (F := C(K,Supported period V S hS)) (projectPath period S hS)).comp hf

variable {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (q : ℕ)

/-- Support projection does not increase the mixed initial-data derivative blocks. -/
theorem translatedData_block_le (u : CylinderL2 period V)
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate period a u)) (n : ℕ) (a : LiftTangent) :
    block directions q (translatedData period S hS u) n a ≤
      block directions q (fun b : LiftTangent ↦ translate period b u) n a :=
  block_comp_clm_le_of_norm_le_one directions q
    (projection (V := V) (liftMeasure period) (spatialSet period S)
      (spatialSet_measurable period S hS))
    (projection_norm (V := V) (liftMeasure period) (spatialSet period S)
      (spatialSet_measurable period S hS))
    (fun b : LiftTangent ↦ translate period b u) hu n a

/-- Support projection does not increase the mixed forcing derivative blocks. -/
theorem translatedForcing_block_le (f : C(K, CylinderL2 period V))
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a f))
    (n : ℕ) (a : LiftTangent) :
    block directions q (translatedForcing period S hS f) n a ≤
      block directions q (fun b : LiftTangent ↦ pathTranslate period b f) n a :=
  block_comp_clm_le_of_norm_le_one directions q (projectPath (K := K) (V := V) period S hS)
    (projectPath_norm (K := K) (V := V) period S hS)
    (fun b : LiftTangent ↦ pathTranslate period b f) hf n a

/-- Inclusion does not increase the fixed-`Hq` blocks. -/
theorem includePath_block_le (u : LiftTangent → C(K, Supported period V S hS))
    (hu : ContDiff ℝ ∞ u) (n : ℕ) (a : LiftTangent) :
    block directions q (fun b ↦ includePath period S hS (u b)) n a ≤ block directions q u n a :=
  block_comp_clm_le_of_norm_le_one directions q (includePath (K := K) (V := V) period S hS)
    (includePath_norm (K := K) (V := V) period S hS) u hu n a

end Euler.LpCylinderPaths
