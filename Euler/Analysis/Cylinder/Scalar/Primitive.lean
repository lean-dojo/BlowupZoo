/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Parameters.Sobolev.Algebra.Linear

public import Euler.Analysis.Cylinder.Algebra.ConstantMap
public import Euler.Analysis.Cylinder.Angle.Primitive.Basic
public import Euler.Analysis.Parameters.Sobolev.Summation.Blocks

/-!
# The scalar angular primitive on cylinder L²

Scalar fields embed in vector fields through the unit vector `e₀`, and the inner product with `e₀`
is a norm-one left inverse. Conjugating the vector angular primitive by this pair gives the scalar
primitive used for the pressure. It commutes with mixed translations and satisfies the fixed-Hq
mixed-word bound with no loss of radius.

## Main definitions

* `unitVector`: the unit vector `e₀` of ℝ³
* `scalarEmbed`: the embedding `r ↦ r e₀`
* `scalarProject`: the projection `v ↦ ⟪e₀, v⟫`
* `embed`: the embedding of scalar cylinder fields into vector fields
* `project`: the projection of vector cylinder fields onto scalar fields
* `primitive`: the scalar angular primitive, obtained by conjugating the vector primitive
* `pathPrimitive`: the scalar primitive acting pointwise on continuous paths

## Main results

* `unitVector_norm`: the vector `e₀` has norm one
* `scalarEmbed_norm`: the scalar embedding has norm one
* `scalarProject_norm`: the scalar projection has norm one
* `primitive_norm`: the scalar primitive has operator norm at most `P`
* `primitive_translation`: the scalar primitive commutes with mixed translations
* `pathPrimitive_norm`: the scalar path primitive has operator norm at most `P`
* `pathPrimitive_translation`: the scalar path primitive commutes with mixed path translations
* `pathPrimitive_orbit_contDiff`: the scalar path primitive preserves smooth orbits

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderScalarPrimitive

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.CylinderConstantMap Euler.ParameterWordGevrey
open scoped ContDiff

/-- The unit vector `e₀` of ℝ³. -/
@[expose] def unitVector : ℝ^3 := EuclideanSpace.single 0 1

/-- The vector `e₀` has norm one. -/
theorem unitVector_norm : ‖unitVector‖ = 1 := by simp [unitVector]

/-- The embedding `r ↦ r e₀`. -/
@[expose] def scalarEmbed : ℝ →L[ℝ] ℝ^3 := toSpanSingleton ℝ unitVector
/-- The projection `v ↦ ⟪e₀, v⟫`. -/
@[expose] def scalarProject : ℝ^3 →L[ℝ] ℝ := innerSL ℝ unitVector

/-- The scalar embedding has norm one. -/
theorem scalarEmbed_norm : ‖scalarEmbed‖ = 1 := by
  rw [scalarEmbed,norm_toSpanSingleton,unitVector_norm]

/-- The scalar projection has norm one. -/
theorem scalarProject_norm : ‖scalarProject‖ = 1 := by
  rw [scalarProject,innerSL_apply_norm,unitVector_norm]

/-- The projection is a left inverse of the embedding. -/
@[simp] theorem project_embed (r : ℝ) : scalarProject (scalarEmbed r) = r := by
  change ⟪unitVector,r • unitVector⟫_ℝ = r
  rw [inner_smul_right,real_inner_self_eq_norm_sq,unitVector_norm,one_pow,mul_one]

variable (period : ℝ) [Fact (0 < period)]

/-- The embedding of scalar cylinder fields into vector fields. -/
@[expose] def embed : CylinderL2 period ℝ →L[ℝ] LiftL2 period :=
  Euler.CylinderConstantMap.map period scalarEmbed
/-- The projection of vector cylinder fields onto scalar fields. -/
@[expose] def project : LiftL2 period →L[ℝ] CylinderL2 period ℝ :=
  Euler.CylinderConstantMap.map period scalarProject

/-- The field embedding has norm at most one. -/
private theorem embed_norm : ‖embed period‖ ≤ 1 :=
  (map_norm period scalarEmbed).trans_eq scalarEmbed_norm

/-- The field projection has norm at most one. -/
private theorem project_norm : ‖project period‖ ≤ 1 :=
  (map_norm period scalarProject).trans_eq scalarProject_norm

/-- The scalar angular primitive, obtained by conjugating the vector primitive. -/
@[expose] def primitive : CylinderL2 period ℝ →L[ℝ] CylinderL2 period ℝ :=
  (project period).comp ((Euler.CylinderAnglePrimitive.primitive period).comp (embed period))

/-- The scalar primitive has operator norm at most `P`. -/
private theorem primitive_norm : ‖primitive period‖ ≤ period := by
  have hP : 0 < period := Fact.out
  apply opNorm_le_bound _ hP.le
  intro u
  change ‖project period (Euler.CylinderAnglePrimitive.primitive period (embed period u))‖ ≤
      period*‖u‖
  calc
    _ ≤ ‖Euler.CylinderAnglePrimitive.primitive period (embed period u)‖ :=
      ((project period).le_opNorm _).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (project_norm period) (norm_nonneg _))
    _ ≤
      period*‖embed period u‖ := ((Euler.CylinderAnglePrimitive.primitive period).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (Euler.CylinderAnglePrimitive.primitive_norm period)
          (norm_nonneg _))
    _ ≤ period*‖u‖ := mul_le_mul_of_nonneg_left (((embed period).le_opNorm u).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (embed_norm period) (norm_nonneg u)))
          hP.le

/-- The scalar primitive commutes with mixed translations. -/
private theorem primitive_translation (a : LiftTangent) (u : CylinderL2 period ℝ) :
    primitive period (translate period a u) = translate period a (primitive period u) := by
  change Euler.CylinderConstantMap.map period scalarProject
      (Euler.CylinderAnglePrimitive.primitive period
          (Euler.CylinderConstantMap.map period scalarEmbed
        (translate period a u))) = _
  rw [map_translation]
  have hv : Euler.CylinderAnglePrimitive.primitive period
      (translate period a (Euler.CylinderConstantMap.map period scalarEmbed u)) =
      translate period a
          (Euler.CylinderAnglePrimitive.primitive period
              (Euler.CylinderConstantMap.map period scalarEmbed u)) :=
    Euler.CylinderAnglePrimitive.primitive_translation period (coveringMap period a)
      (Euler.CylinderConstantMap.map period scalarEmbed u)
  rw [hv,map_translation]
  rfl

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (CylinderL2 period ℝ) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (CylinderL2 period ℝ) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,CylinderL2 period ℝ) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,CylinderL2 period ℝ) := inferInstance

/-- The scalar primitive acting pointwise on continuous paths. -/
@[expose] def pathPrimitive : C(K,CylinderL2 period ℝ) →L[ℝ] C(K,CylinderL2 period ℝ) :=
  (primitive period).compLeftContinuous ℝ K

/-- The scalar path primitive has operator norm at most `P`. -/
private theorem pathPrimitive_norm : ‖pathPrimitive (K := K) period‖ ≤ period := by
  have hP : 0 < period := Fact.out
  apply opNorm_le_bound _ hP.le
  intro u
  apply (ContinuousMap.norm_le _ (mul_nonneg hP.le (norm_nonneg u))).2
  intro t
  exact ((primitive period).le_opNorm (u t)).trans
    ((mul_le_mul_of_nonneg_right (primitive_norm period) (norm_nonneg (u t))).trans
      (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm t) hP.le))

omit [CompactSpace K] in
/-- The scalar path primitive commutes with mixed path translations. -/
private theorem pathPrimitive_translation (a : LiftTangent) (u : C(K, CylinderL2 period ℝ)) :
    pathPrimitive period (pathTranslate period a u) =
      pathTranslate period a (pathPrimitive period u) := by
  apply ContinuousMap.ext
  intro t
  exact primitive_translation period a (u t)

/-- The scalar path primitive preserves smooth orbits. -/
theorem pathPrimitive_orbit_contDiff (u : C(K, CylinderL2 period ℝ))
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a u)) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a (pathPrimitive period u)) := by
  have he : (fun a : LiftTangent ↦ pathTranslate period a (pathPrimitive period u)) =
      (fun a ↦ pathPrimitive period (pathTranslate period a u)) :=
    funext (fun a ↦ (pathPrimitive_translation period a u).symm)
  rw [he]
  exact (pathPrimitive period).contDiff.comp hu

/-- The scalar path primitive satisfies the mixed-word bound with the factor `P`. -/
theorem pathPrimitive_block_le {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (q : ℕ)
    (u : C(K, CylinderL2 period ℝ))
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a u))
    (n : ℕ) (a : LiftTangent) :
    block directions q
    (fun b : LiftTangent ↦ pathTranslate period b (pathPrimitive period u)) n a ≤
      period*block directions q (fun b : LiftTangent ↦ pathTranslate period b u) n a := by
  have he : (fun b : LiftTangent ↦ pathTranslate period b (pathPrimitive period u)) =
      (fun b ↦ pathPrimitive period (pathTranslate period b u)) :=
    funext (fun b ↦ (pathPrimitive_translation period b u).symm)
  rw [he]
  exact block_comp_clm_le_of_norm_le (P := LiftTangent) (E := C(K,CylinderL2 period ℝ))
    (F := C(K,CylinderL2 period ℝ)) directions q (pathPrimitive (K := K) period)
    (pathPrimitive_norm (K := K) period) (fun b : LiftTangent ↦ pathTranslate period b u) hu n a

end Euler.CylinderScalarPrimitive
