/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Angle.Primitive.Basic
public import Euler.Analysis.Cylinder.Lp.Translation.Orbit

/-!
# Mixed-word and time estimates for the angular primitive

The angular primitive commutes with mixed translations and with time differentiation, so it
satisfies the same-radius mixed-word estimates with the factor `P`.

## Main definitions

* `pathPrimitive`: the angular primitive acting pointwise on continuous paths

## Main results

* `primitive_hasDerivWithinAt`: the primitive commutes with derivatives within a set
* `primitive_mixed_translation`: the primitive commutes with mixed translations
* `pathPrimitive_norm`: the path primitive has operator norm at most `P`
* `pathPrimitive_block_bound`: the angular operation preserves the same fixed base order and radius
  in the true time supremum

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderAnglePrimitive

open Set MeasureTheory Euler.LiftedGradientSpace Euler.ParameterWordGevrey
  Euler.LpCylinderTranslation
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]

/-- The primitive commutes with derivatives within a set. -/
theorem primitive_hasDerivWithinAt (s : Set ℝ) (t : ℝ) (u : ℝ → LiftL2 P)
    (ut : LiftL2 P) (hu : HasDerivWithinAt u ut s t) :
    HasDerivWithinAt (fun r ↦ primitive P (u r)) (primitive P ut) s t :=
  (primitive P).hasFDerivAt.comp_hasDerivWithinAt t hu

/-- The primitive commutes with mixed translations. -/
theorem primitive_mixed_translation (a : LiftTangent) (u : LiftL2 P) :
    primitive P (translate P a u) = translate P a (primitive P u) :=
  primitive_translation P _ u

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,LiftL2 P) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,LiftL2 P) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (C(K,LiftL2 P) →L[ℝ] C(K,LiftL2 P)) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (C(K,LiftL2 P) →L[ℝ] C(K,LiftL2 P)) := inferInstance

/-- The angular primitive acting pointwise on continuous paths. -/
@[expose] def pathPrimitive : C(K,LiftL2 P) →L[ℝ] C(K,LiftL2 P) :=
  (primitive P).compLeftContinuous ℝ K

omit [CompactSpace K] in
/-- Pointwise formula for the path primitive. -/
@[simp] theorem pathPrimitive_apply (u : C(K, LiftL2 P)) (t : K) :
    pathPrimitive P u t = primitive P (u t) := by rfl

/-- The path primitive has operator norm at most `P`. -/
private theorem pathPrimitive_norm : ‖pathPrimitive (K := K) P‖ ≤ P := by
  have hP : 0 ≤ P := le_of_lt (Fact.out : 0 < P)
  apply ContinuousLinearMap.opNorm_le_bound _ hP
  intro u
  apply (ContinuousMap.norm_le _ (mul_nonneg hP (norm_nonneg u))).mpr
  intro t
  exact ((primitive P).le_of_opNorm_le (primitive_norm P) (u t)).trans
    (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm t) hP)

/-- The angular operation preserves the same fixed base order and radius in the true time supremum.
-/
theorem pathPrimitive_block_bound (directions : ι → X) (q : ℕ)
    (f : X → C(K, LiftL2 P)) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : X) :
    block directions q (fun y ↦ pathPrimitive P (f y)) n x ≤ P*block directions q f n x := by
  have hn : ‖pathPrimitive (K := K) P‖ ≤ P := pathPrimitive_norm P
  exact block_comp_clm_le_of_norm_le (E := C(K,LiftL2 P)) (F := C(K,LiftL2 P))
    directions q (pathPrimitive (K := K) P) hn f hf n x

end Euler.CylinderAnglePrimitive
