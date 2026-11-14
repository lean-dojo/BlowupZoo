/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.IsometricAction.Words
public import Euler.Analysis.Cylinder.Lp.Translation.Orbit

/-!
# Mixed-word invariance on cylinder L² path spaces

Translation of a continuous path of cylinder L² fields is an isometry, so each mixed-word block of a
translated path is independent of the translation. Including continuous paths into time L² changes
each block by exactly the factor `√T`.

## Main definitions

* `pathTranslateIsometry`: translation of continuous paths as a linear isometry

## Main results

* `pathTranslate_norm_map`: translation of a continuous path preserves its sup norm
* `path_block_constant`: the mixed-word block of a translation orbit does not depend on the base
  point

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpCylinderTranslation

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.ParameterWordGevrey
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section Path

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Translation of a continuous path preserves its sup norm. -/
theorem pathTranslate_norm_map (a : LiftTangent) (f : C(K, CylinderL2 P V)) :
    ‖pathTranslate P a f‖ = ‖f‖ := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg f)).2
    intro t
    change ‖translate P a (f t)‖ ≤ ‖f‖
    rw [LinearIsometry.norm_map]
    exact f.norm_coe_le_norm t
  · apply (ContinuousMap.norm_le _ (norm_nonneg (pathTranslate P a f))).2
    intro t
    rw [← (translate P a).norm_map (f t)]
    exact (pathTranslate P a f).norm_coe_le_norm t

/-- Translation of continuous paths as a linear isometry. -/
private def pathTranslateIsometry (a : LiftTangent) :
    C(K,CylinderL2 P V) →ₗᵢ[ℝ] C(K,CylinderL2 P V) where
  toLinearMap := (pathTranslate P a).toLinearMap
  norm_map' := pathTranslate_norm_map P a

/-- The mixed-word block of a translation orbit does not depend on the base point. -/
theorem path_block_constant {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (q : ℕ)
    (f : C(K, CylinderL2 P V)) (hf : ContDiff ℝ ∞ (fun a ↦ pathTranslate P a f)) (n : ℕ)
    (a : LiftTangent) :
    block directions q (fun b ↦ pathTranslate P b f) n a =
      block directions q (fun b ↦ pathTranslate P b f) n 0 :=
  Euler.IsometricAction.block_orbit_constant (X := LiftTangent)
    (E := C(K,CylinderL2 P V)) (ι := ι) (pathTranslateIsometry (K := K) (V := V) P)
    (fun a b u ↦ pathTranslate_add P a b u) (fun u ↦ pathTranslate_zero P u) directions q f hf n a

end Path

end Euler.LpCylinderTranslation
