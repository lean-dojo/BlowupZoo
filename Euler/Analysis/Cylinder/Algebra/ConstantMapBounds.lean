/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Parameters.Sobolev.Algebra.Linear

public import Euler.Analysis.Cylinder.Algebra.ConstantMap
public import Euler.Analysis.Parameters.Sobolev.Summation.Blocks

/-! # Derivative-word blocks under constant maps

A constant bounded linear map multiplies every block of translation-derivative norms of a cylinder
path by at most `‖L‖`. So the weighted derivative radius of a path is preserved under constant
linear maps, which is used for the packet fields of the paper.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderConstantMap

open Euler.LiftedGradientSpace Euler.LpCylinderTranslation Euler.ParameterWordGevrey
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {ι : Type*} [Fintype ι]

/-- The derivative block of `pathMap L p` in any family of directions is at most `‖L‖` times that of
`p`. -/
theorem pathMap_block_bound (directions : ι → LiftTangent) (q : ℕ) (L : E →L[ℝ] F)
    (p : C(K, CylinderL2 P E))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p)) (n : ℕ) (a : LiftTangent) :
    block directions q (fun b : LiftTangent ↦ pathTranslate P b (pathMap P L p)) n a ≤
      ‖L‖ * block directions q (fun b : LiftTangent ↦ pathTranslate P b p) n a := by
  have he : (fun b : LiftTangent ↦ pathTranslate P b (pathMap P L p)) =
      pathMap P L ∘ (fun b : LiftTangent ↦ pathTranslate P b p) :=
    funext (fun b ↦ (pathMap_translation P L b p).symm)
  rw [he]
  exact block_comp_clm_le_of_norm_le (P := LiftTangent) (E := C(K,CylinderL2 P E))
    (F := C(K,CylinderL2 P F)) directions q (pathMap (K := K) P L) (pathMap_norm (K := K) P L)
    (fun b : LiftTangent ↦ pathTranslate P b p) hp n a

end Euler.CylinderConstantMap
