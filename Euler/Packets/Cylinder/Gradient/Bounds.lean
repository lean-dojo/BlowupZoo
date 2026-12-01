/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Gradient.Basic
import Euler.Analysis.Cylinder.Algebra.ConstantMapBounds
import Euler.Analysis.Parameters.Sobolev.Summation.FiniteSum

/-!
# Word bounds of the scalar pressure gradient

The gradient path of a scalar cylinder path costs one derivative word and a factor `3`, at the
same radius.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.1.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Finset Euler.LiftedGradientSpace Euler.LpCylinderTranslation Euler.CylinderConstantMap
  Euler.CylinderScalarPrimitive Euler.CylinderSmoothOrbit Euler.CylinderSobolev
  Euler.ParameterWordGevrey Euler.Gevrey
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]

section Path

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (p : C(K, CylinderL2 P ℝ))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))

/-- The gradient path of a scalar cylinder path. -/
@[expose] def scalarGradientPath : C(K, LiftL2 P) := ∑ i : Fin 3,
  pathMap P (gradientComponent i) (derivativePath P (pathMap P scalarEmbed p) i.succ)

include hp in
/-- The word block of the gradient path is at most three times the next block of the scalar path. -/
private theorem scalarGradientPath_block_bound (q n : ℕ) (a : LiftTangent) :
    block standardDirection q
        (fun b : LiftTangent ↦ pathTranslate P b (scalarGradientPath p)) n a ≤
      3 * block standardDirection q (fun b : LiftTangent ↦ pathTranslate P b p) (n+1) a := by
  let u := pathMap P scalarEmbed p
  have hu : ContDiff ℝ ∞ (fun b : LiftTangent ↦ pathTranslate P b u) :=
    pathMap_orbit_contDiff P scalarEmbed p hp
  let v := fun i : Fin 3 ↦ pathMap P (gradientComponent i) (derivativePath P u i.succ)
  have hv (i : Fin 3) : ContDiff ℝ ∞ (fun b : LiftTangent ↦ pathTranslate P b (v i)) :=
    pathMap_orbit_contDiff P (gradientComponent i) _ (derivativePath_orbit P u hu i.succ)
  have hb (i : Fin 3) :
      block standardDirection q (fun b : LiftTangent ↦ pathTranslate P b (v i)) n a ≤
        block standardDirection q (fun b : LiftTangent ↦ pathTranslate P b p) (n+1) a := by
    have h₁ := pathMap_block_bound P standardDirection q (gradientComponent i)
      (derivativePath P u i.succ) (derivativePath_orbit P u hu i.succ) n a
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (gradientComponent_norm i)
      (block_nonneg standardDirection q
        (fun b : LiftTangent ↦ pathTranslate P b (derivativePath P u i.succ)) n a))
    simp only [one_mul] at h₂
    have h₃ := h₂.trans (derivativePath_block_bound P u hu i.succ q n a)
    have h₄ := pathMap_block_bound P standardDirection q scalarEmbed p hp (n+1) a
    rw [scalarEmbed_norm, one_mul] at h₄
    exact h₃.trans h₄
  have hfun :
      (fun b : LiftTangent ↦ pathTranslate P b (scalarGradientPath p)) =
        ∑ i : Fin 3, (fun b : LiftTangent ↦ pathTranslate P b (v i)) := by
    funext b
    simp only [scalarGradientPath, map_sum, Finset.sum_apply, v, u]
  rw [hfun]
  have h := block_finset_sum_le standardDirection q univ
    (fun i : Fin 3 ↦ fun b : LiftTangent ↦ pathTranslate P b (v i)) (fun i _ ↦ hv i) n a
  exact h.trans ((sum_le_sum (fun i _ ↦ hb i)).trans_eq (by norm_num))

include hp in
/-- The gradient path has amplitude `3 A` and one more shift. -/
theorem scalarGradientPath_majorant (q : ℕ) (R A : ℝ) (d : ℕ)
    (hb : ∀ n, block standardDirection q (fun b : LiftTangent ↦ pathTranslate P b p) n 0 ≤
      A * majorant R d n) (n : ℕ) :
    block standardDirection q
        (fun b : LiftTangent ↦ pathTranslate P b (scalarGradientPath p)) n 0 ≤
      (3*A) * majorant R (d+1) n := by
  have h := (scalarGradientPath_block_bound p hp q n 0).trans
    (mul_le_mul_of_nonneg_left (hb (n+1)) (by norm_num : (0 : ℝ) ≤ 3))
  exact h.trans_eq (by
    simp only [majorant, show n+1+d=n+(d+1) by omega]
    ring)

end Path

end Euler.PacketCylinderField
