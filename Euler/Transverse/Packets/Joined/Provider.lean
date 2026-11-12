/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Packets.Joined.Fields.Equation

/-!
# Tangency of the joined velocity

For a history time `0 < τ < T`, the joined velocity `A` (the history velocity on `[0, τ]`, then
the forward solution) is orthogonal to the moving normal: `m · A = 0`.

## Main results

* `Euler.TransversePacketJoin.vector_tangent`: the velocity is orthogonal to the moving normal.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketJoin

open Set ContinuousLinearMap InnerProductSpace Euler.PacketProfileRecursion
  Euler.TransversePacketProvider Euler.TimeIntervalRestriction

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

/-- The velocity field `A` is orthogonal to the moving normal `m`. -/
theorem vector_tangent (t : Set.Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    ⟪D.normalField (t,(x,θ)),vector τ hτ hτT B G (t,(x,θ))⟫_ℝ = 0 := by
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    rw [vector_left τ hτ hτT B G th x θ]
    simp only [Data.normalField,Data.clamp_coe]
    change ⟪(D.initial τ hτ hτT.le).normal.field th x,
      B.field (G.initial τ hτ hτT.le) th (x,(θ : AddCircle P))⟫_ℝ = 0
    exact B.field_tangent (G.initial τ hτ hτT.le) th (x,(θ : AddCircle P))
  · let tr : Icc τ D.T := ⟨t,(not_le.mp ht).le,t.property.2⟩
    let tf : Icc (0 : ℝ) (D.tail τ hτ.le hτT).T :=
      ⟨(t : ℝ)-τ,sub_nonneg.mpr tr.property.1,sub_le_sub_right t.property.2 τ⟩
    have he : tailInclusion D.T τ hτ.le tf = t := by
      apply Subtype.ext
      change τ+((t : ℝ)-τ) = t
      ring
    have hm : (D.tail τ hτ.le hτT).normalField (tf,(x,θ)) = D.normalField (t,(x,θ)) := by
      simp only [Data.normalField,Data.clamp_coe]
      change D.normal.field (tailInclusion D.T τ hτ.le tf) x = _
      rw [he]
    rw [vector_right τ hτ hτT B G tr x θ,← hm]
    exact (G.tail τ hτ.le hτT).vector_tangent (forwardInitial τ hτ hτT B G) tf x θ

end Euler.TransversePacketJoin
