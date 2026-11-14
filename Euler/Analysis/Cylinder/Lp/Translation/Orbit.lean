/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Lp.Paths

/-! # Smoothness of translation orbits propagates from zero

A mixed translation orbit of a continuous cylinder path that is smooth near zero is smooth
everywhere, since translation by `b` is a continuous linear map conjugating the orbit near `b` to
the orbit near zero.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpCylinderTranslation

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace
open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]
  {V K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace K] [CompactSpace K]

omit [CompactSpace K] in
/-- Path translation by zero is the identity. -/
@[simp] theorem pathTranslate_zero (f : C(K, CylinderL2 period V)) :
    pathTranslate period 0 f = f := by
  apply ContinuousMap.ext
  intro t
  exact translate_zero period (f t)

omit [CompactSpace K] in
/-- Path translations compose additively. -/
theorem pathTranslate_add (a b : LiftTangent) (f : C(K, CylinderL2 period V)) :
    pathTranslate period a (pathTranslate period b f) = pathTranslate period (a+b) f := by
  apply ContinuousMap.ext
  intro t
  exact translate_add period a b (f t)

/-- Smoothness at zero propagates to the whole mixed translation orbit. -/
theorem pathOrbit_contDiff_of_zero (f : C(K, CylinderL2 period V))
    (hzero : ContDiffAt ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a f) 0) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a f) := by
  apply contDiff_iff_contDiffAt.2
  intro a
  have hshift : ContDiffAt ℝ ∞ (fun b : LiftTangent ↦ pathTranslate period (b-a) f) a := by
    have hz : ContDiffAt ℝ ∞ (fun b : LiftTangent ↦ pathTranslate period b f) (a-a) := by
      simpa only [sub_self] using hzero
    exact ContDiffAt.comp (f := fun b : LiftTangent ↦ b-a) a hz
      (contDiffAt_id.sub contDiffAt_const)
  have h := (pathTranslate (K := K) (V := V) period a).contDiff.contDiffAt.comp a hshift
  have he : (fun b : LiftTangent ↦ pathTranslate period a (pathTranslate period (b-a) f)) =
      (fun b : LiftTangent ↦ pathTranslate period b f) := by
    funext b
    rw [pathTranslate_add]
    congr 1
    abel_nf
  change ContDiffAt ℝ ∞
      (fun b : LiftTangent ↦ pathTranslate period a (pathTranslate period (b-a) f)) a at h
  rwa [he] at h

end Euler.LpCylinderTranslation
