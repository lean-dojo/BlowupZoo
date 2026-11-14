/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Translation.Time.Basic
public import Euler.Analysis.Time.H1.Reconstruction.Naturality

/-!
# Spatial translation of continuous time paths in L²

The H¹ reconstruction of a continuous path commutes with spatial translation. Regularity and
bounds for its two Bochner fields therefore give translation regularity uniformly in time, and
evaluating at a fixed time loses no derivative and no constant.

## Main definitions

* `pathTranslation`: translation of a continuous L² path.

## Main results

* `pathTranslation_reconstruction`: translation commutes with H¹ reconstruction.
* `pathTranslation_evaluation_contDiff`: every time value has a smooth orbit.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanTimeContinuousTranslation

open Set ContinuousLinearMap EulerMeanSolenoidal Euler.MeanTimeTranslation Euler.TimeLp
  Euler.TimeH1Reconstruction
open scoped ContDiff

private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, L2) := inferInstance

/-- Ordinary spatial translation of every time value of a continuous L² path. -/
@[expose] def pathTranslation (T : ℝ) (a : ℝ^3) :
    C(Icc (0 : ℝ) T, L2) →L[ℝ] C(Icc (0 : ℝ) T, L2) :=
  (translation a).toContinuousLinearMap.compLeftContinuous ℝ (Icc (0 : ℝ) T)

/-- A translated continuous path is translated pointwise in time. -/
@[simp] theorem pathTranslation_apply (T : ℝ) (a : ℝ^3)
    (p : C(Icc (0 : ℝ) T, L2)) (t : Icc (0 : ℝ) T) :
    pathTranslation T a p t = translation a (p t) := by rfl

/-- Translation of the continuous reconstruction equals reconstruction
of the translated value and derivative fields. -/
private theorem pathTranslation_reconstruction (T : ℝ) (hT : 0 ≤ T) (a : ℝ^3)
    (p q : TimeLp T L2) :
    pathTranslation T a (reconstruction T hT (p,q)) =
      reconstruction T hT (timeTranslation T a p, timeTranslation T a q) := by
  apply ContinuousMap.ext
  intro t
  exact (reconstruction_timeLift T hT (translation a).toContinuousLinearMap p q t).symm

/-- If both Bochner fields of the H¹ data have smooth translation orbits, so does the reconstructed
continuous path. -/
theorem reconstruction_translation_contDiff (T : ℝ) (hT : 0 ≤ T)
    (p q : TimeLp T L2) {n : ℕ∞ω}
    (hp : ContDiff ℝ n (fun a : ℝ^3 ↦ timeTranslation T a p))
    (hq : ContDiff ℝ n (fun a : ℝ^3 ↦ timeTranslation T a q)) :
    ContDiff ℝ n (fun a : ℝ^3 ↦ pathTranslation T a (reconstruction T hT (p,q))) := by
  have heq : (fun a : ℝ^3 ↦ pathTranslation T a (reconstruction T hT (p,q))) =
      fun a : ℝ^3 ↦ reconstruction T hT (timeTranslation T a p, timeTranslation T a q) :=
    funext (fun a ↦ pathTranslation_reconstruction T hT a p q)
  exact Eq.mpr (congrArg (fun g : ℝ^3 → C(Icc (0 : ℝ) T, L2) ↦ ContDiff ℝ n g) heq)
    (reconstruction_contDiff T hT (fun a : ℝ^3 ↦ timeTranslation T a p)
      (fun a : ℝ^3 ↦ timeTranslation T a q) hp hq)

/-- Every time value has a smooth ordinary spatial translation orbit. -/
theorem pathTranslation_evaluation_contDiff (T : ℝ)
    (p : C(Icc (0 : ℝ) T, L2)) {n : ℕ∞ω}
    (hp : ContDiff ℝ n (fun a : ℝ^3 ↦ pathTranslation T a p)) (t : Icc (0 : ℝ) T) :
    ContDiff ℝ n (fun a : ℝ^3 ↦ translation a (p t)) := by
  change ContDiff ℝ n ((ContinuousMap.evalCLM ℝ t) ∘ (fun a : ℝ^3 ↦ pathTranslation T a p))
  exact ContDiff.comp (g := ContinuousMap.evalCLM ℝ t) (f := fun a : ℝ^3 ↦ pathTranslation T a p)
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
      (E := C(Icc (0 : ℝ) T, L2)) (F := L2) (ContinuousMap.evalCLM ℝ t)) hp

end Euler.MeanTimeContinuousTranslation
