/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Parameters.Word.Higher

public import Euler.Analysis.Cylinder.Paths.Words
import Euler.Analysis.Hilbert.ProductSubspaceRetraction

/-!
# Smoothness of the translated Sobolev path

A continuous L² path whose translation orbit is smooth yields a continuous Sobolev path of every
order, whose coordinates are the derivative words of the orbit. The bounded retraction onto the
closed compatible-array space shows that translating this Sobolev path is again smooth
(`sobolevOrbit_contDiff`). The result is used qualitatively only.

## Main definitions

* `sobolevPathTranslate`: pointwise cylinder translation by the image of `a` on continuous Sobolev
  paths
* `sobolevOrbit`: the translation orbit `a ↦ τ_a (sobolevPath p)` of the Sobolev path built from `p`
* `assembleSobolevPath`: assemble a family of continuous L² paths indexed by words into a continuous
  Sobolev path, by retracting onto the compatible arrays

## Main results

* `sobolevOrbit_coordinate`: each coordinate of the Sobolev orbit is the corresponding word
  derivative of the L² orbit
* `sobolevOrbit_eq_assemble`: the Sobolev orbit is the assembled path of the word derivatives of the
  L² orbit
* `sobolevOrbit_contDiff`: smoothness of the L² orbit gives smoothness of the Sobolev orbit at every
  order

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSmoothOrbit

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.LpCylinderTranslation Euler.ParameterWordGevrey Euler.HilbertProductSubspace
  Euler.CylinderSobolev
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Pointwise cylinder translation by the image of `a` on continuous Sobolev paths. -/
@[expose] def sobolevPathTranslate (q : ℕ) (a : LiftTangent) :
    C(K,SobolevSpace P q) →L[ℝ] C(K,SobolevSpace P q) :=
  (sobolevTranslation P q (coveringMap P a)).compLeftContinuous ℝ K

/-- The translation orbit `a ↦ τ_a (sobolevPath p)` of the Sobolev path built from `p`. -/
@[expose] def sobolevOrbit (q : ℕ) (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p)) (a : LiftTangent) :
    C(K,SobolevSpace P q) := sobolevPathTranslate P q a (sobolevPath P q p hp)

/-- The underlying field of the Sobolev orbit is the translated L² path. -/
@[simp] theorem sobolevOrbit_value (q : ℕ) (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))
    (a : LiftTangent) (t : K) : value P (sobolevOrbit P q p hp a t) = pathTranslate P a p t := by
  change translation P (coveringMap P a) (value P (sobolevPath P q p hp t)) = _
  rw [sobolevPath_value]
  rfl

/-- Each coordinate of the Sobolev orbit is the corresponding word derivative of the L² orbit. -/
theorem sobolevOrbit_coordinate (q : ℕ) (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))
    (a : LiftTangent) (t : K) (w : SobolevWord q) :
    (sobolevOrbit P q p hp a t).val w =
      wordDerivative standardDirection (fun b : LiftTangent ↦ pathTranslate P b p) w.2 a t := by
  have hc : (sobolevPath P q p hp t).val w = wordPath P p w.2 t := by
    exact (sobolev_coordinate P q (p t) (path_evaluation_smooth P p hp t) w).trans
      (path_word_evaluation P p hp w.2 t)
  change translate P a ((sobolevPath P q p hp t).val w) = _
  rw [hc]
  exact congrArg (fun z : C(K,LiftL2 P) ↦ z t) (wordPath_translation P p hp w.2 a)

/-- Assemble a family of continuous L² paths indexed by words into a continuous Sobolev path, by
retracting onto the compatible arrays. -/
def assembleSobolevPath (q : ℕ) :
    (SobolevWord q → C(K,LiftL2 P)) →L[ℝ] C(K,SobolevSpace P q) :=
  ((retraction (sobolevSubspace P q)).compLeftContinuous ℝ K).comp packPaths

/-- The Sobolev orbit is the assembled path of the word derivatives of the L² orbit. -/
private theorem sobolevOrbit_eq_assemble (q : ℕ) (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p)) (a : LiftTangent) :
    sobolevOrbit P q p hp a = assembleSobolevPath P q
      (fun w ↦ wordDerivative standardDirection (fun b : LiftTangent ↦ pathTranslate P b p) w.2
        a) := by
  apply ContinuousMap.ext
  intro t
  have he : packPaths (fun w : SobolevWord q ↦
        wordDerivative standardDirection (fun b : LiftTangent ↦ pathTranslate P b p) w.2 a) t =
      (sobolevOrbit P q p hp a t).val := by
    funext w
    rw [packPaths_apply]
    exact (sobolevOrbit_coordinate P q p hp a t w).symm
  change sobolevOrbit P q p hp a t = retraction (sobolevSubspace P q) _
  exact ((congrArg (retraction (sobolevSubspace P q)) he).trans
    (retraction_subtype (sobolevSubspace P q) (sobolevOrbit P q p hp a t))).symm

/-- Smoothness of the L² orbit gives smoothness of the Sobolev orbit at every order. -/
theorem sobolevOrbit_contDiff (q : ℕ) (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p)) :
    ContDiff ℝ ∞ (sobolevOrbit P q p hp) := by
  have he : sobolevOrbit P q p hp = fun a ↦ assembleSobolevPath P q
      (fun w ↦ wordDerivative standardDirection
          (fun b : LiftTangent ↦ pathTranslate P b p) w.2 a) :=
    funext (sobolevOrbit_eq_assemble P q p hp)
  rw [he]
  apply (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := SobolevWord q → C(K,LiftL2 P)) (F := C(K,SobolevSpace P q))
        (assembleSobolevPath P q)).comp
  apply contDiff_pi.mpr
  intro w
  exact wordDerivative_contDiff standardDirection
      (fun b : LiftTangent ↦ pathTranslate P b p) hp w.2

end Euler.CylinderSmoothOrbit
