/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod

public import Euler.Mean.Reconstruction.Path.SpatialRepresentative
public import Euler.Mean.Reconstruction.Spatial.TimeDerivative
import Euler.Analysis.Continuous.Time.Integral

/-!
# Spatial derivatives commute with the time derivative

The time integral is a bounded linear map on continuous L² paths. Differentiating its identity
in the translation parameter commutes every spatial jet with the time integral. The finite
Sobolev arrays then carry the time derivative of the path to its smooth spatial representatives,
one-sided at the endpoints.

## Main definitions

* `initialValueMap`: the constant path at the initial value.

## Main results

* `spatialJetPath_hasDerivWithinAt`: spatial jets commute with the time derivative.
* `representative_hasDerivWithinAt`: the pointwise time derivative of the representatives.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanPathTimeDerivative

open Set MeasureTheory ContinuousLinearMap EulerMeanSolenoidal Euler.MeanTimeContinuousTranslation
  Euler.ContinuousTimeIntegral Euler.VolterraConvolution Euler.MeanSmoothRepresentative
  Euler.MeanOrdinaryLift Euler.CylinderSobolevSpace Euler.SobolevPointEvaluation
open scoped ContDiff

private local instance : NormedAddCommGroup L2 := inferInstance
private local instance : NormedSpace ℝ L2 := inferInstance
private local instance : AddCommGroup L2 := (inferInstance : NormedAddCommGroup L2).toAddCommGroup
private local instance : Module ℝ L2 := (inferInstance : NormedSpace ℝ L2).toModule
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,L2) := inferInstance

/-- The constant path with the same initial value, as a bounded linear map. -/
def initialValueMap (T : ℝ) (hT : 0 ≤ T) :
    C(Icc (0 : ℝ) T,L2) →L[ℝ] C(Icc (0 : ℝ) T,L2) :=
  (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)).comp
    (ContinuousMap.evalCLM ℝ (⟨0, le_rfl, hT⟩ : Icc (0 : ℝ) T))

variable (T : ℝ) (hT : 0 ≤ T) (p q : C(Icc (0 : ℝ) T, L2))
  (hder : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT p) (q t) (Icc (0 : ℝ) T) t)

include hder in
/-- Every spatial translate of the path is its initial value plus the time integral of the
translated derivative. -/
private theorem path_integral_identity (a : ℝ^3) :
    pathTranslation T a p = initialValueMap T hT (pathTranslation T a p) +
      integral T hT (pathTranslation T a q) := by
  have hd (t : Icc (0 : ℝ) T) :
      HasDerivWithinAt (extendPath T hT (pathTranslation T a p))
        (pathTranslation T a q t) (Icc (0 : ℝ) T) t :=
    (translation a).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) (hder t)
  apply ContinuousMap.ext
  intro t
  have h := eq_initial_add_integral T hT (pathTranslation T a q)
    (extendPath T hT (pathTranslation T a p)) hd t
  change pathTranslation T a p t = pathTranslation T a p ⟨0, le_rfl, hT⟩ +
    integral T hT (pathTranslation T a q) t
  simpa only [extendPath, projIcc_of_mem hT t.property,
    projIcc_of_mem hT ⟨le_rfl, hT⟩] using h

variable (hp : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation T a p))
  (hq : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation T a q))

include hder hp hq in
/-- Every spatial jet of the path satisfies the same time-integral identity. -/
private theorem spatialJetPath_integral_identity (n : ℕ) (v : Fin n → ℝ^3) :
    iteratedFDeriv ℝ n (fun a : ℝ^3 ↦ pathTranslation T a p) 0 v =
      initialValueMap T hT (iteratedFDeriv ℝ n (fun a : ℝ^3 ↦ pathTranslation T a p) 0 v) +
      integral T hT (iteratedFDeriv ℝ n (fun a : ℝ^3 ↦ pathTranslation T a q) 0 v) := by
  let P := fun a : ℝ^3 ↦ pathTranslation T a p
  let Q := fun a : ℝ^3 ↦ pathTranslation T a q
  let K := initialValueMap T hT
  let J := integral (E := L2) T hT
  have hKP : ContDiff ℝ ∞ (K ∘ P) := K.contDiff.comp hp
  have hJQ : ContDiff ℝ ∞ (J ∘ Q) := J.contDiff.comp hq
  have hfun : P = (K ∘ P)+(J ∘ Q) :=
    funext (fun a ↦ path_integral_identity T hT p q hder a)
  have hD := congrArg (fun g : ℝ^3 → C(Icc (0 : ℝ) T,L2) ↦ iteratedFDeriv ℝ n g 0 v) hfun
  have hs := congrArg (fun D : ℝ^3 [×n]→L[ℝ] C(Icc (0 : ℝ) T,L2) ↦ D v)
    (iteratedFDeriv_add_apply (x := (0 : ℝ^3))
      (hKP.contDiffAt.of_le (by simp)) (hJQ.contDiffAt.of_le (by simp)))
  have hK := congrArg (fun D : ℝ^3 [×n]→L[ℝ] C(Icc (0 : ℝ) T,L2) ↦ D v)
    (K.iteratedFDeriv_comp_left (x := (0 : ℝ^3)) hp.contDiffAt (by simp))
  have hJ := congrArg (fun D : ℝ^3 [×n]→L[ℝ] C(Icc (0 : ℝ) T,L2) ↦ D v)
    (J.iteratedFDeriv_comp_left (x := (0 : ℝ^3)) hq.contDiffAt (by simp))
  exact hD.trans (hs.trans (congrArg₂ (fun x y : C(Icc (0 : ℝ) T,L2) ↦ x+y) hK hJ))

include hder hp hq in
/-- Every spatial jet of `p` has as time derivative the corresponding jet of `q`. -/
private theorem spatialJetPath_hasDerivWithinAt (n : ℕ) (v : Fin n → ℝ^3) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt
      (extendPath T hT (iteratedFDeriv ℝ n (fun a : ℝ^3 ↦ pathTranslation T a p) 0 v))
      (iteratedFDeriv ℝ n (fun a : ℝ^3 ↦ pathTranslation T a q) 0 v t) (Icc (0 : ℝ) T) t := by
  let P := iteratedFDeriv ℝ n (fun a : ℝ^3 ↦ pathTranslation T a p) 0 v
  let Q := iteratedFDeriv ℝ n (fun a : ℝ^3 ↦ pathTranslation T a q) 0 v
  have heq : P = initialValueMap T hT P + integral T hT Q :=
    spatialJetPath_integral_identity T hT p q hder hp hq n v
  have hd := (integral_hasDerivWithinAt T hT Q t).const_add (P ⟨0, le_rfl, hT⟩)
  have hfun : extendPath T hT P =
      fun r ↦ P ⟨0, le_rfl, hT⟩+extendPath T hT (integral T hT Q) r := by
    funext r
    exact congrArg (fun f : C(Icc (0 : ℝ) T,L2) ↦ f (projIcc 0 T hT r)) heq
  rw [hfun]
  exact hd

include hder hp hq in
/-- The finite Sobolev array of `p` has the Sobolev array of `q` as time derivative. -/
private theorem ordinarySobolev_hasDerivWithinAt (k : ℕ) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt
      (fun r ↦ ordinarySobolev k (extendPath T hT p r)
        (pathTranslation_evaluation_contDiff T p hp (projIcc 0 T hT r)))
      (ordinarySobolev k (q t) (pathTranslation_evaluation_contDiff T q hq t))
      (Icc (0 : ℝ) T) t := by
  apply (Euler.MeanSmoothRepresentative.hasDerivWithinAt_submodule_iff
    (sobolevSubspace 1 k).toSubmodule _ _ _ _).mpr
  apply hasDerivWithinAt_pi.mpr
  intro w
  have hd := ordinaryLift.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ)
    (spatialJetPath_hasDerivWithinAt T hT p q hder hp hq w.1.val (coordinateTuple w.2) t)
  simpa only [ordinarySobolev_coordinate, extendPath,
    path_orbit_tensor_evaluation T p hp, path_orbit_tensor_evaluation T q hq,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, ContinuousMap.evalCLM_apply,
    Function.comp_def, LinearIsometry.coe_toContinuousLinearMap] using hd

include hder hp hq in
/-- At each point the smooth representative of `p` has as time derivative within `[0, T]` the
representative of `q`. -/
theorem representative_hasDerivWithinAt (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    HasDerivWithinAt
      (fun r ↦ representative (extendPath T hT p r)
        (pathTranslation_evaluation_contDiff T p hp (projIcc 0 T hT r)) x)
      (representative (q t) (pathTranslation_evaluation_contDiff T q hq t) x)
      (Icc (0 : ℝ) T) t := by
  have hd := (pointEvaluation 1 (x, 0)).hasFDerivAt.comp_hasDerivWithinAt (t : ℝ)
    (ordinarySobolev_hasDerivWithinAt T hT p q hder hp hq 3 t)
  convert hd using 1
  · funext r
    exact (pointEvaluation_ordinary _ _ _).symm
  · exact (pointEvaluation_ordinary _ _ _).symm

end Euler.MeanPathTimeDerivative
