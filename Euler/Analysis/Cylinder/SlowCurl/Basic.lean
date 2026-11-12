/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Curl.Classical.PressureCurl
public import Euler.Analysis.Cylinder.Paths.Words
import Euler.Analysis.Cylinder.Time.Gradient
public import Euler.Packets.Field.Curl.Coordinates

/-!
# The slow curl as a cylinder path

The slow curl of a path `p` is `Σᵢ Cᵢ(G) ∂ᵢ p`, a sum over the three spatial directions of
angle-independent curl coefficients built from `G` times spatial derivative paths. It has a smooth
orbit, and its continuous representative is the classical curl used in the packet construction.

## Main definitions

* `term`: the term `Cᵢ(G) ∂ᵢ p` for the spatial direction `i`
* `path`: the slow curl `Σᵢ Cᵢ(G) ∂ᵢ p`
* `field`: the continuous representative of the slow curl at time `t`

## Main results

* `term_orbit`: each term has a smooth orbit
* `path_orbit`: the slow curl has a smooth orbit
* `term_ae`: each term is represented by the curl coefficient applied to the spatial derivative
* `path_ae`: the slow curl is represented by the curl matrix of the spatial derivative
* `field_formula`: the reconstructed L² path is exactly the classical curl used in the packet

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSlowCurl

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.LiftedWeakDerivative Euler.CylinderSmoothOrbit Euler.CylinderSobolev
  Euler.LpCylinderTranslation Euler.LpCylinderRectangular Euler.MeanCoefficients Euler.PacketPiola
open Core.SpatialCurl (curlLinear curlLinear_apply)
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (LiftTangent →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (LiftTangent →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (LiftL2 P) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (LiftL2 P) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,LiftL2 P) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,LiftL2 P) := inferInstance

variable
  (G : C(K, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3))
  (hG : ContDiff ℝ ∞ (translateCoefficientPath G))
  (p : C(K, LiftL2 P)) (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))

/-- The term `Cᵢ(G) ∂ᵢ p` for the spatial direction `i`. -/
@[expose] def term (i : Fin 3) : C(K,LiftL2 P) :=
  fullMultiplierMap P (curlCoefficientPath i G) (derivativePath P p i.succ)

include hG hp in
/-- Each term has a smooth orbit. -/
theorem term_orbit (i : Fin 3) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (term P G p i)) :=
  product_orbit_contDiff P (curlCoefficientPath i G) (curlCoefficientPath_orbit i G hG)
    (derivativePath P p i.succ) (derivativePath_orbit P p hp i.succ)

/-- The slow curl `Σᵢ Cᵢ(G) ∂ᵢ p`. -/
@[expose] def path : C(K,LiftL2 P) := ∑ i : Fin 3, term P G p i

include hG hp in
/-- The slow curl has a smooth orbit. -/
theorem path_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (path P G p)) := by
  simp only [path, map_sum]
  exact ContDiff.sum (fun i _ ↦ term_orbit P G hG p hp i)

/-- Each term is represented by the curl coefficient applied to the spatial derivative. -/
private theorem term_ae (i : Fin 3) (t : K) :
    (term P G p i t : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P]
      fun x ↦ curlCoefficient i (G t x.1)
        (fieldFDeriv P (pointField P p hp t) x (standardDirection i.succ)) := by
  filter_upwards [Euler.LpOperatorField.full_ae (liftMeasure P)
      (fieldLift P (curlCoefficientPath i G t)) (derivativePath P p i.succ t),
    pointField_ae P (derivativePath P p i.succ) (derivativePath_orbit P p hp i.succ) t]
    with x hc hd
  change term P G p i t x = curlCoefficient i (G t x.1) (derivativePath P p i.succ t x) at hc
  rw [hc, hd, pointField_derivativePath P p hp]

/-- The slow curl is represented by the curl matrix of the spatial derivative. -/
private theorem path_ae (t : K) :
    (path P G p t : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P]
      fun x ↦ curlLinear ((fieldFDeriv P (pointField P p hp t) x).comp
        ((ContinuousLinearMap.inl ℝ ℝ^3 ℝ).comp (G t x.1))) := by
  have ht : ∀ᶠ x in ae (liftMeasure P), ∀ i : Fin 3,
      term P G p i t x = curlCoefficient i (G t x.1)
        (fieldFDeriv P (pointField P p hp t) x (standardDirection i.succ)) :=
    Filter.eventually_all.mpr (fun i ↦ term_ae P G p hp i t)
  have hs := Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin 3)) (fun i ↦ term P G p i t)
  filter_upwards [hs, ht] with x hs ht
  change (∑ i : Fin 3, term P G p i t) x = _
  rw [hs, curlLinear_coordinates]
  exact Finset.sum_congr rfl (fun i _ ↦ ht i)

/-- The continuous representative of the slow curl at time `t`. -/
@[expose] def field (t : K) : LiftDomain P → ℝ^3 :=
  pointField P (path P G p) (path_orbit P G hG p hp) t

/-- The reconstructed L² path is exactly the classical curl used in the packet. -/
theorem field_formula (t : K) (x : LiftDomain P) :
    field P G hG p hp t x =
      curlLinear ((fieldFDeriv P (pointField P p hp t) x).comp
        ((ContinuousLinearMap.inl ℝ ℝ^3 ℝ).comp (G t x.1))) := by
  have he : field P G hG p hp t = fun x ↦
      curlLinear ((fieldFDeriv P (pointField P p hp t) x).comp
        ((ContinuousLinearMap.inl ℝ ℝ^3 ℝ).comp (G t x.1))) := by
    apply Measure.eq_of_ae_eq
      ((pointField_ae P (path P G p) (path_orbit P G hG p hp) t).symm.trans
        (path_ae P G p hp t))
    · exact smoothField_continuous P _ (pointField_smooth P _ _ t)
    · have hD := (pointField_fderiv_joint_continuous (K := K) P p hp).comp
          ((continuous_const : Continuous (fun _ : LiftDomain P ↦ t)).prodMk continuous_id)
      exact curlLinear.continuous.comp
        (hD.clm_comp (continuous_const.clm_comp ((G t).continuous.comp continuous_fst)))
  exact congrFun he x

end Euler.CylinderSlowCurl
