/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Curl.Classical.PressureCurl
public import Euler.Analysis.Cylinder.Sobolev.Orbit
public import Euler.Analysis.Sobolev.Products.Basic
public import Euler.Analysis.Continuous.Path.Composition

/-!
# Products of continuous cylinder paths

The product `L(p) q` of two paths with smooth orbits is constructed by the H6 multiplication. Its
mixed translation orbit is smooth because each input has a smooth H6 orbit, and its representative
is the pointwise product `L(p) q` at every point.

## Main definitions

* `pathBilinear`: a bounded bilinear map acting pointwise on continuous paths
* `scalarProductPath`: the continuous L² product `L(p) q`, constructed in the H6 algebra

## Main results

* `pathBilinear_norm`: the path bilinear map has norm at most `‖B‖`
* `contDiff_pathBilinear`: the path bilinear map of smooth families is smooth
* `scalarProductPath_orbit_formula`: the translation orbit of the product is the product of the H6
  orbit and the L² orbit
* `scalarProductPath_orbit`: the translation orbit of the product is smooth
* `scalarProductPath_ae`: the product is represented by the pointwise product
* `pointField_scalarProductPath`: the representative of the product is the pointwise product
  `L(p) q` everywhere

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderPathProduct

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.CylinderSmoothOrbit Euler.LpCylinderTranslation Euler.SobolevL2Product
  Euler.ContinuousPathCalculus Euler.ContinuousPathComposition Euler.MetricTransport
open scoped ContDiff

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

section Bilinear

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (F →L[ℝ] G) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (F →L[ℝ] G) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,E) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,E) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,F) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,F) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,G) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,G) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (C(K,F) →L[ℝ] C(K,G)) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (C(K,F) →L[ℝ] C(K,G)) := inferInstance

/-- A bounded bilinear map acting pointwise on continuous paths. -/
@[expose] def pathBilinear (B : E →L[ℝ] F →L[ℝ] G) : C(K,E) →L[ℝ] C(K,F) →L[ℝ] C(K,G) :=
  coefficientMap.comp (B.compLeftContinuous ℝ K)

/-- Pointwise formula for the path bilinear map. -/
@[simp] theorem pathBilinear_apply (B : E →L[ℝ] F →L[ℝ] G)
    (p : C(K, E)) (q : C(K, F)) (t : K) : pathBilinear B p q t = B (p t) (q t) := by rfl

/-- The path bilinear map has norm at most `‖B‖`. -/
theorem pathBilinear_norm (B : E →L[ℝ] F →L[ℝ] G) :
    ‖pathBilinear (K := K) B‖ ≤ ‖B‖ :=
  (opNorm_comp_le _ _).trans ((mul_le_mul coefficientMap_norm (postcomposition_norm B)
    (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))

/-- The path bilinear map of smooth families is smooth. -/
private theorem contDiff_pathBilinear {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : E →L[ℝ] F →L[ℝ] G) (f : X → C(K, E)) (g : X → C(K, F))
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x ↦ pathBilinear B (f x) (g x)) :=
  ((ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(K,E)) (F := C(K,F) →L[ℝ] C(K,G)) (pathBilinear (K := K) B)).comp hf).clm_apply hg

end Bilinear

variable (P : ℝ) [Fact (0 < P)] (L : ℝ^3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
  (p q : C(K, LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))
  (hq : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a q))

/-- The continuous L² product `L(p) q`, constructed in the H6 algebra. -/
@[expose] def scalarProductPath : C(K,LiftL2 P) :=
  (valueOperator P 6).compLeftContinuous ℝ K
    (pathBilinear (productHqBilinear P (by norm_num : 6 ≤ 6) L hL)
      (sobolevPath P 6 p hp) (sobolevPath P 6 q hq))

/-- The product at each time is the H6 scalar product of the slices. -/
private theorem scalarProductPath_apply (t : K) :
    scalarProductPath P L hL p q hp hq t = scalarProduct P (by norm_num : 3 ≤ 6) L
      (sobolevPath P 6 p hp t) (q t) := by
  change value P (productHq P (by norm_num : 6 ≤ 6) L hL
    (sobolevPath P 6 p hp t) (sobolevPath P 6 q hq t)) = _
  rw [productHq_value, sobolevPath_value]

/-- The translation orbit of the product is the product of the H6 orbit and the L² orbit. -/
theorem scalarProductPath_orbit_formula (a : LiftTangent) :
    pathTranslate P a (scalarProductPath P L hL p q hp hq) =
      (valueOperator P 6).compLeftContinuous ℝ K
        (pathBilinear (productHqBilinear P (by norm_num : 6 ≤ 6) L hL)
          (sobolevOrbit P 6 p hp a) (sobolevOrbit P 6 q hq a)) := by
  apply ContinuousMap.ext
  intro t
  change translate P a (scalarProductPath P L hL p q hp hq t) =
    value P (productHq P (by norm_num : 6 ≤ 6) L hL
      (sobolevOrbit P 6 p hp a t) (sobolevOrbit P 6 q hq a t))
  rw [scalarProductPath_apply, productHq_value, sobolevOrbit_value]
  exact (scalarProduct_translation P (by norm_num : 3 ≤ 6) L (coveringMap P a)
    (sobolevPath P 6 p hp t) (q t)).symm

/-- The translation orbit of the product is smooth. -/
theorem scalarProductPath_orbit :
    ContDiff ℝ ∞
    (fun a : LiftTangent ↦ pathTranslate P a (scalarProductPath P L hL p q hp hq)) := by
  have he := funext (scalarProductPath_orbit_formula P L hL p q hp hq)
  rw [he]
  apply (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(K,SobolevSpace P 6)) (F := C(K,LiftL2 P))
    ((valueOperator P 6).compLeftContinuous ℝ K)).comp
  exact contDiff_pathBilinear (productHqBilinear P (by norm_num : 6 ≤ 6) L hL)
    (sobolevOrbit P 6 p hp) (sobolevOrbit P 6 q hq)
    (sobolevOrbit_contDiff P 6 p hp) (sobolevOrbit_contDiff P 6 q hq)

/-- The product is represented by the pointwise product. -/
private theorem scalarProductPath_ae (t : K) :
    (scalarProductPath P L hL p q hp hq t : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P]
      fun x ↦ L (pointField P p hp t x) • pointField P q hq t x := by
  rw [scalarProductPath_apply]
  filter_upwards [scalarProduct_ae P (by norm_num : 3 ≤ 6) L (sobolevPath P 6 p hp t) (q t),
    pointField_ae P p hp t, pointField_ae P q hq t] with x hs hp hq
  simpa only [sobolevPath_value, hp, hq] using hs

/-- The representative of the product is the pointwise product `L(p) q` everywhere. -/
theorem pointField_scalarProductPath (t : K) (x : LiftDomain P) :
    pointField P (scalarProductPath P L hL p q hp hq)
    (scalarProductPath_orbit P L hL p q hp hq) t x =
      L (pointField P p hp t x) • pointField P q hq t x := by
  have he := Measure.eq_of_ae_eq
    ((pointField_ae P _ (scalarProductPath_orbit P L hL p q hp hq) t).symm.trans
      (scalarProductPath_ae P L hL p q hp hq t))
    (smoothField_continuous P _ (pointField_smooth P _ _ t))
    ((L.continuous.comp (smoothField_continuous P _ (pointField_smooth P p hp t))).smul
      (smoothField_continuous P _ (pointField_smooth P q hq t)))
  exact congrFun he x

end Euler.CylinderPathProduct
