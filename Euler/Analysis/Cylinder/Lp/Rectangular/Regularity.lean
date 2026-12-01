/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Normed.Operator.Prod

public import Euler.Analysis.Cylinder.Lp.Rectangular.Basic
import Euler.Analysis.Parameters.Sobolev.Product.Gevrey
public import Euler.Analysis.Parameters.Sobolev.Algebra.Coefficient
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Mixed cylinder bounds for the physical frame and forcing

The translated coefficient is lifted through maps of norm one, so only its coefficient radius pays
the finite alphabet and the fixed Sobolev order. The external-word radius of the input field is
preserved by the product estimate, using bounds only at the base translation.

## Main definitions

* `mixedMultiplier`: the rectangular multiplier family under all four covering translations

## Main results

* `mixedMultiplier_contDiff`: the mixed multiplier family is smooth
* `mixedMultiplier_bound`: the mixed multiplier jets have the bounded-field coefficient bound
* `product_orbit_contDiff`: applying the physical frame or projected-forcing coefficient preserves
  mixed smoothness
* `product_orbit_block_bound`: fixed-Hq mixed-word bounds for coefficient application
* `supported_product_orbit_contDiff`: supported coefficient application preserves mixed smoothness

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpCylinderRectangular

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.MeanCoefficients Euler.Gevrey Euler.ParameterWordGevrey
open scoped BoundedContinuousFunction ContDiff

variable (period : ℝ) [Fact (0 < period)]
  {E F K ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [TopologicalSpace K] [CompactSpace K] [Fintype ι]

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,ℝ^3 →ᵇ E →L[ℝ] F) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (CylinderL2 period E) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (CylinderL2 period E) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (CylinderL2 period F) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (CylinderL2 period F) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,CylinderL2 period E) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,CylinderL2 period E) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,CylinderL2 period F) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,CylinderL2 period F) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance :
    NormedAddCommGroup (C(K,CylinderL2 period E) →L[ℝ] C(K,CylinderL2 period F)) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (C(K,CylinderL2 period E) →L[ℝ] C(K,CylinderL2 period F)) :=
  inferInstance

variable (A : C(K, ℝ^3 →ᵇ E →L[ℝ] F)) (hA : ContDiff ℝ ∞ (translateCoefficientPath A))

/-- The rectangular multiplier family under all four covering translations. -/
def mixedMultiplier (a : LiftTangent) : C(K,CylinderL2 period E) →L[ℝ] C(K,CylinderL2 period F) :=
  fullMultiplierMap period (translateCoefficientPath A a.1)

include hA in
/-- The mixed multiplier family is smooth. -/
private theorem mixedMultiplier_contDiff : ContDiff ℝ ∞ (mixedMultiplier period A) :=
  (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(K,ℝ^3 →ᵇ E →L[ℝ] F))
    (F := C(K,CylinderL2 period E) →L[ℝ] C(K,CylinderL2 period F))
    (fullMultiplierMap period)).comp (hA.comp (ContinuousLinearMap.fst ℝ ℝ^3 ℝ).contDiff)

include hA in
/-- The mixed multiplier jets have the bounded-field coefficient bound. -/
private theorem mixedMultiplier_bound (n : ℕ) (C : ℝ)
    (hb : ∀ a, ‖iteratedFDeriv ℝ n (translateCoefficientPath A) a‖ ≤ C) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (mixedMultiplier period A) a‖ ≤ C := by
  let f := translateCoefficientPath A
  have hright : ‖iteratedFDeriv ℝ n (f ∘ ContinuousLinearMap.fst ℝ ℝ^3 ℝ) a‖ ≤ C := by
    rw [(ContinuousLinearMap.fst ℝ ℝ^3 ℝ).iteratedFDeriv_comp_right hA a (by simp)]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    calc
      _ ≤ ‖iteratedFDeriv ℝ n f a.1‖ * ∏ _i : Fin n, (1 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          (fun _ _ ↦ ContinuousLinearMap.norm_fst_le ℝ ℝ^3 ℝ)
      _ ≤ C := by simpa only [Finset.prod_const_one,mul_one] using hb a.1
  have hleft := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := LiftTangent)
    (F := C(K,ℝ^3 →ᵇ E →L[ℝ] F))
    (G := C(K,CylinderL2 period E) →L[ℝ] C(K,CylinderL2 period F))
    (fullMultiplierMap period)
    ((hA.comp (ContinuousLinearMap.fst ℝ ℝ^3 ℝ).contDiff).contDiffAt (x := a)) (n := n) (by simp)
  exact hleft.trans ((mul_le_mul_of_nonneg_right (fullMultiplierMap_norm period)
    (norm_nonneg _)).trans (by simpa only [one_mul] using hright))

include hA in
/-- Applying the physical frame or projected-forcing coefficient preserves mixed smoothness. -/
theorem product_orbit_contDiff (u : C(K, CylinderL2 period E))
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a u)) :
    ContDiff ℝ ∞
    (fun a : LiftTangent ↦ pathTranslate period a (fullMultiplierMap period A u)) := by
  have he : (fun a : LiftTangent ↦ pathTranslate period a (fullMultiplierMap period A u)) =
      (fun a ↦ mixedMultiplier period A a (pathTranslate period a u)) :=
    funext (fun a ↦ (fullMultiplier_translation period a A u).symm)
  rw [he]
  exact (mixedMultiplier_contDiff period A hA).clm_apply hu

include hA in
/-- Fixed-Hq mixed-word bounds for coefficient application. The field radius `R` is the same on both
sides. -/
theorem product_orbit_block_bound (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1)
    (q : ℕ)
    (u : C(K, CylinderL2 period E))
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a u))
    (Rc C R D : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : sobolevCoefficientRadius ι Rc ≤ R)
    (hbA : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath A) a‖ ≤ C*majorant Rc 0 n)
    (d : ℕ) (hbu : ∀ n, block directions q (fun a : LiftTangent ↦ pathTranslate period a u) n 0 ≤
      D*majorant R d n) (n : ℕ) :
    block directions q
    (fun a : LiftTangent ↦ pathTranslate period a (fullMultiplierMap period A u)) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q Rc C*D)*majorant R d n := by
  have he : (fun a : LiftTangent ↦ pathTranslate period a (fullMultiplierMap period A u)) =
      (fun a ↦ mixedMultiplier period A a (pathTranslate period a u)) :=
    funext (fun a ↦ (fullMultiplier_translation period a A u).symm)
  rw [he]
  exact block_clm_apply_gevrey_at directions q (mixedMultiplier period A)
    (fun a : LiftTangent ↦ pathTranslate period a u) (mixedMultiplier_contDiff period A hA) hu 0
    (sobolevCoefficientRadius ι Rc) R (sobolevCoefficientAmplitude ι q Rc C) D
    (sobolevCoefficientRadius_nonneg Rc hRc) hR
        (sobolevCoefficientAmplitude_nonneg q Rc C hRc hC) hD
    (fun j ↦ coefficientBlock_of_tensor_bound directions hd q (mixedMultiplier period A)
      (mixedMultiplier_contDiff period A hA) Rc C hRc hC
      (fun k a ↦ mixedMultiplier_bound period A hA k (C*majorant Rc 0 k) (hbA k) a) j 0)
    d hbu n

include hA in
/-- Supported coefficient application preserves mixed smoothness. -/
theorem supported_product_orbit_contDiff (S : Set ℝ^3) (hS : MeasurableSet S)
    (u : C(K, Supported period E S hS))
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a (includePath period S hS u)))
      :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a (includePath period S hS
      (supportedMultiplierMap period S hS A u))) := by
  rw [include_supportedMultiplier]
  exact product_orbit_contDiff period A hA (includePath period S hS u) hu

end Euler.LpCylinderRectangular
