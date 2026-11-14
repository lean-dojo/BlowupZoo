/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Normed.Operator.Prod

public import Euler.Analysis.Cylinder.Lp.Rectangular.Regularity
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-! # Mixed coefficient jets in the uniform-time operator norm

A continuous path of bounded coefficient fields, translated in space, gives a family of
multiplication operator paths on cylinder L² indexed by covering vectors. Each derivative of this
family is bounded by the corresponding derivative bound of the translated coefficient path.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpCylinderRectangular

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.MeanCoefficients
open scoped BoundedContinuousFunction ContDiff

variable (P : ℝ) [Fact (0 < P)] {E F K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [TopologicalSpace K] [CompactSpace K]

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
private local instance : NormedAddCommGroup (CylinderL2 P E) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (CylinderL2 P E) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (CylinderL2 P F) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (CylinderL2 P F) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (CylinderL2 P E →L[ℝ] CylinderL2 P F) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (CylinderL2 P E →L[ℝ] CylinderL2 P F) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,CylinderL2 P E →L[ℝ] CylinderL2 P F) :=
  inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,CylinderL2 P E →L[ℝ] CylinderL2 P F) := inferInstance

/-- The multiplication operator path of the coefficient translated by the spatial part of `a`. -/
@[expose] def mixedOperatorPath (A : C(K, ℝ^3 →ᵇ E →L[ℝ] F)) (a : LiftTangent) :
    C(K,CylinderL2 P E →L[ℝ] CylinderL2 P F) := fullPathMap P (translateCoefficientPath A a.1)

/-- Every derivative of the translated operator path is bounded by the coefficient derivative bound.
-/
theorem mixedOperatorPath_bound (A : C(K, ℝ^3 →ᵇ E →L[ℝ] F))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A)) (n : ℕ) (C : ℝ)
    (hb : ∀ a, ‖iteratedFDeriv ℝ n (translateCoefficientPath A) a‖ ≤ C) (a : LiftTangent) :
    letI : NormedAddCommGroup (CylinderL2 P E) := inferInstance
    letI : NormedSpace ℝ (CylinderL2 P E) := inferInstance
    letI : NormedAddCommGroup (CylinderL2 P F) := inferInstance
    letI : NormedSpace ℝ (CylinderL2 P F) := inferInstance
    letI : NormedAddCommGroup (CylinderL2 P E →L[ℝ] CylinderL2 P F) := inferInstance
    letI : NormedSpace ℝ (CylinderL2 P E →L[ℝ] CylinderL2 P F) := inferInstance
    letI : NormedAddCommGroup (C(K, CylinderL2 P E →L[ℝ] CylinderL2 P F)) := inferInstance
    letI : NormedSpace ℝ (C(K, CylinderL2 P E →L[ℝ] CylinderL2 P F)) := inferInstance
    ‖iteratedFDeriv ℝ n (mixedOperatorPath P A) a‖ ≤ C := by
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
    (F := C(K,ℝ^3 →ᵇ E →L[ℝ] F)) (G := C(K,CylinderL2 P E →L[ℝ] CylinderL2 P F))
    (fullPathMap P) ((hA.comp (ContinuousLinearMap.fst ℝ ℝ^3 ℝ).contDiff).contDiffAt (x := a))
    (n := n) (by simp)
  exact hleft.trans ((mul_le_mul_of_nonneg_right (fullPathMap_norm P)
    (norm_nonneg _)).trans (by simpa only [one_mul] using hright))

end Euler.LpCylinderRectangular
