/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Normed.Operator.Prod

public import Euler.Analysis.Cylinder.Lp.Coefficients.Basic
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-! # Smooth translated coefficients lift to mixed cylinder coefficients

A bounded coefficient field whose spatial translation family is smooth lifts to a smooth family of
cylinder operator paths indexed by covering vectors. Its derivatives keep the bounded-field
derivative bounds. Only translated coefficient regularity is needed, so this applies to the
constructed Gram generator.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpCylinderCoefficients

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderPaths Euler.MeanCoefficients
open scoped BoundedContinuousFunction ContDiff

variable (period : ℝ) [Fact (0 < period)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (S : Set ℝ^3) (hS : MeasurableSet S) (T : ℝ)
  (B : C(Icc (0 : ℝ) T, ℝ^3 →ᵇ V →L[ℝ] V))
  (hB : ContDiff ℝ ∞ (translateCoefficientPath B))

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (V →L[ℝ] V) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (V →L[ℝ] V) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ V →L[ℝ] V) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ V →L[ℝ] V) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,ℝ^3 →ᵇ V →L[ℝ] V) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,ℝ^3 →ᵇ V →L[ℝ] V) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (Supported period V S hS) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (Supported period V S hS) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance :
    NormedAddCommGroup (Supported period V S hS →L[ℝ] Supported period V S hS) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (Supported period V S hS →L[ℝ] Supported period V S hS) :=
  inferInstance

include hB in
/-- The lifted coefficient family is smooth. Only translated coefficient regularity is needed, so
this applies to the constructed Gram generator. -/
theorem mixedCoefficient_contDiff :
    letI : NormedAddCommGroup (Supported period V S hS) := inferInstance
    letI : NormedSpace ℝ (Supported period V S hS) := inferInstance
    letI : NormedAddCommGroup (Supported period V S hS →L[ℝ] Supported period V S hS) :=
      inferInstance
    letI : NormedSpace ℝ (Supported period V S hS →L[ℝ] Supported period V S hS) :=
      inferInstance
    letI : NormedAddCommGroup
        C(Icc (0 : ℝ) T, Supported period V S hS →L[ℝ] Supported period V S hS) := inferInstance
    letI : NormedSpace ℝ
        C(Icc (0 : ℝ) T, Supported period V S hS →L[ℝ] Supported period V S hS) := inferInstance
    ContDiff ℝ ∞
    (fun a : LiftTangent ↦ liftedOperatorPath period S hS T (translateCoefficientPath B a.1)) :=
  (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(Icc (0 : ℝ) T,ℝ^3 →ᵇ V →L[ℝ] V))
    (F := C(Icc (0 : ℝ) T,Supported period V S hS →L[ℝ] Supported period V S hS))
    (liftedOperatorPathMap period S hS T)).comp
      (hB.comp (ContinuousLinearMap.fst ℝ ℝ^3 ℝ).contDiff)

include hB in
/-- All mixed coefficient derivatives keep the bounded-field derivative bound. -/
theorem mixedCoefficient_bound (n : ℕ) (C : ℝ)
    (hb : ∀ a, ‖iteratedFDeriv ℝ n (translateCoefficientPath B) a‖ ≤ C) (a : LiftTangent) :
    letI : NormedAddCommGroup (Supported period V S hS) := inferInstance
    letI : NormedSpace ℝ (Supported period V S hS) := inferInstance
    letI : NormedAddCommGroup (Supported period V S hS →L[ℝ] Supported period V S hS) :=
      inferInstance
    letI : NormedSpace ℝ (Supported period V S hS →L[ℝ] Supported period V S hS) :=
      inferInstance
    letI : NormedAddCommGroup
        C(Icc (0 : ℝ) T, Supported period V S hS →L[ℝ] Supported period V S hS) := inferInstance
    letI : NormedSpace ℝ
        C(Icc (0 : ℝ) T, Supported period V S hS →L[ℝ] Supported period V S hS) := inferInstance
    ‖iteratedFDeriv ℝ n (fun b : LiftTangent ↦ liftedOperatorPath period S hS T
      (translateCoefficientPath B b.1)) a‖ ≤ C := by
  let f := translateCoefficientPath B
  have hright : ‖iteratedFDeriv ℝ n (f ∘ ContinuousLinearMap.fst ℝ ℝ^3 ℝ) a‖ ≤ C := by
    rw [(ContinuousLinearMap.fst ℝ ℝ^3 ℝ).iteratedFDeriv_comp_right hB a (by simp)]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    calc
      _ ≤ ‖iteratedFDeriv ℝ n f a.1‖ * ∏ _i : Fin n, (1 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          (fun _ _ ↦ ContinuousLinearMap.norm_fst_le ℝ ℝ^3 ℝ)
      _ ≤ C := by simpa only [Finset.prod_const_one,mul_one] using hb a.1
  have hleft := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := LiftTangent)
    (F := C(Icc (0 : ℝ) T,ℝ^3 →ᵇ V →L[ℝ] V))
    (G := C(Icc (0 : ℝ) T,Supported period V S hS →L[ℝ] Supported period V S hS))
    (liftedOperatorPathMap period S hS T)
    ((hB.comp (ContinuousLinearMap.fst ℝ ℝ^3 ℝ).contDiff).contDiffAt (x := a)) (n := n) (by simp)
  exact hleft.trans ((mul_le_mul_of_nonneg_right (liftedOperatorPathMap_norm period S hS T)
    (norm_nonneg _)).trans (by simpa only [one_mul] using hright))

end Euler.LpCylinderCoefficients
