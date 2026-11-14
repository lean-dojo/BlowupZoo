/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Gevrey.Basic
public import Euler.Analysis.Continuous.Time.Integral
import Euler.Analysis.Gevrey.OperatorGevreyCalculus

/-!
# Coefficient multiplication on continuous paths

Pointwise multiplication by a continuous operator path `A` is a bounded linear map on continuous
paths whose norm is at most `‖A‖`. Since it depends bounded-linearly on `A`, its parameter
derivatives and factorial bounds come directly from those of the coefficient.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.ContinuousPathCalculus

open ContinuousLinearMap Euler.ContinuousTimeIntegral Euler.OperatorGevreyCalculus Euler.Gevrey
open scoped ContDiff

variable {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup C(K, E) := inferInstance
private local instance : NormedSpace ℝ C(K, E) := inferInstance
private local instance : NormedAddCommGroup C(K, F) := inferInstance
private local instance : NormedSpace ℝ C(K, F) := inferInstance
private local instance : NormedAddCommGroup C(K, E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ C(K, E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (C(K, E) →L[ℝ] C(K, F)) := inferInstance
private local instance : NormedSpace ℝ (C(K, E) →L[ℝ] C(K, F)) := inferInstance

/-- A bounded linear map in the uniform coefficient norm. -/
@[expose] def coefficientMap : C(K, E →L[ℝ] F) →L[ℝ] (C(K, E) →L[ℝ] C(K, F)) :=
  applyContinuous ℝ K

/-- The coefficient map sends `A` to the multiplier by `A`. -/
@[simp] theorem coefficientMap_apply (A : C(K, E →L[ℝ] F)) : coefficientMap A = multiplier A := by
  rfl

/-- Coefficient lifting to continuous paths is a norm contraction. -/
theorem coefficientMap_norm :
    letI : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
    ‖coefficientMap (K := K) (E := E) (F := F)‖ ≤ 1 :=
  norm_applyContinuous_le K

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Parameter regularity of the continuous multiplier. -/
theorem contDiff_multiplier (A : P → C(K, E →L[ℝ] F)) {n : ℕ∞ω} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun x ↦ multiplier (A x)) := by
  change ContDiff ℝ n ((coefficientMap (K := K) (E := E) (F := F)) ∘ A)
  exact ContDiff.comp (g := coefficientMap (K := K) (E := E) (F := F)) (f := A)
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
      (E := C(K, E →L[ℝ] F)) (F := C(K, E) →L[ℝ] C(K, F)) coefficientMap) hA

/-- Derivative estimates of the continuous multiplier have no amplitude loss. -/
theorem multiplier_bound (A : P → C(K, E →L[ℝ] F)) (hA : ContDiff ℝ ∞ A)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (d : ℕ)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C * majorant R d n) (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y ↦ multiplier (A y)) x‖ ≤ C * majorant R d n :=
  contraction_bound (coefficientMap (K := K) (E := E) (F := F)) coefficientMap_norm
    A hA R C hR hC d hb n x

/-- Pointwise application to a continuous path is smooth. -/
theorem contDiff_apply (A : P → C(K, E →L[ℝ] F)) (f : P → C(K, E))
    {n : ℕ∞ω} (hA : ContDiff ℝ n A) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ multiplier (A x) (f x)) :=
  (contDiff_multiplier A hA).clm_apply hf

/-- The pointwise product obeys the fixed factorial product estimate. -/
theorem apply_bound (A : P → C(K, E →L[ℝ] F)) (f : P → C(K, E))
    (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f)
    (R C D : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D) (c d : ℕ)
    (hA_bound : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C * majorant R c n)
    (hf_bound : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ D * majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y ↦ multiplier (A y) (f y)) x‖ ≤
      (3 * C * D) * majorant R (c + d) n :=
  clm_apply_bound (fun y ↦ multiplier (A y)) f (contDiff_multiplier A hA) hf
    R C D hR hC hD c d (multiplier_bound A hA R C hR hC c hA_bound) hf_bound n x

end Euler.ContinuousPathCalculus
