/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Gevrey.OperatorGevreyCalculus

import Euler.Analysis.Gevrey.Basic
public import Euler.Analysis.Continuous.Path.Calculus
public import Euler.Transverse.Frame.Gram.Inverse

/-!
# Composition and adjoints on continuous paths

Pointwise composition and pointwise adjoints of continuous operator paths are bounded bilinear and
linear maps in the uniform norm. Their smoothness in external parameters and their factorial bounds
are therefore derivative statements for bounded maps.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.ContinuousPathComposition

open ContinuousLinearMap Euler.ContinuousTimeIntegral Euler.ContinuousPathCalculus
  Euler.TransverseGramInverse Euler.OperatorGevreyCalculus Euler.Gevrey
open scoped ContDiff

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

section Normed

variable {U E F : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (U →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup ((U →L[ℝ] E) →L[ℝ] U →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ ((U →L[ℝ] E) →L[ℝ] U →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup C(K, E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ C(K, E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup C(K, U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ C(K, U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup C(K, U →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ C(K, U →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup C(K, (U →L[ℝ] E) →L[ℝ] U →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ C(K, (U →L[ℝ] E) →L[ℝ] U →L[ℝ] F) := inferInstance

/-- A fixed bounded map acts pointwise on continuous paths with the same norm bound. -/
theorem postcomposition_norm (A : E →L[ℝ] F) :
    ‖A.compLeftContinuous ℝ K‖ ≤ ‖A‖ :=
  A.norm_compLeftContinuous_le K

/-- Lift the operator composition bilinear map to the coefficient path. -/
@[expose] def compositionLift : C(K, E →L[ℝ] F) →L[ℝ] C(K, (U →L[ℝ] E) →L[ℝ] U →L[ℝ] F) :=
  (compL ℝ U E F).compLeftContinuous ℝ K

include U E F in
/-- The composition lift has norm at most one. -/
private theorem compositionLift_norm : ‖compositionLift (K := K) (U := U) (E := E) (F := F)‖ ≤ 1 :=
  (postcomposition_norm (K := K) (compL ℝ U E F)).trans (norm_compL_le ℝ U E F)

/-- Pointwise composition of two continuous coefficient paths. -/
@[expose] def compose (A : C(K, E →L[ℝ] F)) (B : C(K, U →L[ℝ] E)) : C(K, U →L[ℝ] F) :=
  multiplier (compositionLift A) B

/-- The composed path at `t` is `A t ∘ B t`. -/
@[simp] theorem compose_apply (A : C(K, E →L[ℝ] F)) (B : C(K, U →L[ℝ] E)) (t : K) :
    compose A B t = (A t).comp (B t) := by rfl

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Uniform-norm smoothness of pointwise composition. -/
theorem contDiff_compose (A : P → C(K, E →L[ℝ] F)) (B : P → C(K, U →L[ℝ] E))
    {n : ℕ∞ω} (hA : ContDiff ℝ n A) (hB : ContDiff ℝ n B) :
    ContDiff ℝ n (fun x ↦ compose (A x) (B x)) := by
  have hLift : ContDiff ℝ n (fun x ↦ compositionLift (U := U) (A x)) :=
    ContDiff.comp (g := compositionLift (K := K) (U := U) (E := E) (F := F)) (f := A)
      (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
        (E := C(K, E →L[ℝ] F)) (F := C(K, (U →L[ℝ] E) →L[ℝ] U →L[ℝ] F))
        (compositionLift (K := K) (U := U) (E := E) (F := F))) hA
  exact contDiff_apply (fun x ↦ compositionLift (U := U) (A x)) B hLift hB

/-- Pointwise composition has the same fixed factorial product constant. -/
theorem compose_bound (A : P → C(K, E →L[ℝ] F)) (B : P → C(K, U →L[ℝ] E))
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (R C D : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D) (c d : ℕ)
    (hbA : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C * majorant R c n)
    (hbB : ∀ n x, ‖iteratedFDeriv ℝ n B x‖ ≤ D * majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y ↦ compose (A y) (B y)) x‖ ≤
      (3 * C * D) * majorant R (c + d) n := by
  have hLift : ContDiff ℝ ∞ (fun x ↦ compositionLift (U := U) (A x)) :=
    ContDiff.comp (g := compositionLift (K := K) (U := U) (E := E) (F := F)) (f := A)
      (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
        (E := C(K, E →L[ℝ] F)) (F := C(K, (U →L[ℝ] E) →L[ℝ] U →L[ℝ] F))
        (compositionLift (K := K) (U := U) (E := E) (F := F))) hA
  have hbLift := contraction_bound (compositionLift (K := K) (U := U) (E := E) (F := F))
    compositionLift_norm A hA R C hR hC c hbA
  exact apply_bound (fun y ↦ compositionLift (U := U) (A y)) B hLift hB
    R C D hR hC hD c d hbLift hbB n x

end Normed

section Hilbert

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private local instance : NormedAddCommGroup (U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup C(K, U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ C(K, U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup C(K, E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ C(K, E →L[ℝ] U) := inferInstance

/-- Adjoint at every parameter in the compact path domain. -/
@[expose] def adjointMap : C(K, U →L[ℝ] E) →L[ℝ] C(K, E →L[ℝ] U) :=
  (realAdjoint (U := U) (E := E)).compLeftContinuous ℝ K

omit [CompactSpace K] in
/-- The adjoint path at `t` is the adjoint of `A t`. -/
@[simp] theorem adjointMap_apply (A : C(K, U →L[ℝ] E)) (t : K) :
    adjointMap A t = (A t).adjoint := by rfl

/-- Pointwise adjoints form an isometry, so the adjoint map has norm at most one. -/
private theorem adjointMap_norm : ‖adjointMap (K := K) (U := U) (E := E)‖ ≤ 1 := by
  apply (postcomposition_norm (K := K) (realAdjoint (U := U) (E := E))).trans
  apply opNorm_le_bound _ zero_le_one
  intro A
  change ‖A.adjoint‖ ≤ (1 : ℝ) * ‖A‖
  simp only [LinearIsometryEquiv.norm_map, one_mul, le_refl]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The pointwise adjoint of a smooth family of paths is smooth. -/
theorem contDiff_adjoint (A : P → C(K, U →L[ℝ] E)) {n : ℕ∞ω} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun x ↦ adjointMap (A x)) :=
  ContDiff.comp (g := adjointMap (K := K) (U := U) (E := E)) (f := A)
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
      (E := C(K, U →L[ℝ] E)) (F := C(K, E →L[ℝ] U))
      (adjointMap (K := K) (U := U) (E := E))) hA

/-- Taking adjoints preserves factorial derivative bounds. -/
theorem adjoint_bound (A : P → C(K, U →L[ℝ] E)) (hA : ContDiff ℝ ∞ A)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (d : ℕ)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C * majorant R d n) (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y ↦ adjointMap (A y)) x‖ ≤ C * majorant R d n :=
  contraction_bound (adjointMap (K := K) (U := U) (E := E)) adjointMap_norm A hA R C hR hC d hb n x

end Hilbert

end Euler.ContinuousPathComposition
