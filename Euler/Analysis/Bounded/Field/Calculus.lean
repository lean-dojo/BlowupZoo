/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Gevrey.OperatorGevreyCalculus

import Euler.Analysis.Gevrey.Basic
public import Euler.Analysis.Continuous.Path.Composition

/-!
# Composition and adjoint calculus for bounded fields

Composition of operator fields and pointwise adjoints are bounded operations in the uniform field
norm, also over a noncompact spatial domain. Composition is LeanPDE's pointwise bilinear map
`compLeftContinuousBounded₂` applied to `compL`.
Lifting them to continuous paths over a compact time set keeps the norm bounds and gives smoothness
and factorial estimates of the lifted maps. These are the coefficient operations of the forward
generator for the mean inverse of §3.3.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.BoundedFieldCalculus

open ContinuousLinearMap Euler.TransverseGramInverse Euler.OperatorGevreyCalculus Euler.Gevrey
open scoped BoundedContinuousFunction ContDiff

variable {α : Type*} [TopologicalSpace α]

section Composition

variable {U E F : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private local instance : NormedAddCommGroup (U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (U →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ U →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ U →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup ((α →ᵇ U →L[ℝ] E) →L[ℝ] (α →ᵇ U →L[ℝ] F)) :=
    inferInstance
private local instance : NormedSpace ℝ ((α →ᵇ U →L[ℝ] E) →L[ℝ] (α →ᵇ U →L[ℝ] F)) := inferInstance

/-- The composition of two bounded operator fields. -/
@[expose] def compositionMap :
    letI : NormedAddCommGroup (α →ᵇ U →L[ℝ] E) := inferInstance
    letI : NormedSpace ℝ (α →ᵇ U →L[ℝ] E) := inferInstance
    letI : NormedAddCommGroup (α →ᵇ E →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (α →ᵇ E →L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (α →ᵇ U →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (α →ᵇ U →L[ℝ] F) := inferInstance
    (α →ᵇ E →L[ℝ] F) →L[ℝ] (α →ᵇ U →L[ℝ] E) →L[ℝ] (α →ᵇ U →L[ℝ] F) :=
  (compL ℝ U E F).compLeftContinuousBounded₂ α

/-- The composition field at `x` is `A x ∘ B x`. -/
@[simp] theorem compositionMap_apply (A : α →ᵇ E →L[ℝ] F) (B : α →ᵇ U →L[ℝ] E) (x : α) :
    compositionMap A B x = (A x).comp (B x) := by rfl

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedAddCommGroup (C(K, α →ᵇ E →L[ℝ] F)) := inferInstance
private local instance : NormedSpace ℝ (C(K, α →ᵇ E →L[ℝ] F)) := inferInstance
private local instance : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] F)) := inferInstance
private local instance : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] F)) := inferInstance
private local instance : NormedAddCommGroup (C(K, (α →ᵇ U →L[ℝ] E) →L[ℝ] (α →ᵇ U →L[ℝ] F))) :=
    inferInstance
private local instance : NormedSpace ℝ (C(K, (α →ᵇ U →L[ℝ] E) →L[ℝ] (α →ᵇ U →L[ℝ] F))) :=
    inferInstance
private local instance : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] E) →L[ℝ] C(K, α →ᵇ U →L[ℝ] F)) :=
    inferInstance
private local instance : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] E) →L[ℝ] C(K, α →ᵇ U →L[ℝ] F)) :=
    inferInstance

/-- Pointwise spatial composition, uniformly along a compact time path. -/
@[expose] def pathCompositionMap :
    letI : NormedAddCommGroup (α →ᵇ U →L[ℝ] E) := inferInstance
    letI : NormedSpace ℝ (α →ᵇ U →L[ℝ] E) := inferInstance
    letI : NormedAddCommGroup (α →ᵇ E →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (α →ᵇ E →L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (α →ᵇ U →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (α →ᵇ U →L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
    letI : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
    letI : NormedAddCommGroup (C(K, α →ᵇ E →L[ℝ] F)) := inferInstance
    letI : NormedSpace ℝ (C(K, α →ᵇ E →L[ℝ] F)) := inferInstance
    letI : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] F)) := inferInstance
    letI : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] F)) := inferInstance
    C(K, α →ᵇ E →L[ℝ] F) →L[ℝ]
    C(K, α →ᵇ U →L[ℝ] E) →L[ℝ] C(K, α →ᵇ U →L[ℝ] F) := by
  letI : NormedAddCommGroup (α →ᵇ U →L[ℝ] E) := inferInstance
  letI : NormedSpace ℝ (α →ᵇ U →L[ℝ] E) := inferInstance
  letI : NormedAddCommGroup (α →ᵇ E →L[ℝ] F) := inferInstance
  letI : NormedSpace ℝ (α →ᵇ E →L[ℝ] F) := inferInstance
  letI : NormedAddCommGroup (α →ᵇ U →L[ℝ] F) := inferInstance
  letI : NormedSpace ℝ (α →ᵇ U →L[ℝ] F) := inferInstance
  letI : NormedAddCommGroup ((α →ᵇ U →L[ℝ] E) →L[ℝ] (α →ᵇ U →L[ℝ] F)) := inferInstance
  letI : NormedSpace ℝ ((α →ᵇ U →L[ℝ] E) →L[ℝ] (α →ᵇ U →L[ℝ] F)) := inferInstance
  letI : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
  letI : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
  letI : NormedAddCommGroup (C(K, α →ᵇ E →L[ℝ] F)) := inferInstance
  letI : NormedSpace ℝ (C(K, α →ᵇ E →L[ℝ] F)) := inferInstance
  letI : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] F)) := inferInstance
  letI : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] F)) := inferInstance
  letI : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] E) →L[ℝ] C(K, α →ᵇ U →L[ℝ] F)) := inferInstance
  letI : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] E) →L[ℝ] C(K, α →ᵇ U →L[ℝ] F)) := inferInstance
  exact (Euler.ContinuousPathCalculus.coefficientMap (K := K)
      (E := α →ᵇ U →L[ℝ] E) (F := α →ᵇ U →L[ℝ] F)).comp
      ((compositionMap (α := α) (U := U) (E := E) (F := F)).compLeftContinuous ℝ K)

/-- The composition path at `(t, x)` is `A t x ∘ B t x`. -/
@[simp] theorem pathCompositionMap_apply (A : C(K, α →ᵇ E →L[ℝ] F))
    (B : C(K, α →ᵇ U →L[ℝ] E)) (t : K) (x : α) :
    pathCompositionMap A B t x = (A t x).comp (B t x) := by rfl

/-- The pathwise composition map has norm at most one. -/
theorem pathCompositionMap_norm :
    letI : NormedAddCommGroup (α →ᵇ U →L[ℝ] E) := inferInstance
    letI : NormedSpace ℝ (α →ᵇ U →L[ℝ] E) := inferInstance
    letI : NormedAddCommGroup (α →ᵇ E →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (α →ᵇ E →L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (α →ᵇ U →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (α →ᵇ U →L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
    letI : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
    letI : NormedAddCommGroup (C(K, α →ᵇ E →L[ℝ] F)) := inferInstance
    letI : NormedSpace ℝ (C(K, α →ᵇ E →L[ℝ] F)) := inferInstance
    letI : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] F)) := inferInstance
    letI : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] F)) := inferInstance
    letI : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] E) →L[ℝ] C(K, α →ᵇ U →L[ℝ] F)) := inferInstance
    letI : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] E) →L[ℝ] C(K, α →ᵇ U →L[ℝ] F)) := inferInstance
    ‖pathCompositionMap (α := α) (K := K) (U := U) (E := E) (F := F)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  apply opNorm_le_bound _ (norm_nonneg A)
  intro B
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg B))).2
  intro t
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg A) (norm_nonneg B))).2
  intro x
  exact (opNorm_comp_le (A t x) (B t x)).trans
    (mul_le_mul (((A t).norm_coe_le_norm x).trans (A.norm_coe_le_norm t))
      (((B t).norm_coe_le_norm x).trans (B.norm_coe_le_norm t)) (norm_nonneg _) (norm_nonneg A))

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Smoothness of pointwise field composition in the uniform time-space norm. -/
theorem pathComposition_contDiff (A : P → C(K, α →ᵇ E →L[ℝ] F))
    (B : P → C(K, α →ᵇ U →L[ℝ] E)) {n : ℕ∞ω} (hA :
      letI : NormedAddCommGroup (α →ᵇ E →L[ℝ] F) := inferInstance
      letI : NormedSpace ℝ (α →ᵇ E →L[ℝ] F) := inferInstance
      letI : NormedAddCommGroup (C(K, α →ᵇ E →L[ℝ] F)) := inferInstance
      letI : NormedSpace ℝ (C(K, α →ᵇ E →L[ℝ] F)) := inferInstance
      ContDiff ℝ n A) (hB :
      letI : NormedAddCommGroup (α →ᵇ U →L[ℝ] E) := inferInstance
      letI : NormedSpace ℝ (α →ᵇ U →L[ℝ] E) := inferInstance
      letI : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
      letI : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
      ContDiff ℝ n B) :
    letI : NormedAddCommGroup (α →ᵇ U →L[ℝ] E) := inferInstance
    letI : NormedSpace ℝ (α →ᵇ U →L[ℝ] E) := inferInstance
    letI : NormedAddCommGroup (α →ᵇ E →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (α →ᵇ E →L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (α →ᵇ U →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (α →ᵇ U →L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
    letI : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
    letI : NormedAddCommGroup (C(K, α →ᵇ E →L[ℝ] F)) := inferInstance
    letI : NormedSpace ℝ (C(K, α →ᵇ E →L[ℝ] F)) := inferInstance
    letI : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] F)) := inferInstance
    letI : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] F)) := inferInstance
    letI : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] E) →L[ℝ] C(K, α →ᵇ U →L[ℝ] F)) := inferInstance
    letI : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] E) →L[ℝ] C(K, α →ᵇ U →L[ℝ] F)) := inferInstance
    ContDiff ℝ n (fun y ↦ pathCompositionMap (A y) (B y)) :=
  ((ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
    (E := C(K, α →ᵇ E →L[ℝ] F))
    (F := C(K, α →ᵇ U →L[ℝ] E) →L[ℝ] C(K, α →ᵇ U →L[ℝ] F))
    (pathCompositionMap (α := α) (K := K) (U := U) (E := E) (F := F))).comp hA).clm_apply hB

/-- The field product has the same factorial convolution bound. -/
theorem pathComposition_bound (A : P → C(K, α →ᵇ E →L[ℝ] F))
    (B : P → C(K, α →ᵇ U →L[ℝ] E)) (hA :
      letI : NormedAddCommGroup (α →ᵇ E →L[ℝ] F) := inferInstance
      letI : NormedSpace ℝ (α →ᵇ E →L[ℝ] F) := inferInstance
      letI : NormedAddCommGroup (C(K, α →ᵇ E →L[ℝ] F)) := inferInstance
      letI : NormedSpace ℝ (C(K, α →ᵇ E →L[ℝ] F)) := inferInstance
      ContDiff ℝ ∞ A) (hB :
      letI : NormedAddCommGroup (α →ᵇ U →L[ℝ] E) := inferInstance
      letI : NormedSpace ℝ (α →ᵇ U →L[ℝ] E) := inferInstance
      letI : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
      letI : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
      ContDiff ℝ ∞ B)
    (R C D : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D) (c d : ℕ)
    (hbA :
      letI : NormedAddCommGroup (α →ᵇ E →L[ℝ] F) := inferInstance
      letI : NormedSpace ℝ (α →ᵇ E →L[ℝ] F) := inferInstance
      letI : NormedAddCommGroup (C(K, α →ᵇ E →L[ℝ] F)) := inferInstance
      letI : NormedSpace ℝ (C(K, α →ᵇ E →L[ℝ] F)) := inferInstance
      ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C * majorant R c n)
    (hbB :
      letI : NormedAddCommGroup (α →ᵇ U →L[ℝ] E) := inferInstance
      letI : NormedSpace ℝ (α →ᵇ U →L[ℝ] E) := inferInstance
      letI : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
      letI : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
      ∀ n x, ‖iteratedFDeriv ℝ n B x‖ ≤ D * majorant R d n) (n : ℕ) (x : P) :
    letI : NormedAddCommGroup (α →ᵇ U →L[ℝ] E) := inferInstance
    letI : NormedSpace ℝ (α →ᵇ U →L[ℝ] E) := inferInstance
    letI : NormedAddCommGroup (α →ᵇ E →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (α →ᵇ E →L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (α →ᵇ U →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (α →ᵇ U →L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
    letI : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
    letI : NormedAddCommGroup (C(K, α →ᵇ E →L[ℝ] F)) := inferInstance
    letI : NormedSpace ℝ (C(K, α →ᵇ E →L[ℝ] F)) := inferInstance
    letI : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] F)) := inferInstance
    letI : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] F)) := inferInstance
    letI : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] E) →L[ℝ] C(K, α →ᵇ U →L[ℝ] F)) := inferInstance
    letI : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] E) →L[ℝ] C(K, α →ᵇ U →L[ℝ] F)) := inferInstance
    ‖iteratedFDeriv ℝ n (fun y ↦ pathCompositionMap (A y) (B y)) x‖ ≤
      (3 * C * D) * majorant R (c + d) n :=
  bilinear_bound (pathCompositionMap (α := α) (K := K) (U := U) (E := E) (F := F))
    (pathCompositionMap_norm (α := α) (K := K) (U := U) (E := E) (F := F))
    A B hA hB R C D hR hC hD c d hbA hbB n x

end Composition

section Adjoint

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private local instance : NormedAddCommGroup (U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ E →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup ((α →ᵇ U →L[ℝ] E) →L[ℝ] (α →ᵇ E →L[ℝ] U)) :=
    inferInstance
private local instance : NormedSpace ℝ ((α →ᵇ U →L[ℝ] E) →L[ℝ] (α →ᵇ E →L[ℝ] U)) := inferInstance

/-- The adjoint of every bounded coefficient operator. -/
@[expose] def adjointMap : (α →ᵇ U →L[ℝ] E) →L[ℝ] (α →ᵇ E →L[ℝ] U) :=
  (realAdjoint (U := U) (E := E)).compLeftContinuousBounded α

/-- The adjoint field at `x` is the adjoint of `A x`. -/
@[simp] theorem adjointMap_apply (A : α →ᵇ U →L[ℝ] E) (x : α) :
    adjointMap A x = (A x).adjoint := by rfl

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedAddCommGroup (C(K, α →ᵇ E →L[ℝ] U)) := inferInstance
private local instance : NormedSpace ℝ (C(K, α →ᵇ E →L[ℝ] U)) := inferInstance
private local instance : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] E) →L[ℝ] C(K, α →ᵇ E →L[ℝ] U)) :=
    inferInstance
private local instance : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] E) →L[ℝ] C(K, α →ᵇ E →L[ℝ] U)) :=
    inferInstance

/-- The bounded adjoint map on entire coefficient paths. -/
@[expose] def pathAdjointMap : C(K, α →ᵇ U →L[ℝ] E) →L[ℝ] C(K, α →ᵇ E →L[ℝ] U) :=
  (adjointMap (α := α) (U := U) (E := E)).compLeftContinuous ℝ K

omit [CompactSpace K] in
/-- The adjoint path at `(t, x)` is the adjoint of `A t x`. -/
@[simp] theorem pathAdjointMap_apply (A : C(K, α →ᵇ U →L[ℝ] E)) (t : K) (x : α) :
    pathAdjointMap A t x = (A t x).adjoint := by rfl

/-- The pathwise adjoint map has norm at most one. -/
theorem pathAdjointMap_norm :
    letI : NormedAddCommGroup (α →ᵇ U →L[ℝ] E) := inferInstance
    letI : NormedSpace ℝ (α →ᵇ U →L[ℝ] E) := inferInstance
    letI : NormedAddCommGroup (α →ᵇ E →L[ℝ] U) := inferInstance
    letI : NormedSpace ℝ (α →ᵇ E →L[ℝ] U) := inferInstance
    letI : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
    letI : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
    letI : NormedAddCommGroup (C(K, α →ᵇ E →L[ℝ] U)) := inferInstance
    letI : NormedSpace ℝ (C(K, α →ᵇ E →L[ℝ] U)) := inferInstance
    ‖pathAdjointMap (α := α) (K := K) (U := U) (E := E)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg A)).2
  intro t
  apply (BoundedContinuousFunction.norm_le (norm_nonneg A)).2
  intro x
  change ‖(A t x).adjoint‖ ≤ ‖A‖
  rw [LinearIsometryEquiv.norm_map]
  exact ((A t).norm_coe_le_norm x).trans (A.norm_coe_le_norm t)

end Adjoint

end Euler.BoundedFieldCalculus
