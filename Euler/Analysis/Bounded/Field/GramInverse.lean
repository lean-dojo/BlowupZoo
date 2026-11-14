/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Calculus.Inverse.Regularity
import Mathlib.Analysis.Calculus.ContDiff.Operations

public import Euler.Analysis.Bounded.Field.Calculus

/-!
# The inverse Gram field in the uniform space-time norm

For a bounded operator field `Q` with a uniform lower frame bound `c‖v‖² ≤ ‖Q x v‖²`, the pointwise
inverses of the Gram operators `Q x* Q x` form a bounded continuous field of norm at most `c⁻¹`.
This field is the ring inverse of a unit in the Banach algebra of bounded operator fields, so its
time path inherits the smoothness of `Q` in the uniform spatial norm. The Gram operator `T = Pσ FᵀF`
of §3.3 is the model case.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.BoundedFieldGramInverse

open ContinuousLinearMap Euler.BoundedFieldCalculus Euler.TransverseGramInverse
  Euler.CoerciveProjection Euler.InverseRegularity
open scoped BoundedContinuousFunction ContDiff

variable {α U E : Type*} [TopologicalSpace α]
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

private local instance : NormedRing (U →L[ℝ] U) := inferInstance
private local instance : NormedAlgebra ℝ (U →L[ℝ] U) := inferInstance
private local instance : NormedRing (α →ᵇ U →L[ℝ] U) := inferInstance
private local instance : NormedAlgebra ℝ (α →ᵇ U →L[ℝ] U) := inferInstance

/-- The positive Gram coefficient field. -/
def gramField (Q : α →ᵇ U →L[ℝ] E) : α →ᵇ U →L[ℝ] U :=
  compositionMap (adjointMap Q) Q

/-- The Gram field at `x` is the Gram operator of `Q x`. -/
@[simp] theorem gramField_apply (Q : α →ᵇ U →L[ℝ] E) (x : α) : gramField Q x = gram (Q x) := by rfl

variable (Q : α →ᵇ U →L[ℝ] E) (c : ℝ) (hc : 0 < c)
  (hQ : ∀ x v, c * ‖v‖ ^ 2 ≤ ‖Q x v‖ ^ 2)

/-- Continuity of the pointwise coercive inverse. -/
theorem inverseField_continuous : Continuous (fun x ↦ gramInverse (Q x) c hc (hQ x)) := by
  have heq : (fun x ↦ gramInverse (Q x) c hc (hQ x)) = fun x ↦ Ring.inverse (gram (Q x)) := by
    funext x
    exact coerciveInverse_eq_ringInverse (gram (Q x)) c hc (gram_coercive (Q x) c (hQ x))
  rw [heq, continuous_iff_continuousAt]
  intro x
  let e := coerciveEquiv (gram (Q x)) c hc (gram_coercive (Q x) c (hQ x))
  have he : (e.toUnit : U →L[ℝ] U) = gram (Q x) := by
    ext v
    exact coerciveEquiv_apply (gram (Q x)) c hc (gram_coercive (Q x) c (hQ x)) v
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) e.toUnit).continuousAt
  rw [he] at hi
  exact hi.comp (x := x) (gramField Q).continuous.continuousAt

/-- The bounded continuous inverse field, with coercive norm c⁻¹. -/
@[expose] def inverseField : α →ᵇ U →L[ℝ] U :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ gramInverse (Q x) c hc (hQ x))
    (inverseField_continuous Q c hc hQ) c⁻¹ (fun x ↦ norm_gramInverse_le (Q x) c hc (hQ x))

/-- The inverse field at `x` is the inverse of the Gram operator of `Q x`. -/
@[simp] theorem inverseField_apply (x : α) :
    inverseField Q c hc hQ x = gramInverse (Q x) c hc (hQ x) := by rfl

/-- The inverse Gram field has uniform norm at most `c⁻¹`. -/
private theorem inverseField_norm : ‖inverseField Q c hc hQ‖ ≤ c⁻¹ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (inv_nonneg.mpr hc.le) _

/-- This inverse forms a unit in the bounded-field algebra. -/
def gramFieldUnit : (α →ᵇ U →L[ℝ] U)ˣ where
  val := gramField Q
  inv := inverseField Q c hc hQ
  val_inv := by
    apply BoundedContinuousFunction.ext
    intro x
    apply ContinuousLinearMap.ext
    intro v
    exact gram_gramInverse_apply (Q x) c hc (hQ x) v
  inv_val := by
    apply BoundedContinuousFunction.ext
    intro x
    apply ContinuousLinearMap.ext
    intro v
    exact gramInverse_gram_apply (Q x) c hc (hQ x) v

/-- Pointwise inversion equals the Banach-algebra inverse. -/
private theorem inverseField_eq_ringInverse : inverseField Q c hc hQ = Ring.inverse (gramField Q) :=
  (Ring.inverse_unit (M₀ := α →ᵇ U →L[ℝ] U) (gramFieldUnit Q c hc hQ)).symm

section Paths

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] U)) := inferInstance
private local instance : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] U)) := inferInstance

/-- The Gram field as an uniform time path. -/
@[expose] def gramPath (Qp : C(K, α →ᵇ U →L[ℝ] E)) : C(K, α →ᵇ U →L[ℝ] U) :=
  pathCompositionMap (pathAdjointMap Qp) Qp

/-- The Gram path at `t` is the Gram field of `Qp t`. -/
@[simp] theorem gramPath_apply (Qp : C(K, α →ᵇ U →L[ℝ] E)) (t : K) :
    gramPath Qp t = gramField (Qp t) := by rfl

/-- The constructed inverse is continuous in the spatial uniform norm as time varies. -/
@[expose] def inversePath (Qp : C(K, α →ᵇ U →L[ℝ] E))
    (hLower : ∀ t x v, c * ‖v‖ ^ 2 ≤ ‖Qp t x v‖ ^ 2) : C(K, α →ᵇ U →L[ℝ] U) where
  toFun t := inverseField (Qp t) c hc (hLower t)
  continuous_toFun := by
    have heq : (fun t ↦ inverseField (Qp t) c hc (hLower t)) =
        fun t ↦ Ring.inverse (gramField (Qp t)) :=
      funext (fun t ↦ inverseField_eq_ringInverse (Qp t) c hc (hLower t))
    rw [heq, continuous_iff_continuousAt]
    intro t
    exact ((hasFDerivAt_ringInverse (𝕜 := ℝ)
        (gramFieldUnit (Qp t) c hc (hLower t))).continuousAt).comp
      (x := t) (gramPath Qp).continuous.continuousAt

/-- The inverse path at `(t, x)` is the inverse of the Gram operator of `Qp t x`. -/
@[simp] theorem inversePath_apply (Qp : C(K, α →ᵇ U →L[ℝ] E))
    (hLower : ∀ t x v, c * ‖v‖ ^ 2 ≤ ‖Qp t x v‖ ^ 2) (t : K) (x : α) :
    inversePath c hc Qp hLower t x = gramInverse (Qp t x) c hc (hLower t x) := by rfl

/-- The uniform time-space inverse bound is the same coercive bound. -/
theorem inversePath_norm (Qp : C(K, α →ᵇ U →L[ℝ] E))
    (hLower : ∀ t x v, c * ‖v‖ ^ 2 ≤ ‖Qp t x v‖ ^ 2) :
    letI : NormedAddCommGroup (α →ᵇ U →L[ℝ] U) := inferInstance
    ‖inversePath c hc Qp hLower‖ ≤ c⁻¹ := by
  apply (ContinuousMap.norm_le _ (inv_nonneg.mpr hc.le)).2
  intro t
  exact inverseField_norm (Qp t) c hc (hLower t)

/-- The pathwise Gram field is an unit of the full time-space Banach algebra. -/
private def gramPathUnit (Qp : C(K, α →ᵇ U →L[ℝ] E))
    (hLower : ∀ t x v, c * ‖v‖ ^ 2 ≤ ‖Qp t x v‖ ^ 2) : C(K, α →ᵇ U →L[ℝ] U)ˣ where
  val := gramPath Qp
  inv := inversePath c hc Qp hLower
  val_inv := by
    apply ContinuousMap.ext
    intro t
    exact (gramFieldUnit (Qp t) c hc (hLower t)).val_inv
  inv_val := by
    apply ContinuousMap.ext
    intro t
    exact (gramFieldUnit (Qp t) c hc (hLower t)).inv_val

/-- The inverse path is the algebra inverse in the uniform time-space norm. -/
private theorem inversePath_eq_ringInverse (Qp : C(K, α →ᵇ U →L[ℝ] E))
    (hLower : ∀ t x v, c * ‖v‖ ^ 2 ≤ ‖Qp t x v‖ ^ 2) :
    inversePath c hc Qp hLower = Ring.inverse (gramPath Qp) :=
  (Ring.inverse_unit (M₀ := C(K, α →ᵇ U →L[ℝ] U)) (gramPathUnit c hc Qp hLower)).symm

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Smoothness of the uniform Gram coefficient path. -/
theorem gramPath_contDiff (A : P → C(K, α →ᵇ U →L[ℝ] E)) {n : ℕ∞ω} (hA :
      letI : NormedAddCommGroup (α →ᵇ U →L[ℝ] E) := inferInstance
      letI : NormedSpace ℝ (α →ᵇ U →L[ℝ] E) := inferInstance
      letI : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
      letI : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
      ContDiff ℝ n A) :
    letI : NormedAddCommGroup (α →ᵇ U →L[ℝ] U) := inferInstance
    letI : NormedSpace ℝ (α →ᵇ U →L[ℝ] U) := inferInstance
    letI : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] U)) := inferInstance
    letI : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] U)) := inferInstance
    ContDiff ℝ n (fun a ↦ gramPath (A a)) :=
  pathComposition_contDiff (fun a ↦ pathAdjointMap (A a)) A
      ((pathAdjointMap (α := α) (K := K) (U := U) (E := E)).contDiff.comp hA) hA

/-- Smoothness of the constructed inverse in the uniform time-space norm. -/
theorem inversePath_contDiff (A : P → C(K, α →ᵇ U →L[ℝ] E))
    (hLower : ∀ a t x v, c * ‖v‖ ^ 2 ≤ ‖A a t x v‖ ^ 2) {n : ℕ∞ω} (hA :
      letI : NormedAddCommGroup (α →ᵇ U →L[ℝ] E) := inferInstance
      letI : NormedSpace ℝ (α →ᵇ U →L[ℝ] E) := inferInstance
      letI : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
      letI : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] E)) := inferInstance
      ContDiff ℝ n A) :
    letI : NormedAddCommGroup (α →ᵇ U →L[ℝ] U) := inferInstance
    letI : NormedSpace ℝ (α →ᵇ U →L[ℝ] U) := inferInstance
    letI : NormedAddCommGroup (C(K, α →ᵇ U →L[ℝ] U)) := inferInstance
    letI : NormedSpace ℝ (C(K, α →ᵇ U →L[ℝ] U)) := inferInstance
    ContDiff ℝ n (fun a ↦ inversePath c hc (A a) (hLower a)) := by
  have heq : (fun a ↦ inversePath c hc (A a) (hLower a)) =
      Ring.inverse ∘ (fun a ↦ gramPath (A a)) :=
    funext (fun a ↦ inversePath_eq_ringInverse c hc (A a) (hLower a))
  rw [heq, contDiff_iff_contDiffAt]
  intro a
  exact (contDiffAt_ringInverse ℝ (R := C(K, α →ᵇ U →L[ℝ] U))
    (gramPathUnit c hc (A a) (hLower a))).comp a (gramPath_contDiff A hA).contDiffAt

end Paths

end Euler.BoundedFieldGramInverse
