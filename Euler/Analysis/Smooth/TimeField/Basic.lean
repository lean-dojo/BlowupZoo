/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Smooth bounded time fields

A `SmoothTimeField K E V` is a continuous path `K → (E →ᵇ V)` of smooth bounded fields whose spatial
jets of every order are again continuous paths of bounded fields. These are the coefficient paths of
the flow and correction equations. The basic operations are postcomposition, the derivative field
and reparametrization of time.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

open scoped ContDiff BoundedContinuousFunction

universe u v w z

/-- A compact family of smooth fields with uniformly bounded spatial derivatives.
Each jet is the Fréchet derivative, and varies continuously in the uniform norm. -/
structure SmoothTimeField (K : Type u) (E : Type v) (V : Type w) [TopologicalSpace K]
    [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- The field, as a continuous path of bounded continuous functions. -/
  field : C(K, E →ᵇ V)
  /-- Each time slice is smooth. -/
  smooth : ∀ t, ContDiff ℝ ∞ (field t : E → V)
  /-- The spatial derivative tensors, as continuous paths in the uniform norm. -/
  jet : (n : ℕ) → C(K, E →ᵇ (E [×n]→L[ℝ] V))
  /-- Each jet is the iterated Fréchet derivative of the time slice. -/
  jet_eq : ∀ n t x, jet n t x = iteratedFDeriv ℝ n (field t : E → V) x

namespace SmoothTimeField

variable {K : Type u} {E : Type v} {V : Type w} {W : Type z} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

-- Shortcut instances: without them, instance search does not find the norm of
-- `C(J, E →ᵇ (E [×n]→L[ℝ] V))` in `compTime_jet_norm` below within its default budget.
private local instance : NormedAddCommGroup (E →ᵇ V) := inferInstance
private local instance : NormedSpace ℝ (E →ᵇ V) := inferInstance
private local instance : NormedAddCommGroup (E →ᵇ W) := inferInstance
private local instance : NormedSpace ℝ (E →ᵇ W) := inferInstance
private local instance : NormedAddCommGroup (E →ᵇ (E →L[ℝ] V)) := inferInstance
private local instance : NormedSpace ℝ (E →ᵇ (E →L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance

/-- Postcomposition of a path of bounded fields with a bounded linear map. -/
@[expose] def mapPath (L : V →L[ℝ] W) : C(K, E →ᵇ V) →L[ℝ] C(K, E →ᵇ W) :=
  (L.compLeftContinuousBounded E).compLeftContinuous ℝ K

/-- The path of spatial derivatives, as bounded fields. -/
@[expose] def derivativeField (A : SmoothTimeField K E V) : C(K, E →ᵇ (E →L[ℝ] V)) :=
  mapPath (continuousMultilinearCurryFin1 ℝ E V).toContinuousLinearEquiv.toContinuousLinearMap
    (A.jet 1)

/-- The derivative field evaluates to the derivative. -/
theorem derivativeField_eq (A : SmoothTimeField K E V) (t : K) (x : E) :
    A.derivativeField t x = fderiv ℝ (A.field t : E → V) x := by
  change continuousMultilinearCurryFin1 ℝ E V (A.jet 1 t x) = _
  rw [A.jet_eq]
  apply ContinuousLinearMap.ext
  intro a
  rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  simp

/-- The jets of the derivative field. -/
@[expose] def derivativeJet (A : SmoothTimeField K E V) (n : ℕ) :
    C(K, E →ᵇ (E [×n]→L[ℝ] (E →L[ℝ] V))) :=
  mapPath (K := K) (V := E [×(n + 1)]→L[ℝ] V) (W := E [×n]→L[ℝ] (E →L[ℝ] V))
    (continuousMultilinearCurryRightEquiv' ℝ n E V).toContinuousLinearEquiv.toContinuousLinearMap
    (A.jet (n + 1))

/-- The derivative jets evaluate to iterated derivatives of the derivative. -/
private theorem derivativeJet_eq (A : SmoothTimeField K E V) (n : ℕ) (t : K) (x : E) :
    A.derivativeJet n t x = iteratedFDeriv ℝ n (fderiv ℝ (A.field t : E → V)) x := by
  change continuousMultilinearCurryRightEquiv' ℝ n E V (A.jet (n + 1) t x) = _
  rw [A.jet_eq, iteratedFDeriv_succ_eq_comp_right]
  exact (continuousMultilinearCurryRightEquiv' ℝ n E V).apply_symm_apply _

/-- Differentiate in space, retaining the higher jets by multilinear currying. -/
@[expose] def derivative (A : SmoothTimeField K E V) : SmoothTimeField K E (E →L[ℝ] V) where
  field := A.derivativeField
  smooth t := by
    have he : (A.derivativeField t : E → E →L[ℝ] V) = fderiv ℝ (A.field t : E → V) :=
      funext (A.derivativeField_eq t)
    rw [he]
    exact (A.smooth t).fderiv_right (m := ∞) (by simp)
  jet := A.derivativeJet
  jet_eq n t x := by
    have he : (A.derivativeField t : E → E →L[ℝ] V) = fderiv ℝ (A.field t : E → V) :=
      funext (A.derivativeField_eq t)
    rw [he]
    exact A.derivativeJet_eq n t x

variable {J : Type z} [TopologicalSpace J] [CompactSpace J]

/-- Reparametrize the compact family without changing its spatial derivatives. -/
@[expose] def compTime (A : SmoothTimeField K E V) (f : C(J, K)) : SmoothTimeField J E V where
  field := A.field.comp f
  smooth t := A.smooth (f t)
  jet n := (A.jet n).comp f
  jet_eq n t x := A.jet_eq n (f t) x

/-- Reparametrization evaluates at the reparametrized time. -/
@[simp] theorem compTime_apply (A : SmoothTimeField K E V) (f : C(J, K)) (t : J) (x : E) :
    (A.compTime f).field t x = A.field (f t) x := by rfl

/-- Reparametrization does not increase the sup norm. -/
theorem compTime_norm_le (A : SmoothTimeField K E V) (f : C(J, K)) :
    ‖(A.compTime f).field‖ ≤ ‖A.field‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  exact fun t ↦ A.field.norm_coe_le_norm (f t)

/-- Reparametrization does not increase the jet norms. -/
theorem compTime_jet_norm (A : SmoothTimeField K E V) (f : C(J, K)) (n : ℕ) :
    letI : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
    letI : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
    ‖(A.compTime f).jet n‖ ≤ ‖A.jet n‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro t
  exact (A.jet n).norm_coe_le_norm (f t)

end SmoothTimeField
