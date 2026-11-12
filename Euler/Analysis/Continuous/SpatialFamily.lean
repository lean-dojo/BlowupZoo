/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import CAS.Notation

import Euler.Mean.Localization.Cutoff.Taylor
public import Euler.Analysis.Continuous.Path.Composition

/-!
# Spatial smoothness of families of continuous paths

A family `a ↦ A(a)` of continuous paths on a compact time set, whose pointwise spatial derivatives
of every order are again continuous paths with uniform bounds, is smooth as a map into the uniform
path space. The derivative of the family is the family of pointwise derivatives, proved from a
quadratic Taylor remainder, and the uniform bounds carry over with no loss. This is how translated
coefficients such as the parent gradient `M(t, y + a)` become smooth functions of the translation
`a` in the norms of §3.1.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.1.
-/

public section

noncomputable section

namespace Euler.ContinuousSpatialFamily

open ContinuousLinearMap Filter
open scoped ContDiff Topology

universe u v

section Bundling

variable {K : Type u} [TopologicalSpace K] [CompactSpace K]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] V) := inferInstance
private local instance : NormedAddCommGroup C(K, V) := inferInstance
private local instance : NormedSpace ℝ C(K, V) := inferInstance
private local instance : NormedAddCommGroup C(K, ℝ^3 →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ C(K, ℝ^3 →L[ℝ] V) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] C(K, V)) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] C(K, V)) := inferInstance

/-- The path `t ↦ D t a` of derivatives applied to a fixed direction `a`. -/
def direction (D : C(K, ℝ^3 →L[ℝ] V)) (a : ℝ^3) : C(K, V) :=
  ⟨fun t ↦ D t a, D.continuous.clm_apply continuous_const⟩

/-- `‖t ↦ D t a‖ ≤ ‖D‖ ‖a‖`. -/
private theorem direction_norm_le (D : C(K, ℝ^3 →L[ℝ] V)) (a : ℝ^3) :
    ‖direction D a‖ ≤ ‖D‖ * ‖a‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg D) (norm_nonneg a))).2
  intro t
  exact ((D t).le_opNorm a).trans
    (mul_le_mul_of_nonneg_right (D.norm_coe_le_norm t) (norm_nonneg a))

/-- `a ↦ (t ↦ D t a)` as a linear map. -/
def derivativeLinear (D : C(K, ℝ^3 →L[ℝ] V)) : ℝ^3 →ₗ[ℝ] C(K, V) where
  toFun := direction D
  map_add' a b := by ext t; exact (D t).map_add a b
  map_smul' c a := by ext t; exact (D t).map_smul c a

/-- `a ↦ (t ↦ D t a)` as a continuous linear map. -/
def derivativeMap (D : C(K, ℝ^3 →L[ℝ] V)) : ℝ^3 →L[ℝ] C(K, V) where
  toLinearMap := derivativeLinear D
  cont := AddMonoidHomClass.continuous_of_bound (derivativeLinear D) ‖D‖
    (direction_norm_le D)

/-- The derivative map sends `a` to the path `t ↦ D t a`. -/
@[simp] theorem derivativeMap_apply (D : C(K, ℝ^3 →L[ℝ] V)) (a : ℝ^3) (t : K) :
    derivativeMap D a t = D t a := by rfl

/-- The bundled derivative map has norm at most `‖D‖`. -/
private theorem derivativeMap_norm_le (D : C(K, ℝ^3 →L[ℝ] V)) : ‖derivativeMap D‖ ≤ ‖D‖ :=
  (derivativeMap D).opNorm_le_bound (norm_nonneg D) (direction_norm_le D)

/-- The linear map sending a path of derivatives to its bundled derivative map. -/
def derivativeBundlingLinear : C(K, ℝ^3 →L[ℝ] V) →ₗ[ℝ] (ℝ^3 →L[ℝ] C(K, V)) where
  toFun := derivativeMap
  map_add' D E := by ext a t; rfl
  map_smul' c D := by ext a t; rfl

/-- The continuous linear map sending a path of derivatives to its bundled derivative map. -/
def derivativeBundling : C(K, ℝ^3 →L[ℝ] V) →L[ℝ] (ℝ^3 →L[ℝ] C(K, V)) where
  toLinearMap := derivativeBundlingLinear
  cont := AddMonoidHomClass.continuous_of_bound (derivativeBundlingLinear (K := K) (V := V)) 1
    (fun D ↦ by
      change ‖derivativeMap D‖ ≤ 1 * ‖D‖
      simpa only [one_mul] using derivativeMap_norm_le D)

end Bundling

/-- Continuous spatial derivative paths and finite uniform bounds.
The `jet_eq` field identifies every supplied jet with the ordinary derivative. -/
structure SpatialFamily (K : Type u) [TopologicalSpace K] [CompactSpace K]
    (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- The field at each point, as a continuous function of the parameter. -/
  field : ℝ^3 → C(K, V)
  /-- Each parameter slice is smooth in space. -/
  smooth : ∀ t, ContDiff ℝ ∞ (fun a ↦ field a t)
  /-- The supplied spatial derivative tensors, continuous in the parameter. -/
  jet : (n : ℕ) → ℝ^3 → C(K, ℝ^3 [×n]→L[ℝ] V)
  /-- Each supplied jet is the iterated Fréchet derivative. -/
  jet_eq : ∀ n a t, jet n a t = iteratedFDeriv ℝ n (fun b ↦ field b t) a
  /-- The uniform bound for the derivatives of order `n`. -/
  bound : ℕ → ℝ
  /-- The bounds are nonnegative. -/
  bound_nonneg : ∀ n, 0 ≤ bound n
  /-- The derivatives of order `n` are bounded by `bound n`. -/
  bounded : ∀ n a t, ‖iteratedFDeriv ℝ n (fun b ↦ field b t) a‖ ≤ bound n

namespace SpatialFamily

variable {K : Type u} [TopologicalSpace K] [CompactSpace K]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] V) := inferInstance
private local instance : NormedAddCommGroup C(K, V) := inferInstance
private local instance : NormedSpace ℝ C(K, V) := inferInstance
private local instance : NormedAddCommGroup C(K, ℝ^3 →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ C(K, ℝ^3 →L[ℝ] V) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] C(K, V)) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] C(K, V)) := inferInstance

/-- The path `t ↦ D_a A(a)(t)` of spatial derivatives at `a`. -/
def derivativeField (A : SpatialFamily K V) (a : ℝ^3) : C(K, ℝ^3 →L[ℝ] V) :=
  (continuousMultilinearCurryFin1 ℝ ℝ^3
      V).toContinuousLinearEquiv.toContinuousLinearMap.compLeftContinuous ℝ K
    (A.jet 1 a)

/-- The derivative field is the pointwise Fréchet derivative. -/
theorem derivativeField_eq (A : SpatialFamily K V) (a : ℝ^3) (t : K) :
    A.derivativeField a t = fderiv ℝ (fun b ↦ A.field b t) a := by
  change continuousMultilinearCurryFin1 ℝ ℝ^3 V (A.jet 1 a t) = _
  rw [A.jet_eq]
  apply ContinuousLinearMap.ext
  intro v
  rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  simp

/-- The path of `n`-th derivatives of the first spatial derivative. -/
def derivativeJet (A : SpatialFamily K V) (n : ℕ) (a : ℝ^3) :
    C(K, ℝ^3 [×n]→L[ℝ] (ℝ^3 →L[ℝ] V)) :=
  (continuousMultilinearCurryRightEquiv' ℝ n ℝ^3
      V).toContinuousLinearEquiv.toContinuousLinearMap.compLeftContinuous ℝ K
    (A.jet (n + 1) a)

/-- The derivative jet is the pointwise iterated derivative. -/
private theorem derivativeJet_eq (A : SpatialFamily K V) (n : ℕ) (a : ℝ^3) (t : K) :
    A.derivativeJet n a t = iteratedFDeriv ℝ n (fderiv ℝ (fun b ↦ A.field b t)) a := by
  change continuousMultilinearCurryRightEquiv' ℝ n ℝ^3 V (A.jet (n + 1) a t) = _
  rw [A.jet_eq, iteratedFDeriv_succ_eq_comp_right]
  exact (continuousMultilinearCurryRightEquiv' ℝ n ℝ^3 V).apply_symm_apply _

/-- The family of spatial derivatives, again a spatial family with shifted bounds. -/
def derivative (A : SpatialFamily K V) : SpatialFamily K (ℝ^3 →L[ℝ] V) where
  field := A.derivativeField
  smooth t := by
    have he : (fun a ↦ A.derivativeField a t) = fderiv ℝ (fun a ↦ A.field a t) :=
      funext (fun a ↦ A.derivativeField_eq a t)
    rw [he]
    exact (A.smooth t).fderiv_right (m := ∞) (by simp)
  jet := A.derivativeJet
  jet_eq n a t := by
    have he : (fun b ↦ A.derivativeField b t) = fderiv ℝ (fun b ↦ A.field b t) :=
      funext (fun b ↦ A.derivativeField_eq b t)
    rw [he]
    exact A.derivativeJet_eq n a t
  bound n := A.bound (n + 1)
  bound_nonneg n := A.bound_nonneg (n + 1)
  bounded n a t := by
    have he : (fun b ↦ A.derivativeField b t) = fderiv ℝ (fun b ↦ A.field b t) :=
      funext (fun b ↦ A.derivativeField_eq b t)
    rw [he, norm_iteratedFDeriv_fderiv]
    exact A.bounded (n + 1) a t

/-- The derivative family has bounds shifted by one order. -/
@[simp] theorem derivative_bound (A : SpatialFamily K V) (n : ℕ) :
    A.derivative.bound n = A.bound (n + 1) := by rfl

/-- Quadratic Taylor remainder in the uniform path norm. -/
private theorem taylor_bound (A : SpatialFamily K V) (a b : ℝ^3) :
    ‖A.field b - A.field a - derivativeMap (A.derivative.field a) (b - a)‖ ≤
      A.bound 2 * ‖b - a‖ ^ 2 := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (A.bound_nonneg 2) (sq_nonneg _))).2
  intro t
  change ‖A.field b t - A.field a t - A.derivativeField a t (b - a)‖ ≤ _
  rw [A.derivativeField_eq]
  have hD (x : ℝ^3) : ‖fderiv ℝ (fderiv ℝ (fun y ↦ A.field y t)) x‖ ≤ A.bound 2 := by
    simpa only [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv] using A.bounded 2 x t
  have h := EulerMeanBoundary.norm_linearization_remainder_le
    (fun x ↦ A.field x t) (A.smooth t) (A.bound 2) hD a (b - a)
  simpa only [add_sub_cancel] using h

/-- Differentiability in the uniform path norm, from the pointwise Taylor estimate. -/
theorem hasFDerivAt_field (A : SpatialFamily K V) (a : ℝ^3) :
    HasFDerivAt A.field (derivativeMap (A.derivative.field a)) a := by
  apply hasFDerivAt_iff_tendsto.mpr
  apply squeeze_zero (fun b ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    (g := fun b : ℝ^3 ↦ A.bound 2 * ‖b - a‖)
  · intro b
    calc
      _ ≤ ‖b - a‖⁻¹ * (A.bound 2 * ‖b - a‖ ^ 2) := mul_le_mul_of_nonneg_left
        (A.taylor_bound a b) (inv_nonneg.mpr (norm_nonneg _))
      _ = A.bound 2 * ‖b - a‖ := by grind
  · have hc : Continuous (fun b : ℝ^3 ↦ A.bound 2 * ‖b - a‖) := by fun_prop
    simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto a

/-- The derivative of the family is the bundled family of pointwise derivatives. -/
private theorem fderiv_field (A : SpatialFamily K V) :
    fderiv ℝ A.field = fun a ↦ derivativeBundling (A.derivative.field a) :=
  funext (fun a ↦ (A.hasFDerivAt_field a).fderiv)

/-- Finite-order smoothness, by induction on the order. -/
private theorem contDiff_field_nat (n : ℕ) :
    ∀ (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] (A : SpatialFamily K V),
      ContDiff ℝ n A.field := by
  induction n with
  | zero =>
    intro V _ _ A
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      (fun a ↦ (A.hasFDerivAt_field a).continuousAt))
  | succ n ih =>
    intro V _ _ A
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun a ↦ (A.hasFDerivAt_field a).differentiableAt, by simp, ?_⟩
    rw [A.fderiv_field]
    exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (n : ℕ∞ω))
      (E := C(K, ℝ^3 →L[ℝ] V)) (F := ℝ^3 →L[ℝ] C(K, V))
      (derivativeBundling (K := K) (V := V))).comp (ih (ℝ^3 →L[ℝ] V) A.derivative)

/-- All ordinary pointwise derivatives produce uniform-path smoothness. -/
theorem contDiff_field (A : SpatialFamily K V) : ContDiff ℝ ∞ A.field :=
  contDiff_infty.mpr (fun n ↦ contDiff_field_nat n V A)

end SpatialFamily

end Euler.ContinuousSpatialFamily
