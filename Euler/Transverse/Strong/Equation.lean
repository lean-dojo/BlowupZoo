/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Time.Weak.Derivative

public import Euler.Transverse.Frame.CoordinateRegularity
public import Euler.Transverse.Strong.Algebra
public import Euler.Analysis.Time.H1.FieldProduct

/-!
# Strong transverse evolution from the variational solve

The weak identity (3.27) gives an absolutely continuous momentum `Qᵀη_t`. The Gram inverse
`K_R⁻¹` then upgrades the coordinate derivative `ξ_t` to `H¹`. Differentiating the momentum
identity and using `F_tt = -HF` gives the projected equation (3.28).

## Main definitions

* `coordinateSecondDerivative`: the L² field that is shown to be `ξ_tt`.
* `velocityRepresentative`: the velocity `K⁻¹(p - QᵀQ_t ξ)` for a momentum representative `p`.

## Main results

* `coordinateDerivative_eq_inverse_momentum`: `ξ_t = K⁻¹(Qᵀη_t - QᵀQ_t ξ)`.
* `velocityRepresentative_h1`: the velocity is absolutely continuous with derivative
  `coordinateSecondDerivative`.
* `velocityRepresentative_projected_equation`: (3.28) holds a.e.
* `exists_strong_of_weak_momentum`: the weak identity gives `H²` coordinates solving (3.28).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.TransverseStrongEquation

open MeasureTheory Set InnerProductSpace ContinuousLinearMap Euler.TimeLp
  Euler.TerminalTimePrimitive Euler.VolterraConvolution Euler.TimeH1FieldProduct
  Euler.TimeWeakDerivative Euler.TransverseGramInverse Euler.TransverseGramPath
  Euler.TransverseCoordinateRegularity Euler.TransverseMomentumRegularity
  Euler.TransverseStrongAlgebra

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ Q₂ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c)
  (hQ : ∀ t x, c * ‖x‖ ^ 2 ≤ ‖Q t x‖ ^ 2)

/-- The product derivative of `K⁻¹ (Qᵀu - QᵀQ_t ξ)`, an L² field that
`velocityRepresentative_h1` identifies with `ξ_tt`. -/
@[expose] def coordinateSecondDerivative (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (u f : TimeLp T E) : TimeLp T U :=
  let v := coordinateDerivative T hT Q Q₁ c hc hQ u
  let ξ := primitiveTimeLp T hT v
  fieldProductDerivative T hT (gramInversePath T Q c hc hQ)
    (gramInverseDerivativePath T Q Q₁ c hc hQ)
    (momentum T hT Q u - timeMultiplier T hT (mixedPath T Q Q₁) ξ)
    (momentumForcing T hT Q Q₁ H u f -
      fieldProductDerivative T hT (mixedPath T Q Q₁) (mixedDerivativePath T Q Q₁ Q₂) ξ v)

/-- The coordinate velocity `K⁻¹ (p - QᵀQ_t ξ)` recovered from a momentum representative `p`. -/
@[expose] def velocityRepresentative (u : TimeLp T E) (p : ℝ → U) : ℝ → U :=
  fun t ↦ extendPath T hT (gramInversePath T Q c hc hQ) t
    (p t - extendPath T hT (mixedPath T Q Q₁) t
      (coordinatePrimitive T hT Q c hc hQ u t))

variable (hd : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
  (hd₁ : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q₁) (Q₂ t) (Icc (0 : ℝ) T) t)

include hd in
/-- If `η` lies in the range of `Q`, then `ξ_t = K⁻¹ (Qᵀu - QᵀQ_t ξ)` in time L². -/
private theorem coordinateDerivative_eq_inverse_momentum (u : TimeLp T E)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = realPrimitive T u t) :
    coordinateDerivative T hT Q Q₁ c hc hQ u =
      timeMultiplier T hT (gramInversePath T Q c hc hQ)
        (momentum T hT Q u - timeMultiplier T hT (mixedPath T Q Q₁)
          (primitiveTimeLp T hT (coordinateDerivative T hT Q Q₁ c hc hQ u))) := by
  let v := coordinateDerivative T hT Q Q₁ c hc hQ u
  let ξ := primitiveTimeLp T hT v
  let r := momentum T hT Q u - timeMultiplier T hT (mixedPath T Q Q₁) ξ
  apply Lp.ext
  filter_upwards [timeMultiplier_ae T hT (gramInversePath T Q c hc hQ) r,
    Lp.coeFn_sub (momentum T hT Q u) (timeMultiplier T hT (mixedPath T Q Q₁) ξ),
    momentum_ae T hT Q u,
    timeMultiplier_ae T hT (mixedPath T Q Q₁) ξ,
    coordinatePrimitive_ae T hT Q Q₁ c hc hQ hd u,
    coordinateDerivative_reconstruct_ae_of_range T hT Q Q₁ c hc hQ hd u huRange]
    with t hB hr hp hC hξ hu
  change v t = (timeMultiplier T hT (gramInversePath T Q c hc hQ) r) t
  change r t = (momentum T hT Q u) t - (timeMultiplier T hT (mixedPath T Q Q₁) ξ) t at hr
  change ξ t = coordinatePrimitive T hT Q c hc hQ u t at hξ
  rw [hB, hr, hp, hC, hξ]
  exact (gramInverse_adjoint_sub_eq (Q (projIcc 0 T hT t)) (Q₁ (projIcc 0 T hT t))
    c hc (hQ (projIcc 0 T hT t)) (coordinatePrimitive T hT Q c hc hQ u t) (v t) (u t) hu).symm

/-- `K v + QᵀQ_t ξ = p` at every real time, for `v = velocityRepresentative u p`. -/
theorem velocityRepresentative_momentum (u : TimeLp T E) (p : ℝ → U) (t : ℝ) :
    extendPath T hT (gramPath T Q) t (velocityRepresentative T hT Q Q₁ c hc hQ u p t) +
      extendPath T hT (mixedPath T Q Q₁) t (coordinatePrimitive T hT Q c hc hQ u t) = p t := by
  change gram (Q (projIcc 0 T hT t))
    (gramInverse (Q (projIcc 0 T hT t)) c hc (hQ (projIcc 0 T hT t))
      (p t - extendPath T hT (mixedPath T Q Q₁) t
        (coordinatePrimitive T hT Q c hc hQ u t))) + _ = _
  rw [gram_gramInverse_apply, sub_add_cancel]

include hd hd₁ in
/-- If the momentum `Qᵀu` has an absolutely continuous representative `p` with derivative
`momentumForcing`, then `velocityRepresentative u p` is an H¹ representative of `ξ_t` with
derivative `coordinateSecondDerivative`. -/
theorem velocityRepresentative_h1
    (H : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (u f : TimeLp T E)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = realPrimitive T u t)
    (p : ℝ → U) (hpAC : AbsolutelyContinuousOnInterval p 0 T)
    (hp : (momentum T hT Q u : ℝ → U) =ᵐ[timeMeasure T] p)
    (hpder : ∀ᵐ t ∂timeMeasure T, HasDerivAt p (momentumForcing T hT Q Q₁ H u f t) t) :
    AbsolutelyContinuousOnInterval (velocityRepresentative T hT Q Q₁ c hc hQ u p) 0 T ∧
      (coordinateDerivative T hT Q Q₁ c hc hQ u : ℝ → U) =ᵐ[timeMeasure T]
        velocityRepresentative T hT Q Q₁ c hc hQ u p ∧
      ∀ᵐ t ∂timeMeasure T,
        HasDerivAt (velocityRepresentative T hT Q Q₁ c hc hQ u p)
          (coordinateSecondDerivative T hT Q Q₁ Q₂ c hc hQ H u f t) t := by
  let v := coordinateDerivative T hT Q Q₁ c hc hQ u
  let ξ := primitiveTimeLp T hT v
  let C := mixedPath T Q Q₁
  let C₁ := mixedDerivativePath T Q Q₁ Q₂
  let B := gramInversePath T Q c hc hQ
  let B₁ := gramInverseDerivativePath T Q Q₁ c hc hQ
  have hC := fieldProduct_h1 T hT C C₁
    (mixedPath_hasDerivWithinAt T Q Q₁ Q₂ hT hd hd₁) ξ v
    (coordinatePrimitive T hT Q c hc hQ u)
    (coordinatePrimitive_absolutelyContinuous T hT Q Q₁ c hc hQ hd u)
    (coordinatePrimitive_ae T hT Q Q₁ c hc hQ hd u)
    (coordinatePrimitive_hasDerivAt_ae T hT Q Q₁ c hc hQ hd u)
  let r := momentum T hT Q u - timeMultiplier T hT C ξ
  let r₁ := momentumForcing T hT Q Q₁ H u f - fieldProductDerivative T hT C C₁ ξ v
  let rPath := fun t ↦ p t - extendPath T hT C t (coordinatePrimitive T hT Q c hc hQ u t)
  have hr : (r : ℝ → U) =ᵐ[timeMeasure T] rPath := by
    filter_upwards [Lp.coeFn_sub (momentum T hT Q u) (timeMultiplier T hT C ξ), hp, hC.2.1]
      with t hsub hpt hCt
    exact hsub.trans (congrArg₂ (fun a b : U ↦ a - b) hpt hCt)
  have hrder : ∀ᵐ t ∂timeMeasure T, HasDerivAt rPath (r₁ t) t := by
    filter_upwards [hpder, hC.2.2,
      Lp.coeFn_sub (momentumForcing T hT Q Q₁ H u f) (fieldProductDerivative T hT C C₁ ξ v)]
      with t hpt hCt hsub
    rw [hsub]
    exact hpt.sub hCt
  have hB := fieldProduct_h1 T hT B B₁
    (gramInversePath_hasDerivWithinAt T Q Q₁ c hc hQ hT hd) r r₁ rPath
    (hpAC.sub hC.1) hr hrder
  refine ⟨hB.1, ?_, hB.2.2⟩
  have heq := coordinateDerivative_eq_inverse_momentum T hT Q Q₁ c hc hQ hd u huRange
  rw [heq]
  exact hB.2.1

include hd hd₁ in
/-- Under the frame equation `Q₂ = -HQ`, the coordinate second derivative satisfies (3.28),
`K ξ_tt = Qᵀ(f - 2 Q_t ξ_t)`, almost everywhere. -/
theorem velocityRepresentative_projected_equation
    (H : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (u f : TimeLp T E)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = realPrimitive T u t)
    (hframe : ∀ t, Q₂ t = -((H t).comp (Q t)))
    (p : ℝ → U) (hpAC : AbsolutelyContinuousOnInterval p 0 T)
    (hp : (momentum T hT Q u : ℝ → U) =ᵐ[timeMeasure T] p)
    (hpder : ∀ᵐ t ∂timeMeasure T, HasDerivAt p (momentumForcing T hT Q Q₁ H u f t) t) :
    ∀ᵐ t ∂timeMeasure T,
      gram (extendPath T hT Q t) (coordinateSecondDerivative T hT Q Q₁ Q₂ c hc hQ H u f t) =
        (extendPath T hT Q t).adjoint
          (f t - (2 : ℝ) • extendPath T hT Q₁ t
            (coordinateDerivative T hT Q Q₁ c hc hQ u t)) := by
  have hV := velocityRepresentative_h1 T hT Q Q₁ Q₂ c hc hQ hd hd₁ H u f huRange p hpAC hp hpder
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0 : ℝ) T :=
    ae_restrict_mem measurableSet_Icc
  have hG := operatorPath_hasDerivAt_ae T hT (gramPath T Q) (gramDerivativePath T Q Q₁)
    (gramPath_hasDerivWithinAt T Q Q₁ hT hd)
  have hC := operatorPath_hasDerivAt_ae T hT (mixedPath T Q Q₁) (mixedDerivativePath T Q Q₁ Q₂)
    (mixedPath_hasDerivWithinAt T Q Q₁ Q₂ hT hd hd₁)
  filter_upwards [hmem, hG, hC, hV.2.1, hV.2.2,
    coordinatePrimitive_hasDerivAt_ae T hT Q Q₁ c hc hQ hd u,
    hpder, momentumForcing_ae T hT Q Q₁ H u f,
    coordinateDerivative_reconstruct_ae_of_range T hT Q Q₁ c hc hQ hd u huRange]
    with t ht hGt hCt hvt hvdt hξt hpt hft hut
  have hbalanceDer := (hGt.clm_apply hvdt).add (hCt.clm_apply hξt)
  have hbalance := hpt.unique (hbalanceDer.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦
      (velocityRepresentative_momentum T hT Q Q₁ c hc hQ u p s).symm))
  rw [hft, ← hvt] at hbalance
  have hη := coordinatePrimitive_reconstruct_of_range T hT Q c hc hQ u huRange ⟨t, ht⟩
  rw [← hη] at hbalance
  simp only [extendPath, projIcc_of_mem hT ht] at hbalance hut ⊢
  exact projected_equation_of_momentum_balance (Q ⟨t, ht⟩) (Q₁ ⟨t, ht⟩) (Q₂ ⟨t, ht⟩)
    (H ⟨t, ht⟩) (coordinatePrimitive T hT Q c hc hQ u t)
    (coordinateDerivative T hT Q Q₁ c hc hQ u t)
    (coordinateSecondDerivative T hT Q Q₁ Q₂ c hc hQ H u f t) (u t) (f t)
    hut (hframe ⟨t, ht⟩) (by
      change _ =
        ((Q₁ ⟨t, ht⟩).adjoint.comp (Q ⟨t, ht⟩) +
          (Q ⟨t, ht⟩).adjoint.comp (Q₁ ⟨t, ht⟩))
          (coordinateDerivative T hT Q Q₁ c hc hQ u t) +
        gram (Q ⟨t, ht⟩) (coordinateSecondDerivative T hT Q Q₁ Q₂ c hc hQ H u f t) +
        (((Q₁ ⟨t, ht⟩).adjoint.comp (Q₁ ⟨t, ht⟩) +
          (Q ⟨t, ht⟩).adjoint.comp (Q₂ ⟨t, ht⟩))
          (coordinatePrimitive T hT Q c hc hQ u t) +
        (Q ⟨t, ht⟩).adjoint ((Q₁ ⟨t, ht⟩)
          (coordinateDerivative T hT Q Q₁ c hc hQ u t))) at hbalance
      simpa only [add_assoc] using hbalance)

include hd hd₁ in
/-- A solution of the weak momentum identity from (3.27), with frame equation `Q₂ = -HQ`, has
`H²` coordinates `ξ` solving (3.28) almost everywhere. -/
theorem exists_strong_of_weak_momentum (hTpos : 0 < T)
    (H : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (u f : TimeLp T E)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = realPrimitive T u t)
    (hframe : ∀ t, Q₂ t = -((H t).comp (Q t)))
    (hweak : ∀ v : TimeLp T U, initialTrace T hT v = 0 →
      ⟪momentum T hT Q u, v⟫_ℝ =
        -⟪momentumForcing T hT Q Q₁ H u f, primitiveTimeLp T hT v⟫_ℝ) :
    ∃ v : ℝ → U,
      AbsolutelyContinuousOnInterval (coordinatePrimitive T hT Q c hc hQ u) 0 T ∧
      AbsolutelyContinuousOnInterval v 0 T ∧
      (coordinateDerivative T hT Q Q₁ c hc hQ u : ℝ → U) =ᵐ[timeMeasure T] v ∧
      (∀ᵐ t ∂timeMeasure T, HasDerivAt (coordinatePrimitive T hT Q c hc hQ u) (v t) t) ∧
      (∀ᵐ t ∂timeMeasure T,
        HasDerivAt v (coordinateSecondDerivative T hT Q Q₁ Q₂ c hc hQ H u f t) t) ∧
      ∀ᵐ t ∂timeMeasure T,
        gram (extendPath T hT Q t) (coordinateSecondDerivative T hT Q Q₁ Q₂ c hc hQ H u f t) =
          (extendPath T hT Q t).adjoint (f t - (2 : ℝ) • extendPath T hT Q₁ t (v t)) := by
  obtain ⟨p, hpAC, hp, hpder⟩ := exists_ac_representative_of_weak T hTpos
    (momentum T hT Q u) (momentumForcing T hT Q Q₁ H u f) hweak
  have hV := velocityRepresentative_h1 T hT Q Q₁ Q₂ c hc hQ hd hd₁ H u f huRange p hpAC hp hpder
  refine ⟨velocityRepresentative T hT Q Q₁ c hc hQ u p,
    coordinatePrimitive_absolutelyContinuous T hT Q Q₁ c hc hQ hd u,
    hV.1, hV.2.1, ?_, hV.2.2, ?_⟩
  · filter_upwards [coordinatePrimitive_hasDerivAt_ae T hT Q Q₁ c hc hQ hd u,
      hV.2.1] with t hdt hvt
    rw [← hvt]
    exact hdt
  · filter_upwards [velocityRepresentative_projected_equation T hT Q Q₁ Q₂ c hc hQ hd hd₁
      H u f huRange hframe p hpAC hp hpder, hV.2.1] with t he ht
    rw [← ht]
    exact he

end Euler.TransverseStrongEquation
