/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.Data.SourceData

/-!
# Packet coefficients from the physical flow

The flow map of a parent is `x + displacement`, and its Jacobian at `ℓ x` is the frame. When the
parent velocity is a spatial velocity field `u` along the flow and the acceleration is minus a force
field, the first and second frame derivatives are the physical Jacobians composed with the frame.
The strain is then the velocity gradient and the curvature the force derivative, both at the flowed
point, as `M = (∇u)(t, X(t, ℓy))` and `H = (∇²p)(t, X(t, ℓy))` in (3.5) of the paper. The only
matching data are the two Lagrangian laws, with no separate coefficient identities.
`lowBoundsOfPhysical` builds the low-order bounds of a parent from bounds on the physical gradient
at time zero and on the force derivative.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames

open Set ContinuousLinearMap InnerProductSpace Euler.MeanCoefficients EulerMeanHarmonic
open scoped ContDiff

namespace Parent

variable (G : Parent)

/-- The flow map `x + displacement` of the parent. -/
@[expose] def position (t : Icc (0 : ℝ) G.T) (x : ℝ^3) : ℝ^3 :=
  x+G.displacement.field t x

/-- The flow map is the identity at time zero. -/
@[simp] theorem position_initial (x : ℝ^3) : G.position G.zeroTime x=x := by
  change x+G.displacement.field ⟨0,le_rfl,G.T_pos.le⟩ x=x
  rw [G.initial,add_zero]

/-- The flow map has derivative the identity plus the displacement Jacobian. -/
theorem position_hasFDerivAt (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    HasFDerivAt (G.position t) (ContinuousLinearMap.id ℝ ℝ^3+
      fderiv ℝ (G.displacement.field t : ℝ^3 → ℝ^3) x) x :=
  (hasFDerivAt_id x).add
      ((G.displacement.smooth t).differentiable (by norm_num)).differentiableAt.hasFDerivAt

/-- The flow map has the frame as derivative at `ℓ x`. -/
theorem position_frame (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    HasFDerivAt (G.position t) (G.frame.field t x) (G.ell • x) := by
  rw [G.frame_apply]
  exact G.position_hasFDerivAt t (G.ell • x)

variable (u force : Icc (0 : ℝ) G.T → ℝ^3 → ℝ^3)
  (hu : ∀ t x, DifferentiableAt ℝ (u t) x)
  (hf : ∀ t x, DifferentiableAt ℝ (force t) x)
  (hvelocity : ∀ t x, G.velocity.field t x = u t (G.position t x))
  (hacceleration : ∀ t x, G.acceleration.field t x = -(force t (G.position t x)))

include hu hvelocity in
/-- The first frame derivative is the velocity gradient composed with the frame. -/
private theorem first_physical (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    G.first.field t x =
      (fderiv ℝ (u t) (G.position t (G.ell • x))).comp (G.frame.field t x) := by
  rw [G.first_apply]
  have he : (G.velocity.field t : ℝ^3 → ℝ^3) = (u t) ∘ G.position t :=
    funext (hvelocity t)
  rw [he]
  exact ((hu t (G.position t (G.ell • x))).hasFDerivAt.comp (G.ell • x)
    (G.position_frame t x)).fderiv

include hf hacceleration in
/-- The second frame derivative is minus the force derivative composed with the frame. -/
private theorem second_physical (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    G.second.field t x =
      -((fderiv ℝ (force t) (G.position t (G.ell • x))).comp (G.frame.field t x)) := by
  rw [G.second_apply]
  have he : (G.acceleration.field t : ℝ^3 → ℝ^3) = fun y ↦ -(force t (G.position t y)) :=
    funext (hacceleration t)
  rw [he]
  exact (((hf t (G.position t (G.ell • x))).hasFDerivAt.comp (G.ell • x)
    (G.position_frame t x)).neg).fderiv

include hu hvelocity in
/-- The strain is the velocity gradient at the flowed point. -/
theorem strain_physical (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    G.strain.field t x = fderiv ℝ (u t) (G.position t (G.ell • x)) := by
  rw [G.strain_apply,G.first_physical u hu hvelocity]
  apply ContinuousLinearMap.ext
  intro v
  simp only [comp_apply,G.inverse_right]

include hf hacceleration in
/-- The curvature is the force derivative at the flowed point. -/
theorem curvature_physical (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    G.curvature.field t x = fderiv ℝ (force t) (G.position t (G.ell • x)) := by
  rw [G.curvature_apply,G.second_physical force hf hacceleration]
  apply ContinuousLinearMap.ext
  intro v
  simp only [neg_apply,comp_apply,G.inverse_right,neg_neg]

include hu hvelocity in
/-- The initial strain is the velocity gradient at time zero. -/
theorem initialStrain_physical (x : ℝ^3) :
    G.initialStrain.field x = fderiv ℝ (u G.zeroTime) (G.ell • x) := by
  rw [G.initialStrain_apply,G.first_physical u hu hvelocity,G.position_initial,G.frame_initial]
  exact ContinuousLinearMap.comp_id _

/-- The low-order bounds of a parent from bounds on the physical velocity gradient at time zero
and on the pressure-force derivative. -/
@[expose] def lowBoundsOfPhysical (Be Bc L r K : ℝ)
    (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc) (hL : boundaryLocalizationC1 * Bc ≤ L)
    (hr : 0 ≤ r) (hrq : r ≤ 1 / 4) (hK : 0 ≤ K)
    (hexterior : ∀ x, r ≤ ‖x‖ → ∀ v : ℝ^3,
      -Be*‖v‖^2 ≤ ⟪fderiv ℝ (u G.zeroTime) x v,v⟫_ℝ)
    (hcore : ∀ x, ‖x‖ < r → ∀ v : ℝ^3,
      -Bc*‖v‖^2 ≤ ⟪fderiv ℝ (u G.zeroTime) x v,v⟫_ℝ)
    (hpressure : ∀ t x v, ⟪fderiv ℝ (force t) x v,v⟫_ℝ ≤ K*‖v‖^2)
    (hsmall : K*(G.T^2/2)+Be*G.T+boundaryLocalizationC2*Bc*r^3*G.T ≤ 1/2) :
    LowBounds G where
  Be := Be
  Bc := Bc
  L := L
  r := r
  K := K
  Be_nonneg := hBe
  Bc_nonneg := hBc
  L_lower := hL
  r_nonneg := hr
  r_le_quarter := hrq
  K_nonneg := hK
  exterior_lower x hx v := by
    rw [G.initialStrain_physical u hu hvelocity]
    exact hexterior (G.ell • x) hx v
  core_lower x hx v := by
    rw [G.initialStrain_physical u hu hvelocity]
    exact hcore (G.ell • x) hx v
  curvature_upper t x v := by
    rw [G.curvature_physical force hf hacceleration]
    exact hpressure t (G.position t (G.ell • x)) v
  small := hsmall

end Parent
end Euler.ParentPacketFrames
