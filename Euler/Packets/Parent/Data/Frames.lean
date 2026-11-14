/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Smooth.TimeField.Calculus.Precomp
import Euler.Analysis.Smooth.TimeField.Paths.TimeJets
public import Euler.Analysis.Smooth.TimeField.Bilinear
public import Euler.Analysis.Smooth.TimeField.Algebra
public import Euler.Packets.Coefficients.Cofactor.Operator
public import Euler.Analysis.Bounded.Coefficient.Smooth

/-!
# Parents and their packet coefficients

A `Parent` is kinematic data: a displacement on a lifetime `[0,T]` with its velocity and
acceleration as time derivatives, vanishing at time zero, whose flow Jacobian has determinant one at
the scaled points `ℓ x`. Nothing here links it to the Euler equations; that link is made in
`Evolution`. From this data the packet coefficients are built directly. The frame is the Jacobian of
the flow map at `ℓ x` and the inverse is its polynomial cofactor, so no separate inverse evolution
is assumed. The strain and the Jacobi curvature are products of the first and second frame
derivatives with the inverse. The identities `det F = 1`, `F(0) = I`, `Fₜ = MF` and `Fₜₜ = -HF` of
(3.5) and (3.6) in the paper then follow from the displacement data.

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

open Set ContinuousLinearMap Euler.MeanCoefficients Euler.PacketCofactor Euler.PacketPiola
open scoped ContDiff BoundedContinuousFunction

/-- Kinematic parent data: a displacement with two time derivatives, zero at time zero, whose
flow Jacobian at `ℓ x` has determinant one. -/
structure Parent where
  /-- The lifetime: the parent lives on `[0,T]`. -/
  T : ℝ
  /-- The parent has strictly positive lifespan T. -/
  T_pos : 0 < T
  /-- The localization length `ℓ ∈ (0,1]`. -/
  ell : ℝ
  /-- The parent localization length ℓ is positive. -/
  ell_pos : 0 < ell
  /-- The parent localization length ℓ is at most one. -/
  ell_le_one : ell ≤ 1
  /-- The displacement `X(t, a) - a` of the flow map. -/
  displacement : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 ℝ^3
  /-- The Lagrangian velocity, the time derivative of `displacement`. -/
  velocity : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 ℝ^3
  /-- The Lagrangian acceleration, the time derivative of `velocity`. -/
  acceleration : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 ℝ^3
  /-- The parent velocity is the time derivative of particle displacement on [0,T], including
  within derivatives at the endpoints. -/
  displacement_time : SmoothTimeField.TimeDerivative T T_pos.le displacement velocity
  /-- The parent acceleration is the time derivative of particle velocity on [0,T], including
  within derivatives at the endpoints. -/
  velocity_time : SmoothTimeField.TimeDerivative T T_pos.le velocity acceleration
  /-- The particle displacement is zero at time zero, so the initial particle map is the
  identity. -/
  initial : ∀ x, displacement.field ⟨0,le_rfl,T_pos.le⟩ x=0
  /-- At every time and rescaled label ℓx, the particle deformation I + ∇displacement has
  determinant one. -/
  determinant : ∀ (t : Icc (0 : ℝ) T) x,
    (operatorMatrix (ContinuousLinearMap.id ℝ ℝ^3+
      fderiv ℝ (displacement.field t : ℝ^3 → ℝ^3) (ell • x))).det=1

namespace Parent

variable (G : Parent)

/-- The initial time of the lifetime. -/
@[expose] def zeroTime : Icc (0 : ℝ) G.T := ⟨0,le_rfl,G.T_pos.le⟩

/-- The frame: the Jacobian of the flow map at `ℓ x`. -/
@[expose] def frame : SmoothTimeField (Icc (0 : ℝ) G.T) ℝ^3 EndSpace :=
  (SmoothTimeField.constant (ContinuousLinearMap.id ℝ ℝ^3)).add
    (G.displacement.derivative.precompLinear (G.ell • ContinuousLinearMap.id ℝ ℝ^3))

/-- The first time derivative of the frame: the velocity Jacobian at `ℓ x`. -/
@[expose] def first : SmoothTimeField (Icc (0 : ℝ) G.T) ℝ^3 EndSpace :=
  G.velocity.derivative.precompLinear (G.ell • ContinuousLinearMap.id ℝ ℝ^3)

/-- The second time derivative of the frame: the acceleration Jacobian at `ℓ x`. -/
@[expose] def second : SmoothTimeField (Icc (0 : ℝ) G.T) ℝ^3 EndSpace :=
  G.acceleration.derivative.precompLinear (G.ell • ContinuousLinearMap.id ℝ ℝ^3)

/-- The inverse frame, the cofactor of the frame. -/
@[expose] def inverse : SmoothTimeField (Icc (0 : ℝ) G.T) ℝ^3 EndSpace :=
  SmoothTimeField.bilinear cofactorBilinear G.frame G.frame

/-- The strain `F' F⁻¹`. -/
@[expose] def strain : SmoothTimeField (Icc (0 : ℝ) G.T) ℝ^3 EndSpace :=
  SmoothTimeField.bilinear (compL ℝ ℝ^3 ℝ^3 ℝ^3) G.first G.inverse

/-- The Jacobi curvature `-F'' F⁻¹`. -/
@[expose] def curvature : SmoothTimeField (Icc (0 : ℝ) G.T) ℝ^3 EndSpace :=
  (SmoothTimeField.bilinear (compL ℝ ℝ^3 ℝ^3 ℝ^3) G.second G.inverse).map
    (-ContinuousLinearMap.id ℝ EndSpace)

/-- The frame is the identity plus the displacement Jacobian at `ℓ x`. -/
@[simp] theorem frame_apply (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    G.frame.field t x = ContinuousLinearMap.id ℝ ℝ^3+
      fderiv ℝ (G.displacement.field t : ℝ^3 → ℝ^3) (G.ell • x) := by
  change ContinuousLinearMap.id ℝ ℝ^3+G.displacement.derivativeField t (G.ell • x) = _
  rw [SmoothTimeField.derivativeField_eq]

/-- The first frame derivative is the velocity Jacobian at `ℓ x`. -/
@[simp] theorem first_apply (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    G.first.field t x = fderiv ℝ (G.velocity.field t : ℝ^3 → ℝ^3) (G.ell • x) :=
  G.velocity.derivativeField_eq t (G.ell • x)

/-- The second frame derivative is the acceleration Jacobian at `ℓ x`. -/
@[simp] theorem second_apply (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    G.second.field t x = fderiv ℝ (G.acceleration.field t : ℝ^3 → ℝ^3) (G.ell • x) :=
  G.acceleration.derivativeField_eq t (G.ell • x)

/-- The inverse frame is the adjugate of the frame. -/
@[simp] theorem inverse_apply (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    G.inverse.field t x = adjugate (G.frame.field t x) := by rfl

/-- The strain is the first frame derivative composed with the inverse. -/
@[simp] theorem strain_apply (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    G.strain.field t x = (G.first.field t x).comp (G.inverse.field t x) := by rfl

/-- The curvature is minus the second frame derivative composed with the inverse. -/
@[simp] theorem curvature_apply (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    G.curvature.field t x = -((G.second.field t x).comp (G.inverse.field t x)) := by rfl

/-- The frame has determinant one. -/
theorem frame_det (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    (operatorMatrix (G.frame.field t x)).det=1 := by
  rw [G.frame_apply]
  exact G.determinant t x

/-- The inverse frame is a left inverse of the frame. -/
theorem inverse_left (t : Icc (0 : ℝ) G.T) (x v : ℝ^3) :
    G.inverse.field t x (G.frame.field t x v)=v :=
  congrArg (fun A : EndSpace ↦ A v) (adjugate_comp (G.frame.field t x) (G.frame_det t x))

/-- The inverse frame is a right inverse of the frame. -/
theorem inverse_right (t : Icc (0 : ℝ) G.T) (x v : ℝ^3) :
    G.frame.field t x (G.inverse.field t x v)=v :=
  congrArg (fun A : EndSpace ↦ A v) (comp_adjugate (G.frame.field t x) (G.frame_det t x))

/-- The frame has the first frame derivative as its time derivative. -/
theorem frame_time : SmoothTimeField.TimeDerivative G.T G.T_pos.le G.frame G.first := by
  have h := (SmoothTimeField.TimeDerivative.derivative G.T G.T_pos.le
    G.displacement G.velocity G.displacement_time).precompLinear
        (G.ell • ContinuousLinearMap.id ℝ ℝ^3)
  intro t x
  exact (h t x).const_add (ContinuousLinearMap.id ℝ ℝ^3)

/-- The first frame derivative has the second as its time derivative. -/
theorem first_time : SmoothTimeField.TimeDerivative G.T G.T_pos.le G.first G.second :=
  (SmoothTimeField.TimeDerivative.derivative G.T G.T_pos.le G.velocity G.acceleration
    G.velocity_time).precompLinear
    (G.ell • ContinuousLinearMap.id ℝ ℝ^3)

/-- The frame is the identity at time zero. -/
theorem frame_initial (x : ℝ^3) :
    G.frame.field G.zeroTime x = ContinuousLinearMap.id ℝ ℝ^3 := by
  rw [G.frame_apply]
  have he : (G.displacement.field G.zeroTime : ℝ^3 → ℝ^3) = fun _ ↦ 0 := funext G.initial
  have hd : fderiv ℝ (fun _ : ℝ^3 ↦ (0 : ℝ^3)) (G.ell • x) = 0 :=
    (hasFDerivAt_const (0 : ℝ^3) (G.ell • x)).fderiv
  rw [he,hd,add_zero]

/-- The inverse frame is the identity at time zero. -/
theorem inverse_initial (x v : ℝ^3) : G.inverse.field G.zeroTime x v=v := by
  have h := G.inverse_left G.zeroTime x v
  rwa [G.frame_initial,ContinuousLinearMap.id_apply] at h

/-- The first frame derivative is the strain applied to the frame. -/
theorem strain_equation (t : Icc (0 : ℝ) G.T) (x v : ℝ^3) :
    G.first.field t x v = G.strain.field t x (G.frame.field t x v) := by
  rw [G.strain_apply,comp_apply,G.inverse_left]

/-- The second frame derivative is minus the curvature applied to the frame. -/
theorem second_equation (t : Icc (0 : ℝ) G.T) (x v : ℝ^3) :
    G.second.field t x v = -(G.curvature.field t x (G.frame.field t x v)) := by
  rw [G.curvature_apply,neg_apply,comp_apply,G.inverse_left,neg_neg]

/-- The strain at time zero as a bounded smooth field. -/
@[expose] def initialStrain : BoundedSmoothField EndSpace where
  field := G.first.field G.zeroTime
  smooth := G.first.smooth G.zeroTime
  bounded n := ⟨‖G.first.jet n G.zeroTime‖,fun x ↦ by
    rw [← G.first.jet_eq]
    exact (G.first.jet n G.zeroTime).norm_coe_le_norm x⟩

/-- The initial strain is the first frame derivative at time zero. -/
@[simp] theorem initialStrain_apply (x : ℝ^3) :
    G.initialStrain.field x = G.first.field G.zeroTime x := by rfl

end Parent
end Euler.ParentPacketFrames
