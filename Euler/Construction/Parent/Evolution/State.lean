/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.Data.ParticleInverse
import Euler.Analysis.Continuous.InverseDerivative
import Euler.Analysis.Gevrey.Composition.InverseMap

/-!
# The Euler evolution carried by a parent

A `Parent` is kinematic data: a volume-preserving particle map with its velocity and acceleration.
An `Evolution` over a parent adds an Eulerian velocity and pressure that solve the incompressible
Euler equations on the open time interval, with the parent velocity equal to `u(t, X(t,a))`, and a
two-sided inverse of the particle map. From these hypotheses the file derives the acceleration law
`Ẍ = -∇p(t,X)`, smoothness of the spatial slices of velocity and force, and the expression of the
parent strain and curvature as Eulerian derivatives. Spatial smoothness of the inverse comes from
the inverse identities and the unit Jacobian determinant. Evolutions restrict to shorter initial
time intervals.

In the paper's terms, a parent with an evolution is an exact Euler solution `U_{j-1}` of §5.4 (i)
together with its particle map `X`, over which §5.7 builds the frame `F(t, y) = D_a X(t, ℓ y)` of
(3.5). The parent strain and curvature are the velocity gradient `M` and the pressure Hessian `H`
of (5.4), evaluated along `X`.

## Main definitions

* `Euler.ParentPacketFrames.Evolution`: an Euler evolution over a parent.
* `Euler.ParentPacketFrames.Evolution.restrictTime`: its restriction to `[0,S]`.

## Main results

* `Euler.ParentPacketFrames.ParticleInverse.contDiff_field`: every time slice of the inverse
  particle map is smooth.
* `Euler.ParentPacketFrames.Evolution.acceleration_match`: the parent acceleration is
  `-force(t, X(t,x))` on all of `[0,T]`.
* `Euler.ParentPacketFrames.Evolution.strain_eq`, `Euler.ParentPacketFrames.Evolution.curvature_eq`:
  the parent strain and curvature are the Eulerian velocity gradient and pressure Hessian along the
  particle map.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.4 and 5.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 14, 17.1 and 17.2.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames.ParticleInverse

open Set EulerSmoothLimit Euler.ContinuousInverseDerivative Euler.GevreyComposition
open scoped ContDiff Gradient

variable {A : Parent} (I : ParticleInverse A)

/-- The inverse particle map is differentiable, with derivative the stored inverse frame
evaluated at the normalized preimage. -/
private theorem hasFDerivAt_field (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    HasFDerivAt (I.field t)
      (A.inverse.field t (A.ell⁻¹ • I.field t x)) x := by
  apply hasFDerivAt_inverse (A.position t) (I.field t) x
    (A.frame.field t (A.ell⁻¹ • I.field t x))
    (A.inverse.field t (A.ell⁻¹ • I.field t x))
    (I.continuous.uncurry_left t).continuousAt
  · simpa only [smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul] using
      A.position_frame t (A.ell⁻¹ • I.field t x)
  · exact Filter.Eventually.of_forall (I.right_inverse t)
  · exact A.inverse_left t (A.ell⁻¹ • I.field t x)

/-- Every time slice of the inverse particle map is smooth. -/
private theorem contDiff_field (t : Icc (0 : ℝ) A.T) : ContDiff ℝ ∞ (I.field t) := by
  apply contDiff_of_fderiv_eq_comp (I.field t)
    (fun y ↦ A.inverse.field t (A.ell⁻¹ • y))
    (fun x ↦ (I.hasFDerivAt_field t x).differentiableAt)
  · exact (A.inverse.smooth t).comp (contDiff_id.const_smul A.ell⁻¹)
  · exact fun x ↦ (I.hasFDerivAt_field t x).fderiv

end Euler.ParentPacketFrames.ParticleInverse

namespace Euler.ParentPacketFrames

open Set EulerSmoothLimit Euler.Lagrangian Euler.TimeIntervalRestriction
open scoped ContDiff Gradient

/-- An Euler evolution over the parent `A`: an Eulerian velocity and pressure solving the
incompressible Euler equations on the open time interval, whose flow is the particle map of `A`. -/
structure Evolution (A : Parent) where
  /-- A two-sided inverse of the particle map. -/
  inverse : ParticleInverse A
  /-- The Eulerian velocity `u(t,x)`. -/
  velocity : ℝ × ℝ^3 → ℝ^3
  /-- The pressure `p(t,x)`. -/
  pressure : ℝ × ℝ^3 → ℝ
  /-- The pressure gradient `∇p(t,·)` on `[0,T]`. -/
  force : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3
  /-- The pressure-gradient field is jointly continuous on [0,T] × ℝ³. -/
  force_continuous : Continuous (Function.uncurry force)
  /-- The parent velocity is the Eulerian velocity along the particle map. -/
  velocity_match : ∀ t x, A.velocity.field t x=velocity (t,A.position t x)
  /-- The Eulerian velocity is jointly differentiable at each point of (0,T) × ℝ³. -/
  velocity_differentiable : ∀ t ∈ Ioo 0 A.T, ∀ x, DifferentiableAt ℝ velocity (t,x)
  /-- At every t in [0,T], pressure is differentiable in space everywhere. -/
  pressure_differentiable : ∀ (t : Icc (0 : ℝ) A.T) x,
    DifferentiableAt ℝ (fun y ↦ pressure (t,y)) x
  /-- At every t in [0,T], the spatial pressure gradient equals the stored force. -/
  pressure_gradient : ∀ (t : Icc (0 : ℝ) A.T) x,
    ∇ (fun y ↦ pressure (t,y)) x=force t x
  /-- The momentum equation holds on the open interval. -/
  momentum_zero : ∀ t ∈ Ioo 0 A.T, ∀ x, momentumResidual velocity pressure (t,x)=0
  /-- The velocity is divergence free on the open interval. -/
  divergence_zero : ∀ t ∈ Ioo 0 A.T, ∀ x, divergence (fun y ↦ velocity (t,y)) x=0

namespace Evolution

variable {A : Parent} (E : Evolution A)

/-- The parent acceleration is `-force(t, X(t,x))` on all of `[0,T]`. -/
theorem acceleration_match (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    A.acceleration.field t x= -E.force t (A.position t x) :=
  A.acceleration_physical_of_euler E.velocity E.pressure E.force E.force_continuous
    E.pressure_gradient E.velocity_match E.velocity_differentiable E.momentum_zero t x

/-- The Eulerian velocity is the parent velocity composed with the inverse particle map. -/
private theorem velocity_pullback (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    E.velocity (t,x)=A.velocity.field t (E.inverse.field t x) := by
  rw [E.velocity_match,E.inverse.right_inverse]

/-- The force is minus the parent acceleration composed with the inverse particle map. -/
private theorem force_pullback (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    E.force t x= -A.acceleration.field t (E.inverse.field t x) := by
  rw [E.acceleration_match,E.inverse.right_inverse,neg_neg]

/-- Each time slice of the Eulerian velocity is smooth. -/
theorem velocity_smooth (t : Icc (0 : ℝ) A.T) :
    ContDiff ℝ ∞ (fun x ↦ E.velocity (t,x)) := by
  have he : (fun x ↦ E.velocity (t,x))=A.velocity.field t ∘ E.inverse.field t :=
    funext (E.velocity_pullback t)
  rw [he]
  exact (A.velocity.smooth t).comp (E.inverse.contDiff_field t)

/-- Each time slice of the force is smooth. -/
theorem force_smooth (t : Icc (0 : ℝ) A.T) : ContDiff ℝ ∞ (E.force t) := by
  have he : E.force t=(fun x ↦ -A.acceleration.field t (E.inverse.field t x)) :=
    funext (E.force_pullback t)
  rw [he]
  exact ((A.acceleration.smooth t).comp (E.inverse.contDiff_field t)).neg

open InnerProductSpace in
/-- Each time slice of the pressure is smooth. -/
theorem pressure_smooth (t : Icc (0 : ℝ) A.T) : ContDiff ℝ ∞ (fun x ↦ E.pressure (t,x)) := by
  apply contDiff_infty_iff_fderiv.mpr
  refine ⟨E.pressure_differentiable t, ?_⟩
  have he : fderiv ℝ (fun x ↦ E.pressure (t,x)) =
      (toDual ℝ ℝ^3).toContinuousLinearMap ∘ E.force t := by
    funext x
    change fderiv ℝ (fun y ↦ E.pressure (t,y)) x = toDual ℝ ℝ^3 (E.force t x)
    rw [← toDual_gradient, E.pressure_gradient]
  rw [he]
  exact (toDual ℝ ℝ^3).toContinuousLinearMap.contDiff.comp (E.force_smooth t)

/-- The parent strain at `x` is the Eulerian velocity gradient at `X(t, ℓ x)`. -/
theorem strain_eq (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    A.strain.field t x=
      fderiv ℝ (fun y ↦ E.velocity (t,y)) (A.position t (A.ell • x)) :=
  A.strain_physical (fun s y ↦ E.velocity (s,y))
    (fun s y ↦ ((E.velocity_smooth s).differentiable (by simp)).differentiableAt)
    E.velocity_match t x

/-- The parent curvature at `x` is the force gradient (pressure Hessian) at `X(t, ℓ x)`. -/
theorem curvature_eq (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    A.curvature.field t x=fderiv ℝ (E.force t) (A.position t (A.ell • x)) :=
  A.curvature_physical E.force
    (fun s y ↦ ((E.force_smooth s).differentiable (by simp)).differentiableAt)
    E.acceleration_match t x

/-- The restriction of an evolution to the initial interval `[0,S]`, over the restricted parent. -/
@[expose] def restrictTime (S : ℝ) (hS : 0 < S) (hST : S ≤ A.T) :
    Evolution (A.restrictTime S hS hST) where
  inverse := E.inverse.restrictTime S hS hST
  velocity := E.velocity
  pressure := E.pressure
  force t := E.force (initialInclusion A.T S hST t)
  force_continuous := E.force_continuous.comp
    (((initialInclusion A.T S hST).continuous.comp continuous_fst).prodMk continuous_snd)
  velocity_match t x := E.velocity_match (initialInclusion A.T S hST t) x
  velocity_differentiable t ht x := E.velocity_differentiable t ⟨ht.1,ht.2.trans_le hST⟩ x
  pressure_differentiable t x := E.pressure_differentiable (initialInclusion A.T S hST t) x
  pressure_gradient t x := E.pressure_gradient (initialInclusion A.T S hST t) x
  momentum_zero t ht x := E.momentum_zero t ⟨ht.1,ht.2.trans_le hST⟩ x
  divergence_zero t ht x := E.divergence_zero t ⟨ht.1,ht.2.trans_le hST⟩ x

end Evolution
end Euler.ParentPacketFrames
