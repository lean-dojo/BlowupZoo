/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Stage.Geometry.Source.Assembly
public import Euler.Packets.Forward.Primary.Factorization

/-!
# Data of the first amplification stage

The first amplification stage starts at time zero. Its primary is the homogeneous forward
solution with a fixed initial coordinate, and no stationary-history solve is used. The source
velocity solves (3.9) and the source ray the adjoint equation, with the initial data of the
parent frame.

## Main definitions

* `ParentFrame.forwardError`: the frame error plus `‖∂M‖` times the label radius.
* `ForwardGuards`: the parameters and numerical guards of the first stage.
* `ForwardGuards.initialCoordinate`: the transverse coordinate mapped to the unit vector `v₀`.
* `ForwardGuards.sourceVelocity`: the uncut forward velocity started from that coordinate.

## Main results

* `ForwardGuards.sourceVelocity_equation`, `ForwardGuards.sourceRay_equation`: the source
  velocity solves (3.9) and the source ray solves the adjoint equation.
* `ForwardGuards.scaled_ray_initial`, `ForwardGuards.scaled_velocity_initial`: the scaled ray
  and velocity start at `(0, 0, 1)` and `(0, 1)`.
* `ForwardGuards.sourceError_bound`: the source error is at most the forward error.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.2 and 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2, 2.1, 3.1 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketSourceGeometry

open Set InnerProductSpace ContinuousLinearMap Euler.TransversePacketProvider
  Euler.PacketMovingFrame Euler.PacketNormalizedPrimary Euler.PacketCrossProduct
  Euler.TransverseFrameCoordinates Euler.PacketForwardFactorization

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U}

/-- The forward error, the frame error plus the size of `∂M` times the radius. -/
@[expose] def ParentFrame.forwardError (P : ParentFrame D 0) (radius : ℝ) : ℝ :=
  P.error+‖D.M.derivative.field‖*radius

/-- Guards on the parameters of the first stage. -/
structure ForwardGuards (P : ParentFrame D 0) where
  /-- The radius of the label ball `‖x‖ ≤ radius` on which the stage is controlled. -/
  radius : ℝ
  /-- The reciprocal target parameter: the target time of the stage is `y⁻¹ / σ`. -/
  y : ℝ
  /-- The packet width. -/
  δ : ℝ
  /-- The shear of the child packet. -/
  hchild : ℝ
  /-- The label-ball radius is nonnegative. -/
  radius_nonneg : 0 ≤ radius
  /-- The packet width δ is nonnegative. -/
  delta_nonneg : 0 ≤ δ
  /-- The proposed child shear is nonnegative. -/
  child_nonneg : 0 ≤ hchild
  /-- The old coupling a is at least 1/2. -/
  coupling_lower : 1/2 ≤ P.a
  /-- The old frame shear is positive. -/
  shear_pos : 0 < P.shear
  /-- The frame rate σ is positive. -/
  sigma_pos : 0 < P.sigma
  /-- The frame rate σ is at most 1/4. -/
  sigma_small : P.sigma ≤ 1/4
  /-- The reciprocal target parameter y is positive. -/
  y_pos : 0 < y
  /-- The reciprocal target parameter y is at most 1/2. -/
  y_small : y ≤ 1/2
  /-- The target time y⁻¹/σ lies within the frame horizon. -/
  target_le_horizon : y⁻¹/P.sigma ≤ P.horizon
  /-- The frame horizon is at least one. -/
  horizon_lower : 1 ≤ P.horizon
  /-- The frame horizon extends at most one unit beyond the target time. -/
  short_extension : P.horizon-y⁻¹/P.sigma ≤ 1
  /-- The neighbor-stability error 16(ε*horizon*(4G)² + forwardError radius), multiplied by
  1000000*neighborStabilityConstant*horizon^40, is at most one. -/
  small : 1000000*neighborStabilityConstant*
    (16*(P.epsilon*P.horizon*(4*P.G)^2+P.forwardError radius))*P.horizon^40 ≤ 1
  /-- The deformation at time zero is the identity at every label. -/
  initial_frame : ∀ x, D.F.field ⟨0, le_rfl, D.T_pos.le⟩ x=ContinuousLinearMap.id ℝ ℝ^3
  /-- The reference normal is the cross product of the unit initial phase and velocity rays. -/
  normal_choice : D.m₀=cross (unit (P.m 0)) (unit (P.v 0))

namespace ForwardGuards

variable {P : ParentFrame D 0} (G : ForwardGuards P)

include G in
/-- The coupling `a` is positive. -/
theorem a_pos : 0 < P.a := by linarith only [G.coupling_lower]

include G in
/-- `ε` is positive. -/
theorem epsilon_pos : 0 < P.epsilon :=
  Real.sqrt_pos.mpr (div_pos G.a_pos G.shear_pos)

/-- The forward error is nonnegative. -/
theorem error_nonneg : 0 ≤ P.forwardError G.radius :=
  add_nonneg P.error_nonneg (mul_nonneg (norm_nonneg _) G.radius_nonneg)

/-- The initial coordinate, the preimage of the unit vector `v₀`. -/
@[expose] def initialCoordinate : U := D.R.symm
  ⟨unit (P.v 0), Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
    rw [G.normal_choice, real_inner_comm]
    exact inner_cross_second _ _)⟩

/-- The initial coordinate maps to the unit vector `v₀`. -/
private theorem initialCoordinate_map : (D.R G.initialCoordinate : ℝ^3)=unit (P.v 0) := by
  exact congrArg (fun z : referencePlane D.m₀ ↦ (z : ℝ^3)) (D.R.apply_symm_apply _)

/-- The initial coordinate has norm one. -/
theorem initialCoordinate_norm : ‖G.initialCoordinate‖=1 := by
  rw [← D.R.norm_map G.initialCoordinate]
  change ‖(D.R G.initialCoordinate : ℝ^3)‖=1
  rw [G.initialCoordinate_map]
  exact unit_norm (P.velocity_nonzero 0 ⟨le_rfl, D.T_pos.le⟩)

/-- The initial coordinate is nonzero. -/
theorem initialCoordinate_ne_zero : G.initialCoordinate ≠ 0 := by
  intro hz
  have h := G.initialCoordinate_norm
  rw [hz, norm_zero] at h
  norm_num at h

include G in
/-- The inverse flow derivative at time zero is the identity. -/
private theorem initial_inverse (x : ℝ^3) :
    D.FInv.field ⟨0, le_rfl, D.T_pos.le⟩ x=ContinuousLinearMap.id ℝ ℝ^3 := by
  apply ContinuousLinearMap.ext
  intro v
  have h := D.inverse_left ⟨0, le_rfl, D.T_pos.le⟩ x v
  simpa only [G.initial_frame, ContinuousLinearMap.id_apply] using h

include G in
/-- The source ray at time zero is the cross product of the unit vectors along `m₀` and `v₀`. -/
private theorem initial_normal (x : ℝ^3) : sourceRay D x 0=cross (unit (P.m 0)) (unit (P.v 0)) := by
  change (D.FInv.field (D.clamp 0) x).adjoint D.m₀=_
  rw [show D.clamp 0=⟨0, le_rfl, D.T_pos.le⟩ from Data.clamp_coe D ⟨0, le_rfl, D.T_pos.le⟩,
    G.initial_inverse, adjoint_id, ContinuousLinearMap.id_apply, G.normal_choice]

variable [CompleteSpace U]

/-- The source velocity, the uncut forward velocity. -/
@[expose] def sourceVelocity (x : ℝ^3) (t : ℝ) : ℝ^3 :=
  Euler.PacketForwardFactorization.uncutVelocity D G.initialCoordinate t x

/-- The source velocity at time zero is the unit vector `v₀`. -/
theorem initial_velocity (x : ℝ^3) : G.sourceVelocity x 0=unit (P.v 0) := by
  rw [sourceVelocity, uncutVelocity_initial]
  change D.F.field ⟨0, le_rfl, D.T_pos.le⟩ x (D.R G.initialCoordinate)=_
  rw [G.initial_frame, ContinuousLinearMap.id_apply, G.initialCoordinate_map]

/-- The source velocity solves the primary equation (3.9). -/
theorem sourceVelocity_equation (x : ℝ^3) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (G.sourceVelocity x)
      (-(sourceMatrix D x t) (G.sourceVelocity x t)+
        (2*⟪sourceRay D x t, (sourceMatrix D x t) (G.sourceVelocity x t)⟫_ℝ/
          ‖sourceRay D x t‖^2) • sourceRay D x t) (Icc (0 : ℝ) D.T) t := by
  have h := uncutVelocity_equation D G.initialCoordinate ⟨t, ht⟩ x
  rw [Euler.PacketPrimaryFactorization.physicalGenerator_apply] at h
  have hc : D.clamp t=⟨t, ht⟩ := Data.clamp_coe D ⟨t, ht⟩
  unfold sourceVelocity sourceMatrix sourceRay
  rw [hc]
  exact h

omit [CompleteSpace U] in
/-- The source ray solves the adjoint equation. -/
theorem sourceRay_equation (x : ℝ^3) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (sourceRay D x) (-(sourceMatrix D x t).adjoint (sourceRay D x t))
      (Icc (0 : ℝ) D.T) t := by
  have h := Euler.PacketPrimaryFactorization.canonicalNormal_equation (D := D) ⟨t, ht⟩ x
  have hc : D.clamp t=⟨t, ht⟩ := Data.clamp_coe D ⟨t, ht⟩
  unfold sourceMatrix sourceRay
  rw [hc]
  exact h

/-- At time zero the source velocity is orthogonal to the ray. -/
theorem initial_tangent (x : ℝ^3) : ⟪sourceRay D x 0, G.sourceVelocity x 0⟫_ℝ=0 := by
  rw [G.initial_normal, G.initial_velocity, real_inner_comm]
  exact inner_cross_second _ _

omit [CompleteSpace U] in
include G in
/-- The scaled ray at time zero is `(0, 0, 1)`. -/
theorem scaled_ray_initial (x : ℝ^3) :
    scaledRay P.m P.v (sourceRay D x) 1 0 P.a P.epsilon 0=![0, 0, 1] :=
  scaledRay_initial one_ne_zero (P.ray_nonzero 0 ⟨le_rfl, D.T_pos.le⟩)
    (P.velocity_nonzero 0 ⟨le_rfl, D.T_pos.le⟩) (P.tangent 0 ⟨le_rfl, D.T_pos.le⟩)
    (by simpa only [one_smul] using G.initial_normal x)

/-- The scaled velocity at time zero is `(0, 1)`. -/
theorem scaled_velocity_initial (x : ℝ^3) :
    scaledVelocity P.m P.v (G.sourceVelocity x) 0 P.a P.epsilon 0 0=0 ∧
    scaledVelocity P.m P.v (G.sourceVelocity x) 0 P.a P.epsilon 0 1=1 := by
  have hp : ⟪unit (P.m 0), G.sourceVelocity x 0⟫_ℝ=0 := by
    rw [G.initial_velocity]
    exact unit_inner_zero (P.tangent 0 ⟨le_rfl, D.T_pos.le⟩)
  have hq : ⟪unit (P.v 0), G.sourceVelocity x 0⟫_ℝ=1 := by
    rw [G.initial_velocity]
    exact unit_inner_self (P.velocity_nonzero 0 ⟨le_rfl, D.T_pos.le⟩)
  have h := activation_scaled_velocity (a := P.a) G.epsilon_pos
    (show -(0 : ℝ) ≤ 0 by norm_num) le_rfl hp hq
  simpa only [neg_zero, zero_div] using h.2.2

omit [CompleteSpace U] in
/-- The source error is at most the forward error. -/
theorem sourceError_bound (x : ℝ^3) (hx : ‖x‖ ≤ G.radius)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) D.T) : ‖P.sourceError x t‖ ≤ P.forwardError G.radius := by
  have hd := Euler.PacketActivationHistory.coefficient_difference D.M (D.clamp t) x 0
  rw [sub_zero] at hd
  have hr := P.remainder_bound t ht
  calc
    ‖P.sourceError x t‖ = ‖(sourceMatrix D x t-sourceMatrix D 0 t)+P.sourceError 0 t‖ := by
      congr 1
      unfold ParentFrame.sourceError
      module
    _ ≤ ‖sourceMatrix D x t-sourceMatrix D 0 t‖+‖P.sourceError 0 t‖ := norm_add_le _ _
    _ ≤ ‖D.M.derivative.field‖*‖x‖+P.error := add_le_add hd hr
    _ ≤ ‖D.M.derivative.field‖*G.radius+P.error :=
      add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) le_rfl
    _ = P.forwardError G.radius := by unfold ParentFrame.forwardError; ring

end ForwardGuards
end Euler.PacketSourceGeometry
