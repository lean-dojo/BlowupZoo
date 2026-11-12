/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Stage.Geometry.Forward.Data
public import Euler.Construction.Stage.Geometry.SourceGrowth

/-!
# Amplification geometry of the first stage

The first normal stage satisfies the physical amplification geometry of §4. The source normal,
the primary and all the ODEs are the forward fields, with exact initial data at time zero. On
the half ball this gives the physical growth.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

noncomputable section

namespace Euler.PacketSourceGeometry.ForwardGuards

open Set InnerProductSpace Euler.TransversePacketProvider Euler.PacketMovingFrame
  Euler.PacketGeometrySourceGrowth Euler.PacketSourcePropagator

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {P : ParentFrame D 0} (G : ForwardGuards P)

omit [CompleteSpace U] in
/-- The forward error is at most the scaled error. -/
private theorem error_le_scaled_error : P.forwardError G.radius ≤
    16*(P.epsilon*P.horizon*(4*P.G)^2+P.forwardError G.radius) := by
  have he := G.error_nonneg
  have hbase : 0 ≤ P.epsilon*P.horizon*(4*P.G)^2 :=
    mul_nonneg (mul_nonneg G.epsilon_pos.le (zero_le_one.trans G.horizon_lower)) (sq_nonneg _)
  linarith only [he, hbase]

/-- The physical geometry data of the first stage on `Ω`. -/
@[expose] def geometryData (Ω : Set ℝ^3) (h0 : 0 ∈ Ω) (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ G.radius) :
    PhysicalGeometryData {x : ℝ^3 // x ∈ Ω} where
  center := ⟨0, h0⟩
  B := P.B
  B₁ := P.B₁
  M := fun x ↦ sourceMatrix D x
  E := fun x ↦ P.sourceError x
  m := P.m
  v := P.v
  r := fun x ↦ sourceRay D x
  w := fun x ↦ G.sourceVelocity x
  c := P.c
  s₀ := 1
  t₀ := 0
  a := P.a
  ε := P.epsilon
  σ := P.sigma
  y := G.y
  Θ := P.horizon
  H := P.horizon
  G := P.G
  d := P.forwardError G.radius
  lam := 0
  δ := G.δ
  hchild := G.hchild
  S := Icc 0 D.T
  sigma_pos := G.sigma_pos
  sigma_small := G.sigma_small
  y_pos := G.y_pos
  y_small := G.y_small
  target_le_horizon := G.target_le_horizon
  horizon_le_Theta := le_rfl
  short_extension := G.short_extension
  a_lower := G.coupling_lower
  epsilon_pos := G.epsilon_pos
  one_le_Theta := G.horizon_lower
  G_lower := P.G_lower
  d_nonneg := G.error_nonneg
  ray_scale_pos := zero_lt_one
  slope_nonneg := le_rfl
  delta_nonneg := G.delta_nonneg
  child_nonneg := G.child_nonneg
  small := G.small
  time_maps := activation_horizon_maps 0 D.T P.a P.epsilon G.a_pos G.epsilon_pos
  M_continuous := fun x ↦ (sourceMatrix_continuous D x).continuousOn
  B_derivative := P.B_derivative
  old_ray_equation := P.ray_equation
  old_velocity_equation := P.velocity_equation
  ray_equation := fun x t ht ↦ ForwardGuards.sourceRay_equation x t ht
  velocity_equation := fun x t ht ↦ G.sourceVelocity_equation x t ht
  old_ray_nonzero := P.ray_nonzero
  old_velocity_nonzero := P.velocity_nonzero
  old_tangent := P.tangent
  initial_tangent := fun x ↦ G.initial_tangent x
  B_bound := P.B_bound
  B_derivative_bound := P.B₁_bound
  E_bound := fun x t ht ↦ G.sourceError_bound x (hΩ x x.property) t ht
  parent_decomposition := by
    intro x t _
    unfold ParentFrame.sourceError
    module
  initial_coupling := activation_coupling_match P.B P.m P.v 0 P.epsilon
  initial_tilt := activation_tilt_match P.B P.m P.v 0 P.epsilon G.a_pos.ne'
    (Real.sqrt_pos.mp G.sigma_pos).le
  initial_shear := (activation_shear_match P.c P.m P.v 0 P.a G.a_pos G.shear_pos).2
  initial_ray_error := by
    intro x
    rw [G.scaled_ray_initial]
    change |(0 : ℝ)|+|0|+|(1 : ℝ)-1| ≤ _
    norm_num only [abs_zero, sub_self, add_zero]
    exact G.error_nonneg.trans G.error_le_scaled_error
  initial_velocity_error := by
    intro x
    rw [(G.scaled_velocity_initial x).1, (G.scaled_velocity_initial x).2]
    norm_num only [sub_self, zero_add, abs_zero, add_zero]
    exact G.error_nonneg.trans G.error_le_scaled_error

/-- The source interval is `[t₀, t₀ + T]`. -/
private theorem source_interval (Ω : Set ℝ^3) (h0 : 0 ∈ Ω) (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ G.radius) :
    (G.geometryData Ω h0 hΩ).S=Icc (G.geometryData Ω h0 hΩ).t₀
      ((G.geometryData Ω h0 hΩ).t₀+D.T) := by cas

/-- The time at the horizon is `t₀ + T`. -/
theorem source_horizon (Ω : Set ℝ^3) (h0 : 0 ∈ Ω) (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ G.radius) :
    (G.geometryData Ω h0 hΩ).time (G.geometryData Ω h0 hΩ).H =
      (G.geometryData Ω h0 hΩ).t₀+D.T := by
  change physicalTime 0 P.a P.epsilon (P.a*(D.T-0)/P.epsilon)=0+D.T
  rw [activation_horizon_exact 0 D.T P.a P.epsilon G.a_pos.ne' G.epsilon_pos.ne', zero_add]

/-- The geometry data have a geometry conclusion and growth functions. -/
theorem exists_geometry_and_growth (Ω : Set ℝ^3) (h0 : 0 ∈ Ω)
    (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ G.radius) :
    ∃ F F₁ Z Z₁ : ℝ → ℝ,
      ∃ J : PhysicalGeometryConclusion (G.geometryData Ω h0 hΩ) F F₁ Z Z₁,
        (∀ t, 0 < growthProfile D (G.geometryData Ω h0 hΩ) J t) ∧
        growthProfile D (G.geometryData Ω h0 hΩ) J ⟨0, le_rfl, D.T_pos.le⟩=1 ∧
        PhysicalGrowth D Ω (growthProfile D (G.geometryData Ω h0 hΩ) J)
          P.growthCost := by
  obtain ⟨F, F₁, Z, Z₁, J⟩ := (G.geometryData Ω h0 hΩ).exists_geometry
  refine ⟨F, F₁, Z, Z₁, J,
    growthProfile_pos D _ J (G.source_horizon Ω h0 hΩ), growthProfile_initial D _ J, ?_⟩
  apply physicalGrowth_of_geometry D _ J (G.source_interval Ω h0 hΩ) (G.source_horizon Ω h0 hΩ)
  · intro x t
    change D.M.field (D.clamp (0+t)) x=D.M.field t x
    rw [zero_add, Data.clamp_coe]
  · intro x t
    change D.normal.field (D.clamp (0+t)) x=D.normal.field t x
    rw [zero_add, Data.clamp_coe]

end Euler.PacketSourceGeometry.ForwardGuards
