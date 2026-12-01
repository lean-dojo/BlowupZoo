/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Stage.Neighbor.Initial

public import Euler.Construction.Stage.Geometry.Source.Data

/-!
# Physical geometry data of the source packet

Proposition 4.1 is proved for a family of labels near the center, and §4.2 requires the initial ray
and velocity at each label to be close to the activation data (4.8). Those initial errors are
bounded by the label distance, using the Lipschitz bounds of the history velocity and the source
normal. The constants involve only coefficient norms, the terminal coordinate size and the scaling
`ε`. `PhysicalGeometryData` is assembled from the parent frame, the source strain, the source normal
and the velocity started at the selected terminal coordinate. The guards of `Guards` supply every
numerical field.

## Main definitions

* `Euler.PacketSourceGeometry.ParentFrame.sourceError`: the remainder of the source strain after
  the older gradient and the rank-one shear.
* `Euler.PacketSourceGeometry.Guards.sourceVelocity`: the history velocity started from the
  selected terminal coordinate.
* `Euler.PacketSourceGeometry.Guards.geometryData`: the physical geometry data on a label set in
  the guard ball.

## Main results

* `Euler.PacketActivationHistory.history_scaled_velocity_initial_error`,
  `Euler.PacketActivationHistory.normal_scaled_ray_initial_error`: the initial errors at a label
  in terms of the label distance.
* `Euler.PacketSourceGeometry.Guards.sourceError_bound`,
  `Euler.PacketSourceGeometry.Guards.source_velocity_initial_error`,
  `Euler.PacketSourceGeometry.Guards.source_ray_initial_error`: the strain remainder and the
  initial errors on the guard ball are at most the total error.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.2 and Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

section

/-! ## Initial errors at neighbouring labels -/

noncomputable section

namespace Euler.PacketActivationHistory

open Set InnerProductSpace ContinuousLinearMap Euler.TransversePacketProvider
  Euler.PacketMovingFrame Euler.PacketNormalizedPrimary Euler.PacketCrossProduct
  Euler.PacketPrimaryFactorization Euler.PacketRay

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))

/-- At the activation time, the history velocity at two labels differs by at most the history label
difference cost times `‖x - y‖ ‖ξ‖`. -/
private theorem uncutVelocity_activation_difference (ξ : U) (x y : ℝ^3) :
    ‖uncutVelocity τ hτ hτT B ξ τ x-uncutVelocity τ hτ hτT B ξ τ y‖ ≤
      historyLabelDifferenceCost B*‖x-y‖*‖ξ‖ := by
  have hx := uncutVelocity_history τ hτ hτT B ξ ⟨τ, hτ.le, le_rfl⟩ x
  have hy := uncutVelocity_history τ hτ hτT B ξ ⟨τ, hτ.le, le_rfl⟩ y
  change uncutVelocity τ hτ hτT B ξ τ x = _ at hx
  change uncutVelocity τ hτ hτT B ξ τ y = _ at hy
  rw [hx, hy]
  exact labelVelocity_point_difference B x y ξ ⟨τ, hτ.le, le_rfl⟩

/-- If the scaled history velocity at the center is `(-λ, 1, ·)`, then at label `x` its first two
components are within `2 C_hist ‖x‖ ‖ξ‖ / ε` of these values. -/
private theorem history_scaled_velocity_initial_error
    (m v : ℝ → ℝ^3) (hm : m τ ≠ 0) (hv : v τ ≠ 0)
    (ξ : U) (a ε lam : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hu : scaledVelocity m v (fun s ↦ uncutVelocity τ hτ hτT B ξ s 0) τ a ε 0 0 = -lam)
    (hw : scaledVelocity m v (fun s ↦ uncutVelocity τ hτ hτT B ξ s 0) τ a ε 0 1 = 1)
    (x : ℝ^3) :
    |scaledVelocity m v (fun s ↦ uncutVelocity τ hτ hτT B ξ s x) τ a ε 0 1-1|+
      |scaledVelocity m v (fun s ↦ uncutVelocity τ hτ hτT B ξ s x) τ a ε 0 0+lam| ≤
      2*historyLabelDifferenceCost B*‖x‖*‖ξ‖/ε := by
  have hd := uncutVelocity_activation_difference τ hτ hτT B ξ x 0
  rw [sub_zero] at hd
  have he := scaledVelocity_initial_difference_le (m := m) (v := v)
    (x := fun s ↦ uncutVelocity τ hτ hτT B ξ s x)
    (y := fun s ↦ uncutVelocity τ hτ hτT B ξ s 0) (t₀ := τ) (a := a) (ε := ε)
    hm hv hε hε1 hd
  rw [hu, hw, sub_neg_eq_add] at he
  convert! he using 1 <;> ring

omit [CompleteSpace U] in
/-- With the activation normal choice, the scaled source normal at label `x` is within
`3 ‖∇normal‖ ‖x‖ / (s₀ ε)` of `e₃`. -/
private theorem normal_scaled_ray_initial_error
    (m v : ℝ → ℝ^3) (hm : m τ ≠ 0) (hv : v τ ≠ 0) (hmv : ⟪m τ, v τ⟫_ℝ = 0)
    (hchoice : D.m₀ = activationDirection (D.deformationEquiv ⟨τ, hτ.le, hτT.le⟩ 0)
      (cross (unit (m τ)) (unit (v τ))))
    (a ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : ℝ^3) :
    let s₀ := activationRayScale (D.deformationEquiv ⟨τ, hτ.le, hτT.le⟩ 0)
      (cross (unit (m τ)) (unit (v τ)))
    norm3 (scaledRay m v (fun s ↦ D.normal.field (D.clamp s) x) s₀ τ a ε 0 0)
      (scaledRay m v (fun s ↦ D.normal.field (D.clamp s) x) s₀ τ a ε 0 1)
      (scaledRay m v (fun s ↦ D.normal.field (D.clamp s) x) s₀ τ a ε 0 2-1) ≤
      3*‖D.normal.derivative.field‖*‖x‖/(s₀*ε) := by
  dsimp only
  have hs := activation_scaled_ray D m v ⟨τ, hτ.le, hτT.le⟩ a ε hm hv hmv hchoice
  have hn := normal_of_activation_choice D ⟨τ, hτ.le, hτT.le⟩ 0 _ hchoice
  have hd := coefficient_difference D.normal ⟨τ, hτ.le, hτT.le⟩ x 0
  rw [sub_zero, hn] at hd
  have hclamp : D.clamp τ = ⟨τ, hτ.le, hτT.le⟩ := Data.clamp_coe D ⟨τ, hτ.le, hτT.le⟩
  have hd' : ‖D.normal.field (D.clamp τ) x-
      activationRayScale (D.deformationEquiv ⟨τ, hτ.le, hτT.le⟩ 0)
        (cross (unit (m τ)) (unit (v τ))) • cross (unit (m τ)) (unit (v τ))‖ ≤
      ‖D.normal.derivative.field‖*‖x‖ := by rw [hclamp]; exact hd
  convert! scaledRay_initial_error (m := m) (v := v)
    (r := fun s ↦ D.normal.field (D.clamp s) x) (t₀ := τ) (a := a) (ε := ε)
    hs.1 hm hv hmv hε hε1 hd' using 1
  ring

end Euler.PacketActivationHistory

end

end

section

/-! ## Assembling the geometry data -/

noncomputable section

namespace Euler.PacketSourceGeometry

open Set InnerProductSpace ContinuousLinearMap Euler.TransversePacketProvider
  Euler.PacketMovingFrame Euler.PacketNormalizedPrimary Euler.PacketCrossProduct
  Euler.PacketActivationHistory Euler.PacketPrimaryFactorization Euler.PacketRay
  Euler.VolterraConvolution Euler.TransverseSourceCoefficientPath

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The source strain `M` at label `x`, extended to all times by clamping. -/
@[expose] def sourceMatrix (D : Data U) (x : ℝ^3) (t : ℝ) : ℝ^3 →L[ℝ] ℝ^3 := D.M.field (D.clamp t) x
/-- The source normal at label `x`, extended to all times by clamping. -/
@[expose] def sourceRay (D : Data U) (x : ℝ^3) (t : ℝ) : ℝ^3 := D.normal.field (D.clamp t) x

/-- The source strain at a fixed label is continuous in time. -/
theorem sourceMatrix_continuous (D : Data U) (x : ℝ^3) : Continuous (sourceMatrix D x) :=
  extendPath_continuous D.T D.T_pos.le (pathEvaluation x D.M.field)

variable [CompleteSpace U] {D : Data U} {τ : ℝ}
  {hτ : 0 < τ} {hτT : τ < D.T} {P : ParentFrame D τ}
  {H : HistoryData (D.initial τ hτ hτT.le)}

/-- The remainder `E = M - B - h q ⊗ p` of the source strain at label `x` after the older gradient
and the rank-one shear, as in (4.3). -/
@[expose] def ParentFrame.sourceError (x : ℝ^3) (t : ℝ) : ℝ^3 →L[ℝ] ℝ^3 :=
  sourceMatrix D x t-P.B t-primaryShear P.c P.m P.v t • rankOne ℝ (unit (P.v t)) (unit (P.m t))

namespace Guards

variable (A : Guards hτ hτT P H)

/-- The history velocity at label `x` started from the selected terminal coordinate. -/
@[expose] def sourceVelocity (x : ℝ^3) (t : ℝ) : ℝ^3 := uncutVelocity τ hτ hτT H A.terminal t x

omit [CompleteSpace U] in
include hτ in
/-- The source normal solves `ṁ = -Mᵀm` on `[τ, T]`. -/
theorem sourceRay_equation (x : ℝ^3) (t : ℝ) (ht : t ∈ Icc τ D.T) :
    HasDerivWithinAt (sourceRay D x) (-(sourceMatrix D x t).adjoint (sourceRay D x t))
      (Icc τ D.T) t := by
  have hsub : Icc τ D.T ⊆ Icc (0 : ℝ) D.T := fun _ hs ↦ ⟨hτ.le.trans hs.1, hs.2⟩
  have hclamp : D.clamp t=⟨t, hsub ht⟩ := Data.clamp_coe D ⟨t, hsub ht⟩
  change HasDerivWithinAt (fun s ↦ D.normal.field (D.clamp s) x)
    (-(D.M.field (D.clamp t) x).adjoint (D.normal.field (D.clamp t) x)) (Icc τ D.T) t
  rw [hclamp]
  exact (canonicalNormal_equation (D := D) ⟨t, hsub ht⟩ x).mono hsub

/-- The source velocity solves (4.1) with the source strain and normal on `[τ, T]`. -/
theorem sourceVelocity_equation (x : ℝ^3) (t : ℝ) (ht : t ∈ Icc τ D.T) :
    HasDerivWithinAt (A.sourceVelocity x)
      (-(sourceMatrix D x t) (A.sourceVelocity x t)+
        (2*⟪sourceRay D x t, (sourceMatrix D x t) (A.sourceVelocity x t)⟫_ℝ/
          ‖sourceRay D x t‖^2) • sourceRay D x t) (Icc τ D.T) t := by
  have hsub : Icc τ D.T ⊆ Icc (0 : ℝ) D.T := fun _ hs ↦ ⟨hτ.le.trans hs.1, hs.2⟩
  have hclamp : D.clamp t=⟨t, hsub ht⟩ := Data.clamp_coe D ⟨t, hsub ht⟩
  unfold sourceVelocity sourceRay sourceMatrix
  rw [hclamp]
  have he := (uncutVelocity_equation τ hτ hτT H A.terminal ⟨t, hsub ht⟩ x).mono hsub
  rw [Euler.PacketPrimaryFactorization.physicalGenerator_apply] at he
  exact he

/-- The source normal and velocity are orthogonal at the activation time. -/
private theorem source_initial_tangent (x : ℝ^3) : ⟪sourceRay D x τ, A.sourceVelocity x τ⟫_ℝ=0 := by
  have hclamp : D.clamp τ=⟨τ, hτ.le, hτT.le⟩ := Data.clamp_coe D ⟨τ, hτ.le, hτT.le⟩
  simpa only [sourceRay, sourceVelocity, hclamp] using
    uncutVelocity_tangent τ hτ hτT H A.terminal ⟨τ, hτ.le, hτT.le⟩ x

omit [CompleteSpace U] in
/-- Each of the three summands of the neighbor cost is at most the neighbor cost. -/
private theorem neighbor_components :
    ‖D.M.derivative.field‖ ≤ P.neighborCost hτ hτT H A.CM A.CH ∧
      3*‖D.normal.derivative.field‖/(P.rayScale hτ hτT*P.epsilon) ≤
        P.neighborCost hτ hτT H A.CM A.CH ∧
      2*historyLabelDifferenceCost H*P.terminalBound A.CM A.CH/P.epsilon ≤
        P.neighborCost hτ hτT H A.CM A.CH := by
  have hs := rayScale_pos hτ hτT P
  have he := A.epsilon_pos
  have ht := A.terminalBound_nonneg
  have hc := historyLabelDifferenceCost_nonneg H
  have hn := norm_nonneg (D.M.derivative.field)
  have hr : 0 ≤ 3*‖D.normal.derivative.field‖/(P.rayScale hτ hτT*P.epsilon) := by positivity
  have hv : 0 ≤ 2*historyLabelDifferenceCost H*P.terminalBound A.CM A.CH/P.epsilon := by positivity
  unfold ParentFrame.neighborCost
  constructor
  · linarith only [hr, hv]
  constructor <;> linarith only [hn, hr, hv]

omit [CompleteSpace U] in
/-- The neighbor cost times the radius is at most the total error. -/
private theorem radius_cost_le_error : P.neighborCost hτ hτT H A.CM A.CH*A.radius ≤
    P.totalError hτ hτT H A.CM A.CH A.radius := by
  change _ ≤ P.error+_
  linarith only [P.error_nonneg]

omit [CompleteSpace U] in
/-- On the guard ball, the source strain remainder is at most the total error on `[τ, T]`. -/
theorem sourceError_bound (x : ℝ^3) (hx : ‖x‖ ≤ A.radius) (t : ℝ) (ht : t ∈ Icc τ D.T) :
    ‖P.sourceError x t‖ ≤ P.totalError hτ hτT H A.CM A.CH A.radius := by
  have hd := coefficient_difference D.M (D.clamp t) x 0
  rw [sub_zero] at hd
  have hr := P.remainder_bound t ht
  have hm := mul_le_mul A.neighbor_components.1 hx (norm_nonneg x) A.neighborCost_nonneg
  calc
    ‖P.sourceError x t‖ = ‖(sourceMatrix D x t-sourceMatrix D 0 t)+P.sourceError 0 t‖ := by
      congr 1
      unfold ParentFrame.sourceError
      module
    _ ≤ ‖sourceMatrix D x t-sourceMatrix D 0 t‖+‖P.sourceError 0 t‖ := norm_add_le _ _
    _ ≤ ‖D.M.derivative.field‖*‖x‖+P.error := add_le_add hd hr
    _ ≤ P.neighborCost hτ hτT H A.CM A.CH*A.radius+P.error := add_le_add hm le_rfl
    _ = P.totalError hτ hτT H A.CM A.CH A.radius := by unfold ParentFrame.totalError; ring

/-- On the guard ball, the scaled source velocity at time zero is within the total error of
`(-slope, 1, ·)`. -/
private theorem source_velocity_initial_error (x : ℝ^3) (hx : ‖x‖ ≤ A.radius) :
    |scaledVelocity P.m P.v (A.sourceVelocity x) τ P.a P.epsilon 0 1-1|+
      |scaledVelocity P.m P.v (A.sourceVelocity x) τ P.a P.epsilon 0 0+A.slope| ≤
      P.totalError hτ hτT H A.CM A.CH A.radius := by
  have hp := A.terminal_properties
  have he := history_scaled_velocity_initial_error τ hτ hτT H P.m P.v
    (P.ray_nonzero τ ⟨le_rfl, hτT.le⟩) (P.velocity_nonzero τ ⟨le_rfl, hτT.le⟩)
    A.terminal P.a P.epsilon A.slope A.epsilon_pos A.epsilon_small hp.2.2.2.2.1 hp.2.2.2.2.2 x
  apply he.trans
  have hc := historyLabelDifferenceCost_nonneg H
  calc
    2*historyLabelDifferenceCost H*‖x‖*‖A.terminal‖/P.epsilon ≤
        2*historyLabelDifferenceCost H*‖x‖*P.terminalBound A.CM A.CH/P.epsilon := by
      apply div_le_div_of_nonneg_right _ A.epsilon_pos.le
      exact mul_le_mul_of_nonneg_left hp.2.2.2.1 (by positivity)
    _ = (2*historyLabelDifferenceCost H*P.terminalBound A.CM A.CH/P.epsilon)*‖x‖ := by ring
    _ ≤ P.neighborCost hτ hτT H A.CM A.CH*A.radius :=
      mul_le_mul A.neighbor_components.2.2 hx (norm_nonneg x) A.neighborCost_nonneg
    _ ≤ P.totalError hτ hτT H A.CM A.CH A.radius := A.radius_cost_le_error

omit [CompleteSpace U] in
/-- On the guard ball, the scaled source ray at time zero is within the total error of `e₃`. -/
private theorem source_ray_initial_error (x : ℝ^3) (hx : ‖x‖ ≤ A.radius) :
    norm3 (scaledRay P.m P.v (sourceRay D x) (P.rayScale hτ hτT) τ P.a P.epsilon 0 0)
      (scaledRay P.m P.v (sourceRay D x) (P.rayScale hτ hτT) τ P.a P.epsilon 0 1)
      (scaledRay P.m P.v (sourceRay D x) (P.rayScale hτ hτT) τ P.a P.epsilon 0 2-1) ≤
      P.totalError hτ hτT H A.CM A.CH A.radius := by
  have he := normal_scaled_ray_initial_error (D := D) τ hτ hτT P.m P.v
    (P.ray_nonzero τ ⟨le_rfl, hτT.le⟩) (P.velocity_nonzero τ ⟨le_rfl, hτT.le⟩)
    (P.tangent τ ⟨le_rfl, hτT.le⟩) A.normal_choice P.a P.epsilon A.epsilon_pos A.epsilon_small x
  apply he.trans
  calc
    3*‖D.normal.derivative.field‖*‖x‖/(P.rayScale hτ hτT*P.epsilon) =
      (3*‖D.normal.derivative.field‖/(P.rayScale hτ hτT*P.epsilon))*‖x‖ := by ring
    _ ≤ P.neighborCost hτ hτT H A.CM A.CH*A.radius :=
      mul_le_mul A.neighbor_components.2.1 hx (norm_nonneg x) A.neighborCost_nonneg
    _ ≤ P.totalError hτ hτT H A.CM A.CH A.radius := A.radius_cost_le_error

omit [CompleteSpace U] in
/-- The total error is at most `16(εΘ(4G)² + e)`, the error scale used by `PhysicalGeometryData`. -/
theorem error_le_scaled_error : P.totalError hτ hτT H A.CM A.CH A.radius ≤
    16*(P.epsilon*P.horizon*(4*P.G)^2+P.totalError hτ hτT H A.CM A.CH A.radius) := by
  have he := A.totalError_nonneg
  have hbase : 0 ≤ P.epsilon*P.horizon*(4*P.G)^2 :=
    mul_nonneg (mul_nonneg A.epsilon_pos.le (zero_le_one.trans A.horizon_lower)) (sq_nonneg _)
  linarith only [he, hbase]

/-- The physical geometry data on a label set `Ω` in the guard ball. The new fields are the source
strain, normal and velocity; the older frame and all numerical conditions come from the parent
frame and the guards. -/
@[expose] def geometryData (Ω : Set ℝ^3) (h0 : 0 ∈ Ω) (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ A.radius) :
    PhysicalGeometryData {x : ℝ^3 // x ∈ Ω} where
  center := ⟨0, h0⟩
  B := P.B
  B₁ := P.B₁
  M := fun x ↦ sourceMatrix D x
  E := fun x ↦ P.sourceError x
  m := P.m
  v := P.v
  r := fun x ↦ sourceRay D x
  w := fun x ↦ A.sourceVelocity x
  c := P.c
  s₀ := P.rayScale hτ hτT
  t₀ := τ
  a := P.a
  ε := P.epsilon
  σ := P.sigma
  y := A.y
  Θ := P.horizon
  H := P.horizon
  G := P.G
  d := P.totalError hτ hτT H A.CM A.CH A.radius
  lam := A.slope
  δ := A.δ
  hchild := A.hchild
  S := Icc τ D.T
  sigma_pos := A.sigma_pos
  sigma_small := A.sigma_small
  y_pos := A.y_pos
  y_small := A.y_small
  target_le_horizon := A.target_le_horizon
  horizon_le_Theta := le_rfl
  short_extension := A.short_extension
  a_lower := A.coupling_lower
  epsilon_pos := A.epsilon_pos
  one_le_Theta := A.horizon_lower
  G_lower := P.G_lower
  d_nonneg := A.totalError_nonneg
  ray_scale_pos := rayScale_pos hτ hτT P
  slope_nonneg := A.terminal_properties.2.1
  delta_nonneg := A.delta_nonneg
  child_nonneg := A.child_nonneg
  small := A.small
  time_maps := activation_horizon_maps τ D.T P.a P.epsilon A.a_pos A.epsilon_pos
  M_continuous := fun x ↦ (sourceMatrix_continuous D x).continuousOn
  B_derivative := P.B_derivative
  old_ray_equation := P.ray_equation
  old_velocity_equation := P.velocity_equation
  ray_equation := fun x t ht ↦ sourceRay_equation (hτ := hτ) x t ht
  velocity_equation := fun x t ht ↦ A.sourceVelocity_equation x t ht
  old_ray_nonzero := P.ray_nonzero
  old_velocity_nonzero := P.velocity_nonzero
  old_tangent := P.tangent
  initial_tangent := by
    intro x
    exact A.source_initial_tangent x
  B_bound := P.B_bound
  B_derivative_bound := P.B₁_bound
  E_bound := fun x t ht ↦ A.sourceError_bound x (hΩ x x.property) t ht
  parent_decomposition := by
    intro x t _
    unfold ParentFrame.sourceError
    module
  initial_coupling := activation_coupling_match P.B P.m P.v τ P.epsilon
  initial_tilt := activation_tilt_match P.B P.m P.v τ P.epsilon A.a_pos.ne'
    (Real.sqrt_pos.mp A.sigma_pos).le
  initial_shear := (activation_shear_match P.c P.m P.v τ P.a A.a_pos A.shear_pos).2
  initial_ray_error := by
    intro x
    exact (A.source_ray_initial_error x (hΩ x x.property)).trans A.error_le_scaled_error
  initial_velocity_error := by
    intro x
    exact (A.source_velocity_initial_error x (hΩ x x.property)).trans A.error_le_scaled_error

end Guards
end Euler.PacketSourceGeometry

end

end
