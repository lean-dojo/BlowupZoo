/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Amplification.Statement
public import Euler.Amplification.Activation
public import Euler.Construction.Stage.Activation.Lipschitz

/-!
# Geometric data of the source packet

Proposition 4.1 starts from the frozen coefficients `a = B_pq(t₀)` and `β = B_nq(t₀)/a` of (4.4),
the rescaled time `τ = a(t - t₀)/ε` and the activation data (4.8). That data comes from a parent
frame on `[τ, T]`: the older gradient `B`, the ray `m`, the velocity `v` solving (4.1) and the
remainder of the parent strain about the rank-one shear. The rescaled frame matches `a`, `aσ²` and
`a/ε²` at activation, and the scaled horizon ends at `T`. `Guards` collects the numerical guards of
§4.1, and the terminal coordinate and slope of the new primary are selected from them. SymLean's
`cas` checks the horizon identity.

## Main definitions

* `Euler.PacketSourceGeometry.ParentFrame`: the older gradient, ray and velocity on `[τ, T]`.
* `Euler.PacketSourceGeometry.ParentFrame.growthCost`,
  `Euler.PacketSourceGeometry.ParentFrame.totalError`: the growth cost and total error budget of
  the parent frame.
* `Euler.PacketSourceGeometry.Guards`: the numerical guards of §4.1.
* `Euler.PacketSourceGeometry.Guards.terminal`, `Euler.PacketSourceGeometry.Guards.slope`: the
  selected terminal coordinate and slope.

## Main results

* `Euler.PacketMovingFrame.activation_coupling_match`,
  `Euler.PacketMovingFrame.activation_tilt_match`,
  `Euler.PacketMovingFrame.activation_shear_match`: the rescaled frame at activation.
* `Euler.PacketMovingFrame.activation_horizon_exact`: the scaled horizon ends at `T`.
* `Euler.PacketActivationHistory.activation_cross_ne_zero`: the activation cross product is
  nonzero.
* `Euler.PacketSourceGeometry.Guards.activation_perturbation`: the parent strain is close to the
  rank-one shear at activation.
* `Euler.PacketSourceGeometry.Guards.terminal_properties`: the terminal coordinate and slope satisfy
  the activation data (4.8).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.1: Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

section

/-! ## Scale normalization at activation -/

noncomputable section

namespace Euler.PacketMovingFrame

open Set InnerProductSpace ContinuousLinearMap Euler.PacketNormalizedPrimary
  Euler.PacketCrossProduct

/-- At rescaled time zero, the `pq` entry of the rescaled frame is the coupling `a = B_pq(t₀)` of
(4.4). -/
theorem activation_coupling_match (B : ℝ → ℝ^3 →L[ℝ] ℝ^3)
    (m v : ℝ → ℝ^3) (t₀ ε : ℝ) :
    let a := normalizedCoupling (B t₀) (m t₀) (v t₀)
    rescaledFrame B m v t₀ a ε 0 0 1 = a := by
  simp [rescaledFrame, physicalTime, frameMatrix, frame, normalizedCoupling]

/-- At rescaled time zero, the `nq` entry of the rescaled frame is `aσ²`, where `σ² = β` is the tilt
of (4.4). -/
theorem activation_tilt_match (B : ℝ → ℝ^3 →L[ℝ] ℝ^3)
    (m v : ℝ → ℝ^3) (t₀ ε : ℝ)
    (ha : normalizedCoupling (B t₀) (m t₀) (v t₀) ≠ 0)
    (hβ : 0 ≤ normalizedTilt (B t₀) (m t₀) (v t₀)) :
    let a := normalizedCoupling (B t₀) (m t₀) (v t₀)
    let σ := Real.sqrt (normalizedTilt (B t₀) (m t₀) (v t₀))
    rescaledFrame B m v t₀ a ε 0 2 1 = a*σ^2 := by
  dsimp only
  rw [Real.sq_sqrt hβ]
  simp only [rescaledFrame, physicalTime, mul_zero, add_zero, frameMatrix, frame,
    Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, normalizedTilt]
  exact (mul_div_cancel₀ _ ha).symm

/-- With `ε = √(a/h(t₀))`, the rescaled shear at time zero is `a/ε²`. -/
theorem activation_shear_match (c : ℝ) (m v : ℝ → ℝ^3) (t₀ a : ℝ)
    (ha : 0 < a) (hh : 0 < primaryShear c m v t₀) :
    let ε := Real.sqrt (a/primaryShear c m v t₀)
    0 < ε ∧ rescaledShear c m v t₀ a ε 0 = a/ε^2 := by
  dsimp only
  have hratio := div_pos ha hh
  refine ⟨Real.sqrt_pos.mpr hratio, ?_⟩
  rw [Real.sq_sqrt hratio.le]
  simp only [rescaledShear, physicalTime, mul_zero, add_zero]
  field_simp

/-- The scaled horizon `a(T - t₀)/ε` is mapped to the physical time `T`. -/
theorem activation_horizon_exact (t₀ T a ε : ℝ) (ha : a ≠ 0) (hε : ε ≠ 0) :
    physicalTime t₀ a ε (a*(T-t₀)/ε) = T := by
  cas [physicalTime]

/-- The rescaled interval `[0, a(T - t₀)/ε]` is mapped into the physical interval `[t₀, T]`. -/
theorem activation_horizon_maps (t₀ T a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    MapsTo (physicalTime t₀ a ε) (Icc 0 (a*(T-t₀)/ε)) (Icc t₀ T) := by
  intro s hs
  constructor
  · change t₀ ≤ t₀+(ε/a)*s
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hε.le ha.le) hs.1)
  · calc
      physicalTime t₀ a ε s ≤ physicalTime t₀ a ε (a*(T-t₀)/ε) := by
        unfold physicalTime
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 (div_nonneg hε.le ha.le))
      _ = T := activation_horizon_exact t₀ T a ε ha.ne' hε.ne'

end Euler.PacketMovingFrame

end

end

section

/-! ## The activation cross product -/

noncomputable section

namespace Euler.PacketActivationHistory

open Set InnerProductSpace ContinuousLinearMap Euler.TransversePacketProvider
  Euler.TransverseActivationSelection Euler.PacketMovingFrame Euler.PacketNormalizedPrimary
  Euler.PacketCrossProduct Euler.PacketPrimaryFactorization

/-- For nonzero orthogonal `m` and `v`, the cross product of their unit vectors is nonzero. -/
private theorem activation_cross_ne_zero (m v : ℝ^3) (hm : m ≠ 0) (hv : v ≠ 0)
    (hmv : ⟪m, v⟫_ℝ = 0) : cross (unit m) (unit v) ≠ 0 := by
  have h := (frame_orthonormal (unit m) (unit v)
    (unit_inner_self hm) (unit_inner_self hv) (unit_inner_zero hmv)).norm_eq_one 2
  change ‖cross (unit m) (unit v)‖=1 at h
  intro hz
  rw [hz, norm_zero] at h
  norm_num at h

end Euler.PacketActivationHistory

end

end

section

/-! ## Parent frame, guards and the terminal selection -/

noncomputable section

namespace Euler.PacketSourceGeometry

open Set InnerProductSpace ContinuousLinearMap Euler.TransversePacketProvider
  Euler.PacketMovingFrame Euler.PacketNormalizedPrimary Euler.PacketCrossProduct
  Euler.PacketActivationHistory Euler.TransverseActivationSelection Euler.PacketPrimaryFactorization

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U} {τ : ℝ}

/-- The parent frame at the center on `[τ, T]` in the sense of §4.1. It holds the older gradient `B`
of (4.3) with its time derivative, the ray `m` and velocity `v` solving (4.1) and (4.2), and a
bound on the remainder of the parent strain after the rank-one shear. It contains no new ray,
velocity or amplification statement. -/
structure ParentFrame (D : Data U) (τ : ℝ) where
  /-- The older central gradient `B(t)` of (4.3). -/
  B : ℝ → ℝ^3 →L[ℝ] ℝ^3
  /-- The time derivative of `B`. -/
  B₁ : ℝ → ℝ^3 →L[ℝ] ℝ^3
  /-- The ray `m`. -/
  m : ℝ → ℝ^3
  /-- The velocity `v`. -/
  v : ℝ → ℝ^3
  /-- The coefficient of the primary shear `h = c‖m‖‖v‖`. -/
  c : ℝ
  /-- A bound on `‖B‖`, with `‖B₁‖ ≤ G²`. -/
  G : ℝ
  /-- A bound on the center remainder of the parent strain. -/
  error : ℝ
  /-- The bound `G` is at least one. -/
  G_lower : 1 ≤ G
  /-- The remainder bound is nonnegative. -/
  error_nonneg : 0 ≤ error
  /-- `B₁` is the derivative of `B` on `[τ, T]`. -/
  B_derivative : ∀ t ∈ Icc τ D.T, HasDerivWithinAt B (B₁ t) (Icc τ D.T) t
  /-- The ray solves `ṁ = -Bᵀm` on `[τ, T]`. -/
  ray_equation : ∀ t ∈ Icc τ D.T,
    HasDerivWithinAt m (-(B t).adjoint (m t)) (Icc τ D.T) t
  /-- The velocity solves (4.1), `v̇ = -Bv + 2(m·Bv/|m|²) m`, on `[τ, T]`. -/
  velocity_equation : ∀ t ∈ Icc τ D.T, HasDerivWithinAt v
    (-(B t) (v t)+(2*⟪m t, (B t) (v t)⟫_ℝ/‖m t‖^2) • m t) (Icc τ D.T) t
  /-- The ray never vanishes. -/
  ray_nonzero : ∀ t ∈ Icc τ D.T, m t ≠ 0
  /-- The velocity never vanishes. -/
  velocity_nonzero : ∀ t ∈ Icc τ D.T, v t ≠ 0
  /-- The ray and velocity are orthogonal. -/
  tangent : ∀ t ∈ Icc τ D.T, ⟪m t, v t⟫_ℝ=0
  /-- `‖B‖ ≤ G` on `[τ, T]`. -/
  B_bound : ∀ t ∈ Icc τ D.T, ‖B t‖ ≤ G
  /-- `‖B₁‖ ≤ G²` on `[τ, T]`. -/
  B₁_bound : ∀ t ∈ Icc τ D.T, ‖B₁ t‖ ≤ G^2
  /-- The parent strain at the center differs from `B` plus the rank-one shear by at most
    `error`. -/
  remainder_bound : ∀ t ∈ Icc τ D.T,
    ‖D.M.field (D.clamp t) 0-B t-
      primaryShear c m v t • rankOne ℝ (unit (v t)) (unit (m t))‖ ≤ error

namespace ParentFrame

variable (P : ParentFrame D τ)

/-- The coupling `a = B_pq(t₀)` of (4.4) at the activation time. -/
@[expose] def a : ℝ := normalizedCoupling (P.B τ) (P.m τ) (P.v τ)
/-- The square root `σ = √β` of the tilt `β = B_nq(t₀)/a` of (4.4). -/
@[expose] def sigma : ℝ := Real.sqrt (normalizedTilt (P.B τ) (P.m τ) (P.v τ))
/-- The primary shear amplitude `h(t₀)` at the activation time. -/
@[expose] def shear : ℝ := primaryShear P.c P.m P.v τ
/-- The time scale `ε = √(a/h(t₀))` of (4.4). -/
@[expose] def epsilon : ℝ := Real.sqrt (P.a/P.shear)
/-- The scaled horizon `a(T - τ)/ε`, the rescaled length of the source interval. -/
@[expose] def horizon : ℝ := P.a*(D.T-τ)/P.epsilon
/-- The propagator constant `560 Θ¹⁰/ε` of Claim 4 of Proposition 4.1 at the horizon `Θ` and the
small parameter `ε` of the frame. -/
@[expose] def growthCost : ℝ := 560*P.horizon^10/P.epsilon
/-- The scale that maps the initial ray direction to the activation normal under the deformation at
time `τ`. -/
@[expose] def rayScale (hτ : 0 < τ) (hτT : τ < D.T) : ℝ :=
  activationRayScale (D.deformationEquiv ⟨τ, hτ.le, hτT.le⟩ 0)
    (cross (unit (P.m τ)) (unit (P.v τ)))
/-- The bound `8(C_act + 1)‖F⁻¹‖/h(t₀)` on the terminal coordinate selected at activation. -/
@[expose] def terminalBound (CM CH : ℝ) : ℝ :=
  8*(activationConstant CM CH+1)*D.inverseBound/P.shear

variable [CompleteSpace U] (hτ : 0 < τ) (hτT : τ < D.T)
  (H : HistoryData (D.initial τ hτ hτT.le))

/-- The Lipschitz cost of the scaled ray and velocity in the label, from the strain and normal
derivatives and the history label difference. -/
@[expose] def neighborCost (CM CH : ℝ) : ℝ :=
  ‖D.M.derivative.field‖+
    3*‖D.normal.derivative.field‖/(P.rayScale hτ hτT*P.epsilon)+
    2*historyLabelDifferenceCost H*P.terminalBound CM CH/P.epsilon

/-- The center remainder plus the neighbor cost times the radius `ρ`: the total error `e∗` budget of
(4.5) on the ball. -/
@[expose] def totalError (CM CH ρ : ℝ) : ℝ :=
  P.error+P.neighborCost hτ hτT H CM CH*ρ

end ParentFrame

variable [CompleteSpace U] (hτ : 0 < τ) (hτT : τ < D.T)
  (P : ParentFrame D τ) (H : HistoryData (D.initial τ hτ hτT.le))

/-- The numerical guards of §4.1 for the parent frame, all stated before the new primary is built.
They fix the constants of (4.6) and (4.7), the target parameter `y`, the radius, the smallness
conditions on `σ`, `ε` and the total error, and the activation conditions of (4.8). -/
structure Guards where
  /-- The history strain constant `C_M` of (4.6). -/
  CM : ℝ
  /-- The history Hessian constant `C_H` of (4.6). -/
  CH : ℝ
  /-- The relative size `ζ` of the older gradient in (4.7). -/
  ζ : ℝ
  /-- The radius of the label ball. -/
  radius : ℝ
  /-- The target parameter; the scaled target time is `y⁻¹/σ`. -/
  y : ℝ
  /-- The profile parameter `δ`. -/
  δ : ℝ
  /-- The child shear size. -/
  hchild : ℝ
  /-- `C_M ≥ 0`. -/
  CM_nonneg : 0 ≤ CM
  /-- `C_H ≥ 0`. -/
  CH_nonneg : 0 ≤ CH
  /-- `ζ ≥ 0`. -/
  zeta_nonneg : 0 ≤ ζ
  /-- The radius is nonnegative. -/
  radius_nonneg : 0 ≤ radius
  /-- `δ ≥ 0`. -/
  delta_nonneg : 0 ≤ δ
  /-- The child shear is nonnegative. -/
  child_nonneg : 0 ≤ hchild
  /-- `a ≥ 1/2`. -/
  coupling_lower : 1/2 ≤ P.a
  /-- The activation shear is positive. -/
  shear_pos : 0 < P.shear
  /-- `σ > 0`. -/
  sigma_pos : 0 < P.sigma
  /-- `σ ≤ 1/4`. -/
  sigma_small : P.sigma ≤ 1/4
  /-- `ε ≤ 1`. -/
  epsilon_small : P.epsilon ≤ 1
  /-- `y > 0`. -/
  y_pos : 0 < y
  /-- `y ≤ 1/2`. -/
  y_small : y ≤ 1/2
  /-- The scaled target time is at most the horizon. -/
  target_le_horizon : y⁻¹/P.sigma ≤ P.horizon
  /-- The horizon is at least one. -/
  horizon_lower : 1 ≤ P.horizon
  /-- The horizon exceeds the target time by at most one. -/
  short_extension : P.horizon-y⁻¹/P.sigma ≤ 1
  /-- The total error, weighted by the neighbor stability constant and `Θ⁴⁰`, is at most `10⁻⁶`. -/
  small : 1000000*neighborStabilityConstant*
    (16*(P.epsilon*P.horizon*(4*P.G)^2+P.totalError hτ hτT H CM CH radius))*P.horizon^40 ≤ 1
  /-- The fixed phase normal `m₀` is the activation direction of the initial frame cross product. -/
  normal_choice : D.m₀=activationDirection (D.deformationEquiv ⟨τ, hτ.le, hτT.le⟩ 0)
    (cross (unit (P.m τ)) (unit (P.v τ)))
  /-- The history pressure Hessian at the center is symmetric. -/
  history_symmetric : ∀ t, (H.H.field t 0).IsSymmetric
  /-- `h(t₀) τ ≥ 1`. -/
  history_layer : 1 ≤ P.shear*τ
  /-- The history strain at the center is at most `C_M h(t₀)`. -/
  history_strain : ∀ t : Icc (0 : ℝ) τ,
    ‖(D.initial τ hτ hτT.le).M.field t 0‖ ≤ CM*P.shear
  /-- The label Hessian of the history is at most `C_H h(t₀)²`. -/
  history_hessian : ‖H.coefficients.labelHessian 0‖ ≤ CH*P.shear^2
  /-- `16(C_act + 1)ζ ≤ 1`. -/
  activation_small : 16*(activationConstant CM CH+1)*ζ ≤ 1
  /-- `G + error ≤ ζ h(t₀)`. -/
  activation_error : P.G+P.error ≤ ζ*P.shear
  /-- The parent strain compresses along the unit ray at activation. -/
  activation_compression : ⟪D.M.field ⟨τ, hτ.le, hτT.le⟩ 0 (unit (P.m τ)), unit (P.m τ)⟫_ℝ < 0

namespace Guards

variable (A : Guards hτ hτT P H)

omit [CompleteSpace U] in
include A in
/-- The coupling `a` is positive. -/
theorem a_pos : 0 < P.a := by linarith only [A.coupling_lower]

omit [CompleteSpace U] in
include A in
/-- The time scale `ε` is positive. -/
theorem epsilon_pos : 0 < P.epsilon := Real.sqrt_pos.mpr (div_pos A.a_pos A.shear_pos)

omit [CompleteSpace U] in
/-- The ray scale is positive. -/
theorem rayScale_pos : 0 < P.rayScale hτ hτT := by
  exact activationRayScale_pos _ (activation_cross_ne_zero _ _
    (P.ray_nonzero τ ⟨le_rfl, hτT.le⟩) (P.velocity_nonzero τ ⟨le_rfl, hτT.le⟩)
    (P.tangent τ ⟨le_rfl, hτT.le⟩))

omit [CompleteSpace U] in
/-- The terminal bound is nonnegative. -/
theorem terminalBound_nonneg : 0 ≤ P.terminalBound A.CM A.CH := by
  unfold ParentFrame.terminalBound activationConstant
  positivity [A.CM_nonneg, A.CH_nonneg, D.inverseBound_pos, A.shear_pos]

omit [CompleteSpace U] in
/-- The neighbor cost is nonnegative. -/
theorem neighborCost_nonneg : 0 ≤ P.neighborCost hτ hτT H A.CM A.CH := by
  have hc := historyLabelDifferenceCost_nonneg H
  have hs := rayScale_pos hτ hτT P
  have he := A.epsilon_pos
  have ht := A.terminalBound_nonneg
  unfold ParentFrame.neighborCost
  positivity

omit [CompleteSpace U] in
/-- The total error is nonnegative. -/
theorem totalError_nonneg : 0 ≤ P.totalError hτ hτT H A.CM A.CH A.radius :=
  add_nonneg P.error_nonneg (mul_nonneg A.neighborCost_nonneg A.radius_nonneg)

omit [CompleteSpace U] in
/-- At activation the parent strain differs from the rank-one shear `h(t₀) q ⊗ p` by at most
`ζ h(t₀)`. -/
private theorem activation_perturbation :
    ‖D.M.field ⟨τ, hτ.le, hτT.le⟩ 0-P.shear • rankOne ℝ (unit (P.v τ)) (unit (P.m τ))‖ ≤
      A.ζ*P.shear := by
  have ht : τ ∈ Icc τ D.T := ⟨le_rfl, hτT.le⟩
  have hr := P.remainder_bound τ ht
  have hclamp : D.clamp τ = ⟨τ, hτ.le, hτT.le⟩ := Data.clamp_coe D ⟨τ, hτ.le, hτT.le⟩
  rw [hclamp] at hr
  calc
    _ = ‖P.B τ+(D.M.field ⟨τ, hτ.le, hτT.le⟩ 0-P.B τ-
      P.shear • rankOne ℝ (unit (P.v τ)) (unit (P.m τ)))‖ := by congr 1; module
    _ ≤ ‖P.B τ‖+‖D.M.field ⟨τ, hτ.le, hτT.le⟩ 0-P.B τ-
      P.shear • rankOne ℝ (unit (P.v τ)) (unit (P.m τ))‖ := norm_add_le _ _
    _ ≤ P.G+P.error := add_le_add (P.B_bound τ ht) hr
    _ ≤ A.ζ*P.shear := A.activation_error

/-- The activation selection: a positive ray scale that sends the scaled ray to `e₃`, and a nonzero
terminal coordinate `ξ` with slope `λ ∈ [0, 8(C_act+1)/ε]` whose scaled velocity at time zero is
`(-λ, 1, ·)` as in (4.8). -/
private theorem selection :
    0 < P.rayScale hτ hτT ∧
      scaledRay P.m P.v (fun s ↦ D.normal.field (D.clamp s) 0)
        (P.rayScale hτ hτT) τ P.a P.epsilon 0 = ![0, 0, 1] ∧
      ∃ ξ : U, ∃ lam : ℝ, ξ ≠ 0 ∧ 0 ≤ lam ∧
        lam ≤ 8*(activationConstant A.CM A.CH+1)/P.epsilon ∧
        ‖ξ‖ ≤ P.terminalBound A.CM A.CH ∧
        scaledVelocity P.m P.v (fun s ↦ uncutVelocity τ hτ hτT H ξ s 0) τ P.a P.epsilon 0 0 =
            -lam ∧
        scaledVelocity P.m P.v (fun s ↦ uncutVelocity τ hτ hτT H ξ s 0) τ P.a P.epsilon 0 1 = 1 :=
            by
  exact exists_activated_primary τ hτ hτT H P.m P.v
    (P.ray_nonzero τ ⟨le_rfl, hτT.le⟩) (P.velocity_nonzero τ ⟨le_rfl, hτT.le⟩)
    (P.tangent τ ⟨le_rfl, hτT.le⟩) A.normal_choice A.history_symmetric
    P.shear A.CM A.CH A.ζ P.a P.epsilon A.shear_pos A.history_layer
    A.CM_nonneg A.CH_nonneg A.zeta_nonneg A.epsilon_pos A.history_strain
    A.history_hessian A.activation_small A.activation_perturbation A.activation_compression

/-- The terminal coordinate chosen by `selection`. -/
@[expose] def terminal : U :=
  Classical.choose (show ∃ ξ : U, ∃ lam : ℝ, ξ ≠ 0 ∧ 0 ≤ lam ∧
      lam ≤ 8*(activationConstant A.CM A.CH+1)/P.epsilon ∧
      ‖ξ‖ ≤ P.terminalBound A.CM A.CH ∧
      scaledVelocity P.m P.v (fun s ↦ uncutVelocity τ hτ hτT H ξ s 0)
        τ P.a P.epsilon 0 0 = -lam ∧
      scaledVelocity P.m P.v (fun s ↦ uncutVelocity τ hτ hτT H ξ s 0)
        τ P.a P.epsilon 0 1 = 1 from by
    exact A.selection.2.2)
/-- The slope `λ` chosen by `selection`. -/
def slope : ℝ := A.selection.2.2.choose_spec.choose

/-- The terminal coordinate is nonzero and bounded by `terminalBound`, the slope lies in
`[0, 8(C_act+1)/ε]`, and the scaled velocity at time zero is `(-slope, 1, ·)`. -/
theorem terminal_properties : A.terminal ≠ 0 ∧ 0 ≤ A.slope ∧
    A.slope ≤ 8*(activationConstant A.CM A.CH+1)/P.epsilon ∧
    ‖A.terminal‖ ≤ P.terminalBound A.CM A.CH ∧
    scaledVelocity P.m P.v (fun s ↦ uncutVelocity τ hτ hτT H A.terminal s 0)
      τ P.a P.epsilon 0 0 = -A.slope ∧
    scaledVelocity P.m P.v (fun s ↦ uncutVelocity τ hτ hτT H A.terminal s 0)
      τ P.a P.epsilon 0 1 = 1 := A.selection.2.2.choose_spec.choose_spec

end Guards
end Euler.PacketSourceGeometry

end

end
