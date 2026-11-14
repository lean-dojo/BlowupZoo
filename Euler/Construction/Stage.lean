/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Parent.Renewal.Prefix

public import Euler.Construction.Scales.Consequences

/-!
# The stage invariant of §5.4

A `Stage S n` is the state of §5.4 at the paper's stage `j = J + n` for the scales `S`: the
parent `U_{j-1}`, which is the flow after the first packet and `n` normal packets, together with
the bounds that the next application of Proposition 4.1 and Proposition 3.1 needs. The first
packet of §5.6 establishes stage `0`, that is `j = J`
(`Euler.PacketInductionScales.Scales.firstStage`), and the inductive step of §5.7 passes from
stage `n` to stage `n + 1` (`EulerPacketInduction.Stage.successor`). The fields follow the four
items of §5.4.

* (i) The parent is a smooth odd exact Euler solution. At the origin, on `[t_{j-1}, S_{j-1}]`, its
  gradient has the shear form (4.3) over the older gradient `B = M_{j-2}(t, 0)`, with
  `|E| ≤ k_{j-1}^{-1/4}` and `h(t_{j-1}) = h_{j-1}`. The older gradient satisfies `‖B‖ ≤ C G∗`
  with `G∗ = 1 + h_{j-2}`, as in §5.5.
* (ii) At activation `a, β x_{j-1}² ∈ [1/2, 2]`, and for `j > J` the compression part
  `B_pp < 0` of (4.7) holds with room for the error `E`.
* (iii) The gradient and pressure-Hessian bounds (5.4), `‖M_{j-1}‖ ≤ C_M h_{j-1}` and
  `‖H_{j-1}‖ ≤ C_H h_{j-1} h_{j-2}`, and the one-sided bounds (5.5) with `L = C₁ B_c + 1` and
  `r = x₀^{-1000}` as in (5.6) and (5.3). The constants `B_e`, `B_c` and `K` of (5.5) are bounded
  by their base values plus the summed increments of the earlier stages (§5.5, §5.7).
* (iv) The particle-map bound (3.16) with `K_h = k_{j-1}^{C∗}` and `C∗ = 80`.

The times are those of (5.8): the activation time `t_{j-1}` is `0` at `j = J` and at least
`S_base/12` for `j > J`, and the parent lives until `S_{j-1} = t_{j-1} + 2W_j ≤ S_base`.

## Main definitions

* `EulerPacketInduction.frameData`: the transverse packet data of a parent in the first plane.
* `EulerPacketInduction.Stage`: the state of §5.4 at stage `n`.

## Main results

* `EulerPacketInduction.Stage.coupling_bounds`: the coupling lies in `[1/2, 2]`.
* `EulerPacketInduction.Stage.horizon_lower`: the horizon exceeds a twelfth of the base horizon.
* `EulerPacketInduction.Stage.core_cap`: the core constant is at most `C_M h_{J-1} + 2`.
* `EulerPacketInduction.Stage.source_stage`: the numerical guards of §5.5 at the stage.
* `EulerPacketInduction.Stage.strain_bound`, `EulerPacketInduction.Stage.curvature_bound`: the
  strain and pressure-Hessian bounds (5.4) of the parent.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.4 to 5.7; Propositions 3.1 and 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1).
  Sections 2 to 6, 13.1, 14, 15.2 to 15.5, 16.2, 16.3, 17.1 and 17.2.
-/

public section

noncomputable section

namespace EulerPacketInduction

open Set Finset Real InnerProductSpace Euler.ParentPacketFrames Euler.BaseDatum Euler.PacketSupport
  Euler.PacketSourceGeometry Euler.PacketNormalizedPrimary Euler.PacketLowConstants
  Euler.PacketInductionScales Euler.PacketSourceScaleChoice Euler.PacketSourceScaleSequence
  Euler.PacketSourceScaleNormalForm Euler.PacketBaseGuardScales Euler.ParentRenewalScale
  EulerMeanHarmonic

/-- The transverse packet data of a parent in the first plane. -/
@[expose] def frameData (A : Parent) : Euler.TransversePacketProvider.Data FirstPlane :=
  A.transverseData firstNormal firstNormal_unit firstFrame support compact

/-- The state of §5.4 at the paper's stage `j = J + n`: the parent `U_{j-1}` with its Euler
state, low bounds and particle-map bound, the activation time `t_{j-1}` and horizon `S_{j-1}` of
(5.8), the bounds (5.4) and (5.5), and the parent frame with its shear, coupling and tilt. -/
structure Stage {c B : ℝ} (S : Scales c B) (n : ℕ) where
  /-- The parent `U_{j-1}`, the flow after the first packet and `n` normal packets. -/
  parent : Parent
  /-- The parent as a smooth odd exact Euler solution with its particle-map data, §5.4 (i). -/
  state : SmoothState parent
  /-- The low-order bounds of the parent: the constants `B_e`, `B_c`, `K` of (5.5), `L` of (5.6)
  and the radius `r` of (5.3), which enter the coercivity condition (3.11). -/
  low : LowBounds parent
  /-- The activation time `t_{j-1}` of the packet built over the parent. -/
  time : ℝ
  /-- `t_{j-1} ≥ 0`. -/
  time_nonneg : 0 ≤ time
  /-- The first stage `j = J` is activated at time zero: `t_{J-1} = 0` (§5.3). -/
  time_zero : n=0 → time=0
  /-- For `j > J` the activation time is at least `S_base/12`, from `t_J ≥ S_base/12` (§5.5). -/
  time_lower : n ≠ 0 → baseHorizon S.J S.X/12 ≤ time
  /-- The parent lives until the retained horizon `S_{j-1} = t_{j-1} + 2W_j` of (5.8). -/
  horizon_eq : parent.T=time+2*timeWidth S.J S.X n
  /-- The horizons nest: `S_{j-1} ≤ S_base` (§5.5). -/
  horizon_le : parent.T ≤ baseHorizon S.J S.X
  /-- The parent carries the label scale `ℓ_j` of (5.3) of the packet built over it. -/
  scale_eq : parent.ell=supportScale S.J S.X n
  /-- The particle-map bound of §5.4 (iv): the label constant of (3.15) is `K_h = k_{j-1}^{C∗}`
  with `C∗ = 80`. -/
  label_eq : state.labels.K=(previousFrequency S.J S.D S.X n)^80
  /-- The gradient bound of (5.4): `‖M_{j-1}‖ ≤ C_M h_{j-1}` on `[0, S_{j-1}]`. -/
  gradient_bound : ∀ (t : Icc (0 : ℝ) parent.T) x,
    ‖fderiv ℝ (fun y ↦ state.evolution.velocity (t, y)) x‖ ≤
      gradientConstant*previousShear S.J S.X n
  /-- The pressure-Hessian bound of (5.4): `‖H_{j-1}‖ ≤ C_H h_{j-1} h_{j-2}` on `[0, S_{j-1}]`. -/
  hessian_bound : ∀ (t : Icc (0 : ℝ) parent.T) x,
    ‖fderiv ℝ (state.evolution.force t) x‖ ≤
      hessianConstant*previousShear S.J S.X n*olderShear S.J S.X n
  /-- The exterior bound of (5.5): the constant `B_e` of the lower bound `-B_e I` on the initial
  symmetric gradient outside `|x| < r` is at most the uniform base bound plus the initial
  increments of the earlier normal stages. -/
  exterior_bound : low.Be ≤ initialCoefficientCost+∑ i ∈ range n, initialIncrement S.J S.X i
  /-- The core bound of (5.5): the constant `B_c` of the lower bound `-B_c I` inside `|x| < r` is
  at most `C_M h_{J-1}`, with `h_{J-1} = x₀¹⁰⁰⁰`, plus the initial increments of the earlier
  normal stages. This stays below `B_c = C_M h_{J-1} + 2` of (5.6) (`Stage.core_cap`). -/
  core_bound : low.Bc ≤ gradientConstant*S.X^1000+∑ i ∈ range n, initialIncrement S.J S.X i
  /-- The upper Hessian bound of (5.5): the constant `K` of `λmax(H_{j-1}) ≤ K` is at most the
  uniform base bound, plus the Hessian cost of the first packet (§5.6), plus the pressure
  increments of the earlier normal stages. It plays the role of `K_B + 1` in (5.5). -/
  pressure_bound : low.K ≤ initialCoefficientCost+initialPressureCost S.D S.X+
    ∑ i ∈ range n, pressureIncrement S.J S.X i
  /-- The coefficient of the displacement boundary term is `L = C₁ B_c + 1`, as in (5.6). -/
  boundary_eq : low.L=boundaryLocalizationC1*low.Bc+1
  /-- The core radius is `r = x₀^{-1000}`, as in (5.3). -/
  radius_eq : low.r=baseRadius S.X
  /-- The parent frame of §5.4 (i), activated at `t_{j-1}`: the older gradient
  `B = M_{j-2}(t, 0)`, the ray `m` and the transverse velocity `v` of (4.1), and the shear form
  (4.3) of the parent gradient at the origin. -/
  frame : ParentFrame (frameData parent) time
  /-- The shear at activation is `h(t_{j-1}) = h_{j-1}`, §5.4 (i). -/
  frame_shear : frame.shear=previousShear S.J S.X n
  /-- The bound `G` of the older gradient (`‖B‖ ≤ G`, `‖Ḃ‖ ≤ G²`) is at most `C G∗` with
  `G∗ = 1 + h_{j-2}`, as in §5.5. -/
  frame_bound : frame.G ≤ frameConstant*(1+olderShear S.J S.X n)
  /-- The error of the shear form (4.3) is `|E| ≤ k_{j-1}^{-1/4}`, §5.4 (i). -/
  frame_error : frame.error ≤ priorError S.J S.D S.X n
  /-- The coupling `a` differs from `1` by at most twice the summed renewal costs of the earlier
  stages: §5.7 starts from `a = 1` and bounds the successive ratios `a_new/a` summably. -/
  coupling_error : |frame.a-1| ≤ 2*∑ i ∈ range n, renewalCost S.J S.D 4 c frameConstant S.X i
  /-- The lower half of `β x_{j-1}² ∈ [1/2, 2]`, §5.4 (ii), with `β = σ²`. -/
  tilt_lower : 1/2 ≤ frame.sigma^2*(scaleSequence S.J S.X n)^2
  /-- The upper half of `β x_{j-1}² ∈ [1/2, 2]`, §5.4 (ii). -/
  tilt_upper : frame.sigma^2*(scaleSequence S.J S.X n)^2 ≤ 2
  /-- For `j > J`, the compression part `B_pp < 0` of (4.7) with room for the error:
  `B_pp + k_{j-1}^{-1/4} < 0` at `t_{j-1}`, where `p = m/|m|` (§5.4 (ii)). -/
  compression : n ≠ 0 →
    ⟪frame.B time (unit (frame.m time)), unit (frame.m time)⟫_ℝ+priorError S.J S.D S.X n < 0

namespace Stage

variable {c B : ℝ} {S : Scales c B} {n : ℕ} (P : Stage S n)

/-- The coupling `a` lies in `[1/2, 2]`, as §5.4 (ii) requires: the summed renewal costs are at
most `1/4`. -/
theorem coupling_bounds : 1/2 ≤ P.frame.a ∧ P.frame.a ≤ 2 :=
  Euler.ParentRenewalPrefix.bounds_of_accumulated_error S.renewal_series le_rfl n P.coupling_error

/-- The coupling is positive. -/
theorem coupling_pos : 0 < P.frame.a := by linarith only [P.coupling_bounds.1]

/-- The tilt `σ` is nonnegative. -/
theorem sigma_nonneg : 0 ≤ P.frame.sigma := sqrt_nonneg _

/-- The tilt `σ` is positive. -/
theorem sigma_pos : 0 < P.frame.sigma := by
  by_contra h
  have hz := le_antisymm (le_of_not_gt h) P.sigma_nonneg
  have ht := P.tilt_lower
  rw [hz, zero_pow (by decide : 2 ≠ 0), zero_mul] at ht
  norm_num at ht

/-- The activation time is before the horizon. -/
theorem time_lt : P.time < P.parent.T := by
  rw [P.horizon_eq]
  exact lt_add_of_pos_right _ (mul_pos (by norm_num) (timeWidth_pos S.J S.one_le_J S.x_pos n))

/-- The activation time is at most one. -/
theorem time_le_one : P.time ≤ 1 := P.time_lt.le.trans (P.horizon_le.trans S.time_small)

/-- The horizon is at least a twelfth of the base horizon. -/
theorem horizon_lower : baseHorizon S.J S.X/12 < P.parent.T := by
  by_cases hn : n=0
  · have ht := P.time_zero hn
    have heq : P.parent.T=baseHorizon S.J S.X := by
      rw [P.horizon_eq, ht, zero_add, hn, ← baseHorizon_eq_timeWidth S.J S.x_pos]
    rw [heq]
    have hp := baseHorizon_pos S.J S.one_le_J S.x_pos
    linarith only [hp]
  · exact (P.time_lower hn).trans_lt P.time_lt

/-- At a stage `n ≠ 0` the activation time is positive. -/
theorem time_pos (hn : n ≠ 0) : 0 < P.time :=
  (div_pos (baseHorizon_pos S.J S.one_le_J S.x_pos) (by norm_num)).trans_le (P.time_lower hn)

/-- At a stage `n ≠ 0` the inverse activation time is at most `12/S_base`. -/
theorem time_reciprocal (hn : n ≠ 0) : P.time⁻¹ ≤ 12/baseHorizon S.J S.X := by
  have hp := div_pos (baseHorizon_pos S.J S.one_le_J S.x_pos) (by norm_num : (0 : ℝ) < 12)
  have h := one_div_le_one_div_of_le hp (P.time_lower hn)
  simpa only [one_div, inv_div] using h

/-- The core constant is at most `B_c = C_M h_{J-1} + 2` of (5.6), with `h_{J-1} = x₀¹⁰⁰⁰`:
the summed initial increments are small. -/
theorem core_cap : P.low.Bc ≤ gradientConstant*S.X^1000+2 := by
  have h := P.core_bound
  have hs := S.initial_partial_sum n
  have hd := S.delta_small
  linarith only [h, hs, hd]

/-- The numerical guards of §5.5 at the stage, from `Scales.stage` and the frame normalization
`a, β x_{j-1}² ∈ [1/2, 2]`. -/
theorem source_stage : Euler.PacketSourceScaleGuards.StageGuards S.J S.D 4 c S.X
    geometryConstant (fun _ ↦ P.frame.a) (fun _ ↦ P.frame.sigma^2) n :=
  S.stage _ _ n P.coupling_bounds.1 P.coupling_bounds.2 P.tilt_lower P.tilt_upper

/-- The normalized tilt is at most two. -/
theorem normalized_sigma : P.frame.sigma*scaleSequence S.J S.X n ≤ 2 := by
  have h := P.tilt_upper
  have hx := S.one_le_scaleSequence n
  have hp := mul_nonneg P.sigma_nonneg (zero_le_one.trans hx)
  nlinarith only [h, hp, sq_nonneg (P.frame.sigma*scaleSequence S.J S.X n-1)]

/-- The strain of the parent satisfies the gradient bound (5.4), `‖M_{j-1}‖ ≤ C_M h_{j-1}`. -/
theorem strain_bound (t : Icc (0 : ℝ) P.parent.T) (x : ℝ^3) :
    ‖P.parent.strain.field t x‖ ≤ gradientConstant*previousShear S.J S.X n := by
  rw [P.state.evolution.strain_eq]
  exact P.gradient_bound _ _

/-- The pressure Hessian of the parent satisfies the bound (5.4),
`‖H_{j-1}‖ ≤ C_H h_{j-1} h_{j-2}`. -/
theorem curvature_bound (t : Icc (0 : ℝ) P.parent.T) (x : ℝ^3) :
    ‖P.parent.curvature.field t x‖ ≤
      hessianConstant*previousShear S.J S.X n*olderShear S.J S.X n := by
  rw [P.state.evolution.curvature_eq]
  exact P.hessian_bound _ _

end Stage
end EulerPacketInduction
