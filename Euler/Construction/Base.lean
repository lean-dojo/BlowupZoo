/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Stage
public import Euler.Construction.Base.FirstPacket.FirstChild
public import Euler.Construction.Base.FirstPacket.Frame

/-!
# The first packet of §5.6 as stage `0`

§5.6 of the paper applies Proposition 3.1 once over the base flow `U_B` of §5.1, on
`[0, S_base]`, with `ℓ = ℓ_{J-1} = r`, `k = k_{J-1}`, `δ = δ_{J-1}`, `m₀ = p` and `v(0) = q`.
The resulting solution `U_{J-1}` is the parent of the first normal stage `j = J`, and the base
gradient `M_B` is its older gradient. The packet establishes the state of §5.4 for `j = J`:
`firstStage` is `Stage S 0`. Its fields are checked as follows.

* The parent, its smooth state and its low bounds are those of `FirstScaleGuards.packet`, and
  the activation time is `t_{J-1} = 0`.
* The horizon is `S_base = 2W_J` of (5.7).
* The bounds (5.4), `‖M_{J-1}‖ ≤ C_M h_{J-1}` and `‖H_{J-1}‖ ≤ C_H h_{J-1}`, follow from
  `FirstPacketChoice.physical_bounds` and `initial_bounds`.
* The bounds (5.5) hold with no summed increment.
* The frame is `FirstPacketChoice.initialFrame`, with `h(0) = h_{J-1}`. The prescribed base
  matrix gives exactly `a = 1` and `β = σ² = x₀⁻²`, so the coupling error is zero and `β x₀² = 1`.
* There is no compression condition at `j = J`, whose activation time is zero.

`initialParent` is locally irreducible so that elaboration does not unfold the base flow.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.1, 5.4 and 5.6; Proposition 3.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 13.1, 16.1 to 16.3 and 17.1.
-/

public section

noncomputable section

namespace Euler.PacketInductionScales.Scales

open Set Finset Real InnerProductSpace Euler.BaseDatum Euler.PacketSupport
  Euler.PacketSourceGeometry Euler.PacketLowConstants EulerPacketInduction
  Euler.PacketSourceScaleSequence Euler.PacketBaseGuardScales Euler.ParentRenewalScale

-- Limit elaboration of the concrete flow only within this namespace scope.
attribute [local irreducible] initialParent

variable {c B : ℝ} (S : Scales c B)

/-- Stage `0` of the induction, the state of §5.4 for `j = J` established in §5.6: the first
packet `U_{J-1}` over the base solution, activated at time zero, with `a = 1` and `β = x₀⁻²`. -/
@[expose] def firstStage : Stage S 0 := by
  let F := S.first.packet S.one_le_J
  let P := F.initialFrame firstNormal firstNormal_unit firstFrame support compact
  have hparam := F.initialFrame_parameters firstNormal firstNormal_unit firstFrame support compact
  have hcost := F.initialFrame_costs firstNormal firstNormal_unit firstFrame support compact
  have hlow := S.first.lowBounds_values S.one_le_J
  have hbounds := initial_bounds (S.X^1000) (initialError S.D S.X)
    (one_le_pow₀ S.one_le_X) S.first.error_small
  have htilt : P.sigma^2*S.X^2=1 := by
    rw [show P.sigma=sqrt (S.X^(-2 : ℝ)) from hparam.2.1,
      sq_sqrt (rpow_nonneg S.x_pos.le _),rpow_neg S.x_pos.le]
    norm_num only [rpow_ofNat]
    exact inv_mul_cancel₀ (pow_ne_zero _ S.x_pos.ne')
  refine {
    parent := S.first.parent S.one_le_J
    state := S.first.state S.one_le_J
    low := S.first.lowBounds S.one_le_J
    time := 0
    time_nonneg := le_rfl
    time_zero := fun _ ↦ rfl
    time_lower := fun h ↦ (h rfl).elim
    horizon_eq := ?_
    horizon_le := le_rfl
    scale_eq := rfl
    label_eq := S.first.state_label S.one_le_J
    gradient_bound := ?_
    hessian_bound := ?_
    exterior_bound := ?_
    core_bound := ?_
    pressure_bound := ?_
    boundary_eq := rfl
    radius_eq := hlow.2.2.1
    frame := P
    frame_shear := hparam.2.2
    frame_bound := ?_
    frame_error := ?_
    coupling_error := ?_
    tilt_lower := ?_
    tilt_upper := ?_
    compression := fun h ↦ (h rfl).elim }
  · change baseHorizon S.J S.X=0+2*timeWidth S.J S.X 0
    rw [zero_add,baseHorizon_eq_timeWidth S.J S.x_pos]
  · intro t x
    have h := (F.physical_bounds S.first.spike_le_one S.first.shear_pos.le t x).1
    dsimp only [FirstScaleGuards.state, previousShear]
    exact h.trans hbounds.1
  · intro t x
    have h := (F.physical_bounds S.first.spike_le_one S.first.shear_pos.le t x).2
    dsimp only [FirstScaleGuards.state, previousShear, olderShear]
    simpa only [mul_one] using h.trans hbounds.2
  · rw [hlow.1]
    simp only [sum_range_zero,add_zero,le_refl]
  · rw [hlow.2.1]
    simpa only [sum_range_zero,add_zero] using hbounds.1
  · rw [hlow.2.2.2]
    simp only [sum_range_zero,add_zero,le_refl]
  · change P.G ≤ frameConstant*(1+1)
    rw [show P.G=1+initialCoefficientCost from hcost.1]
    have hf := Euler.PacketFirstLowBounds.firstRatio_pos
    have hm := gradient_properties.2.1
    have hc := frame_properties.2.1
    have h0 := frame_properties.1
    linarith only [hf,hm,hc,h0]
  · exact le_of_eq hcost.2
  · change |P.a-1| ≤ 2*∑ i ∈ range 0, renewalCost S.J S.D 4 c frameConstant S.X i
    rw [show P.a=1 from hparam.1]
    simp only [sub_self,abs_zero,sum_range_zero,mul_zero,le_refl]
  · change 1/2 ≤ P.sigma^2*S.X^2
    rw [htilt]
    norm_num
  · change P.sigma^2*S.X^2 ≤ 2
    rw [htilt]
    norm_num

end Euler.PacketInductionScales.Scales
