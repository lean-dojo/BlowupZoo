/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Parent.Renewal.Prefix

public import Euler.Construction.Stage

/-!
# Propagation of the low-order budgets

The costs of each stage are summable (§5.5), so the cumulative bounds of the stage invariant pass
to the next stage: the initial and pressure increments, the localized coercivity guard, the frame
bounds and the coupling. The absolute geometric errors are absorbed by the same budgets. A
renewal error at most one gives the compression at activation.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 15.2 to 15.5.
-/

public section

noncomputable section

namespace EulerPacketInduction.Stage

open Set Finset Real Euler.ParentPacketFrames Euler.BaseDatum Euler.PacketInductionScales
  Euler.PacketLowConstants Euler.PacketSourceScaleChoice Euler.PacketSourceScaleSequence
  Euler.PacketBaseGuardScales Euler.ParentRenewalScale Euler.ParentRenewalPrefix EulerMeanHarmonic

variable {c B : ℝ} {S : Scales c B} {n : ℕ} (P : Stage S n)

/-- The initial cost bound passes to the next stage. -/
theorem initial_bound_succ (e : ℝ) (he : e ≤ initialIncrement S.J S.X n) :
    P.low.Be+e ≤ initialCoefficientCost+∑ i ∈ range (n+1), initialIncrement S.J S.X i ∧
    P.low.Bc+e ≤ gradientConstant*S.X^1000+∑ i ∈ range (n+1), initialIncrement S.J S.X i := by
  rw [sum_range_succ]
  constructor <;> linarith only [P.exterior_bound, P.core_bound, he]

/-- The pressure cost bound passes to the next stage. -/
theorem pressure_bound_succ (e : ℝ) (he : e ≤ pressureIncrement S.J S.X n) :
    P.low.K+e ≤ initialCoefficientCost+initialPressureCost S.D S.X+
      ∑ i ∈ range (n+1), pressureIncrement S.J S.X i := by
  rw [sum_range_succ]
  linarith only [P.pressure_bound, he]

/-- The localized coercivity guard holds at the next stage. -/
theorem next_localized (T ei ep : ℝ) (hT : 0 ≤ T) (hTcap : T ≤ baseHorizon S.J S.X)
    (hi0 : 0 ≤ ei) (hp0 : 0 ≤ ep)
    (hi : ei ≤ initialIncrement S.J S.X n) (hp : ep ≤ pressureIncrement S.J S.X n) :
    (P.low.K+ep)*(T^2/2)+(P.low.Be+ei)*T+
      boundaryLocalizationC2*(P.low.Bc+ei)*P.low.r^3*T ≤ 1/2 := by
  have hib := P.initial_bound_succ ei hi
  have hpb := P.pressure_bound_succ ep hp
  have his := S.initial_partial_sum (n+1)
  have hps := S.pressure_partial_sum (n+1)
  have hd := S.delta_small
  have hb := S.first.pressure_small
  rw [P.radius_eq]
  apply S.localized_guard T (P.low.K+ep) (P.low.Be+ei) (P.low.Bc+ei) hT
    (add_nonneg P.low.K_nonneg hp0) (add_nonneg P.low.Be_nonneg hi0)
    (add_nonneg P.low.Bc_nonneg hi0)
  · linarith only [hpb, hps, hd, hb]
  · linarith only [hib.1, his, hd]
  · linarith only [hib.2, his, hd]
  · exact hTcap

/-- The frame bounds hold at the next stage. -/
theorem next_frame_bounds :
    1 ≤ frameConstant*(1+previousShear S.J S.X n) ∧
    gradientConstant*previousShear S.J S.X n ≤ frameConstant*(1+previousShear S.J S.X n) ∧
    (gradientConstant*previousShear S.J S.X n)^2+
        hessianConstant*previousShear S.J S.X n*olderShear S.J S.X n ≤
      (frameConstant*(1+previousShear S.J S.X n))^2 := by
  have hp := S.one_le_previousShear n
  have hp0 := zero_le_one.trans hp
  have hf0 := zero_le_one.trans frame_properties.1
  have hold := S.olderShear_le n
  have hcf := frame_properties.2.1
  have hCH := frame_properties.2.2
  refine ⟨one_le_mul_of_one_le_of_one_le frame_properties.1 (by linarith only [hp]), ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hcf hp0).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hf0)
  · have h1 := mul_le_mul_of_nonneg_left hold (mul_nonneg hessian_nonneg hp0)
    have h2 := mul_le_mul_of_nonneg_right hCH (sq_nonneg (previousShear S.J S.X n))
    have h3 := mul_nonneg (sq_nonneg frameConstant)
      (show 0 ≤ 1+2*previousShear S.J S.X n by positivity)
    nlinarith only [h1, h2, h3]

/-- The coupling error bound passes to the next stage. -/
theorem coupling_error_succ (a : ℝ)
    (h : |a / P.frame.a - 1| ≤ renewalCost S.J S.D 4 c frameConstant S.X n) :
    |a-1| ≤ 2*∑ i ∈ range (n+1), renewalCost S.J S.D 4 c frameConstant S.X i := by
  have he := S.renewal_series.nonneg n
  have hd := relative_step_error P.coupling_pos P.coupling_bounds.2 he h
  rw [sum_range_succ]
  linarith only [hd, abs_sub_le a P.frame.a 1, P.coupling_error]

end EulerPacketInduction.Stage

namespace Euler.ParentPacketFrames.RenewalAtTarget

open InnerProductSpace Euler.PacketMovingFrame Euler.PacketSourceGeometry
  Euler.PacketNormalizedPrimary

/-- The compression inequality at activation from an error bound. -/
theorem background_compression_of_error_le_one
    {ι V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : Euler.TransversePacketProvider.Data V} {G : PhysicalGeometryData ι}
    {P : ParentFrame D G.targetTime} (J : RenewalAtTarget G P) (e : ℝ) (he : e ≤ 1) :
    ⟪P.B G.targetTime (unit (P.m G.targetTime)), unit (P.m G.targetTime)⟫_ℝ+e < 0 := by
  rw [J.background_compression_eq]
  have hm := G.compression_margin he
  have hc := G.nextCompression_le
  linarith only [hm, hc]

end Euler.ParentPacketFrames.RenewalAtTarget
