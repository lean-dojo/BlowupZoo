/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Parent.Forward.ShortRadius
public import Euler.Construction.Scales.Source.Bounds.UniformEnvelope
public import Euler.Construction.Base.Packet.Setup

/-!
# Uniform source envelope for the first packet

The first packet has size parameter `firstParameterSize T δ h = 4 + K + T⁻¹ + δ⁻¹ + h`, where
`K = solutionLabelConstant`. This parameter bounds the label constant, the inverse time, the inverse
profile width and the shear. The short forward radius estimate of `Euler.ParentInitializedRadius`
then gives the radius primitives and the output cost bound
`uniformConstant·profileEnvelope(X)^uniformPower ≤ frequencyConstant·X^frequencyPower`, uniformly in
`β` and the support scale. This is the polynomial bound on the size parameter `P_{J−1}` of the first
packet in §5.2 and §5.5 of the paper. The `local notation` lines abbreviate the fixed first-packet
objects.

## Main definitions

* `firstParameterSize`: the size parameter `4 + K + T⁻¹ + δ⁻¹ + h` of the first packet

## Main results

* `firstParameterSize_bounds`: the size parameter dominates `1`, `2`, the label constant, `T⁻¹`,
  `δ⁻¹` and the shear
* `firstPacket_uniform_primitives`: with `X = firstParameterSize T δ h`, the first packet has radius
  primitives with envelope `profileEnvelope X`, the amplitude bound `δh·g ≤ profileEnvelope X`, and
  the output cost bound `frequencyConstant·X^frequencyPower`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.2 and 5.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 15.1 to 15.5.
-/

public section

noncomputable section

namespace Euler.BaseDatum

open Set Euler.PacketSupport Euler.ParentPacketFrames Euler.PacketTerminalDatum
  Euler.PacketCylinderField Euler.PacketUniformSource Euler.ParentInitializedRadius

/-- The size parameter `4 + K + T⁻¹ + δ⁻¹ + h` of the first packet. -/
@[expose] def firstParameterSize (T δ hchild : ℝ) : ℝ :=
  4+solutionLabelConstant+T⁻¹+δ⁻¹+hchild

/-- The size parameter dominates `1`, `2`, the label constant, `T⁻¹`, `δ⁻¹` and the shear. -/
theorem firstParameterSize_bounds (T δ hchild : ℝ) (hT : 0 < T) (hδ : 0 < δ)
    (hh : 0 ≤ hchild) :
    1 ≤ firstParameterSize T δ hchild ∧ solutionLabelConstant ≤ firstParameterSize T δ hchild ∧
    T⁻¹ ≤ firstParameterSize T δ hchild ∧ 2 ≤ firstParameterSize T δ hchild ∧
    δ⁻¹ ≤ firstParameterSize T δ hchild ∧ hchild ≤ firstParameterSize T δ hchild := by
  have hK := one_le_solutionLabelConstant
  have hTi := (inv_pos.mpr hT).le
  have hdi := (inv_pos.mpr hδ).le
  unfold firstParameterSize
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

variable (β : ℝ) (hβ : |β| ≤ 1) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
  (T : ℝ) (hT : 0 < T) (hTB : T ≤ initialTime)

local notation "A" => firstPacketInputs β hβ ell hell hell1 T hT hTB
local notation "G" => packetBaseParent β hβ ell hell hell1 T hT hTB
local notation "L" => SmoothState.labels (packetBaseState β hβ ell hell hell1 T hT hTB)
local notation "H" => packetBaseLowBounds β hβ ell hell hell1 T hT hTB
local notation "D" =>
  Parent.transverseData G firstNormal firstNormal_unit firstFrame support compact
local notation "BC" => sourceCoefficientBudget (Parent.meanData G H)
  (Euler.TransversePacketProvider.Solver.forward
    (Euler.TransversePacketProvider.InitialData.zero period D)) rfl (ForwardInputs.normal A)

/-- With `X = firstParameterSize T δ h`, the first packet has radius primitives with envelope
`profileEnvelope X`, the amplitude bound `δh·g ≤ profileEnvelope X`, and the output cost
bound `frequencyConstant·X^frequencyPower`. -/
theorem firstPacket_uniform_primitives (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hchild : ℝ) (hh : 0 ≤ hchild) :
    let X := firstParameterSize T δ hchild
    Euler.PacketForwardRadius.RadiusPrimitives (A).linear (A).mean (A).normal BC δ firstCoordinate
      (profileEnvelope X) ∧
    (∀ t, (δ*hchild)*(A).linear.g t ≤ profileEnvelope X) ∧
    Euler.PacketInitializedOutputCost.uniformConstant*
      (profileEnvelope X)^Euler.PacketInitializedOutputCost.uniformPower ≤
      frequencyConstant*X^frequencyPower := by
  let X := firstParameterSize T δ hchild
  obtain ⟨hX,hK,hTi,h2,hd,hhX⟩ := firstParameterSize_bounds T δ hchild hT hδ hh
  have hr := (L).shortForward_radius_primitives H firstNormal firstNormal_unit firstFrame support
    compact
    initialCoefficientCost initialCoefficientCost_nonneg
    (fun t x _ ↦ packetBase_strain_bound β hβ ell hell hell1 T hT hTB t x)
    (packetBase_short T hTB) (Metric.ball 0 (1/2 : ℝ)) Metric.isOpen_ball.measurableSet
    Metric.isOpen_ball subset_halfBall
    (fun x hx ↦ le_of_lt (by simpa only [Metric.mem_ball,dist_zero_right] using hx))
    T⁻¹ (hTB.trans initialTime_le_one) le_rfl δ firstCoordinate X hK hTi h2
    (zero_le_one.trans hX) hd (by simpa only [firstCoordinate_norm] using hX)
  have hSX : X ≤ sourceEnvelope X :=
    (inputEnvelope_bounds X X hX le_rfl).2.1.trans
      (Euler.PacketSourceRadius.le_sourceRadiusEnvelope _
        (zero_le_one.trans (inputEnvelope_bounds X X hX le_rfl).1))
  refine ⟨hr.mono (profileEnvelope_bounds X hX).2.1,?_,frequency_bound X hX⟩
  intro t
  change (δ*hchild)*1 ≤ _
  rw [mul_one]
  exact ((mul_le_mul_of_nonneg_right hδ1 hh).trans_eq (one_mul _)).trans
    (hhX.trans (hSX.trans (profileEnvelope_bounds X hX).2.1))

end Euler.BaseDatum
