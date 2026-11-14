/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Initialized.Uniform.Costs

/-!
# Parameter bounds of the canonical correction

Bounds for the parameters entering the canonical correction, all by the same polynomial
envelope. The radius primitives are monotone in the envelope parameter.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 9 to 13.
-/

public section

noncomputable section

namespace Euler.PacketInitializedCost

open Euler.PacketTerminalDatum Euler.PacketProfileRecursion Euler.PacketCylinderField
  Euler.PacketCorrectionPrimitive

/-- The envelope dominates `1`, `W` and the radius and primitive envelopes. -/
theorem envelope_bounds (W : ℝ) (hW : 0 ≤ W) :
    1 ≤ envelope W ∧ W ≤ envelope W ∧ Euler.PacketRadiusPolynomial.radiusEnvelope W ≤ envelope W ∧
      primitiveEnvelope period W ≤ envelope W := by
  have hrq := Euler.PacketRadiusPolynomial.requiredEnvelope_nonneg W hW
  have hm := Euler.PacketRadiusPolynomial.meanEnvelope_nonneg W hW
  have hg := Euler.PacketRadiusPolynomial.gradeEnvelope_nonneg W hW
  have ht := Euler.PacketRadiusPolynomial.terminalEnvelope_nonneg W hW
  have hr : 0 ≤ Euler.PacketRadiusPolynomial.radiusEnvelope W := by
    unfold Euler.PacketRadiusPolynomial.radiusEnvelope
    positivity
  have hp := (primitive_components period W hW).1
  unfold envelope
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end Euler.PacketInitializedCost

namespace Euler.PacketRadiusPolynomial.RadiusPrimitives

open Euler.PacketTerminalDatum Euler.PacketProfileRecursion Euler.PacketCylinderField

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Euler.TransversePacketProvider.Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {M : Euler.MeanPacketProvider.Data} {Rm Tc : ℝ} {O : Operators}
  {C : CoefficientData period Tc O}
  {LM : Euler.MeanPacketProvider.Budget M 6 Rm}
  {L : Euler.TransversePacketJoin.Budget D τ hτ hτT (Fin 4) 6}
  {NB : Euler.TransversePacketJoin.NormalBudget D 6 L.R}
  {BC : CoefficientBudget C} {δ : ℝ} {ξ : U} {X Y : ℝ}

/-- The radius primitives are monotone in the parameter. -/
theorem mono (H : RadiusPrimitives LM L NB BC δ ξ X) (hXY : X ≤ Y) :
    RadiusPrimitives LM L NB BC δ ξ Y := {
  one := H.one.trans hXY
  total_time := H.total_time
  mean_time := H.mean_time
  history_inverse_time := H.history_inverse_time.trans hXY
  mean_inverse_time := H.mean_inverse_time.trans hXY
  history_gram := H.history_gram.trans hXY
  original_joined := H.original_joined.trans hXY
  original_mean := H.original_mean.trans hXY
  joined_radius := H.joined_radius.trans hXY
  joined_frame := H.joined_frame.trans hXY
  joined_first := H.joined_first.trans hXY
  joined_propagator := H.joined_propagator.trans hXY
  joined_inverse := H.joined_inverse.trans hXY
  normal_radius := H.normal_radius.trans hXY
  normal_amplitude := H.normal_amplitude.trans hXY
  normal_inverse := H.normal_inverse.trans hXY
  mean_radius := H.mean_radius.trans hXY
  mean_frame := H.mean_frame.trans hXY
  mean_first := H.mean_first.trans hXY
  mean_forcing := H.mean_forcing.trans hXY
  coefficient_radius := H.coefficient_radius.trans hXY
  coefficient_cost := H.coefficient_cost.trans hXY
  delta_inverse := H.delta_inverse.trans hXY
  terminal := H.terminal.trans hXY }

end Euler.PacketRadiusPolynomial.RadiusPrimitives
