/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Stage.Bounds.UniformInitialBounds

/-!
# Polynomial bounds for the initial increments

This is the fixed-order form of (3.17): the oscillatory increment has `H^s` size at most
`ℓ^{-s}k^sα · sourceConstant s · X^{sourcePower s}` and the mean increment
`ℓ^{-s}k^{-2} · sourceConstant s · X^{sourcePower s}`. The frequency condition is the same
guard used by the exact packet construction (`initial_frequency_guard`).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketUniformSource

/-- The exact packet frequency guard implies the uniform guard of the initialized cost bounds. -/
private theorem initial_frequency_guard (X k : ℝ) (hX : 1 ≤ X)
    (h : frequencyConstant * X ^ frequencyPower ≤ Euler.PacketSourceFrequency.smallPower k) :
    Euler.PacketInitializedCost.uniformConstant*
      (profileEnvelope X)^Euler.PacketInitializedCost.uniformPower ≤
        Euler.PacketSourceFrequency.smallPower k := by
  have hW := (profileEnvelope_bounds X hX).1
  exact (Euler.PacketInitializedOutputCost.envelope_components _ (zero_le_one.trans hW)).1.trans
    ((Euler.PacketInitializedOutputCost.envelope_bound _ hW).trans
      ((frequency_bound X hX).trans h))

end Euler.PacketUniformSource

namespace Euler.PacketTerminalDatum

open Set Euler.SpatialCutoffs Euler.TransversePacketProvider Euler.PacketCylinderField
  Euler.PhysicalL2Scaling Euler.PacketUniformSource Euler.PacketInitialCost
  Euler.PacketSourceFrequency

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ) (hα : 0 < α)
  (L : Euler.TransversePacketJoin.Budget D τ hτ hτT (Fin 4) 6)
  (NB : Euler.TransversePacketJoin.NormalBudget D 6 L.R)
  {Rm : ℝ} (LM : Euler.MeanPacketProvider.Budget M 6 Rm)
  (X : ℝ) (hX : 1 ≤ X)
  (hW : Euler.PacketRadiusPolynomial.RadiusPrimitives LM L NB
    (sourceCoefficientBudget M (Solver.joined (P := period) τ hτ hτT B) hTime NB) δ ξ
      (profileEnvelope X))
  (hprofile : ∀ t, α * L.fullProfile t ≤ profileEnvelope X)
  (k : ℝ) (hk : 4 ≤ k)
  (hfrequency : frequencyConstant * X ^ frequencyPower ≤ smallPower k)

include hδ1 hα L NB LM hX hW hprofile hk hfrequency

/-- The bounds (3.17) at order `s`: the oscillatory increment is at most
`ℓ^{-s}k^sα · sourceConstant s · X^{sourcePower s}` and the mean increment
`ℓ^{-s}k^{-2} · sourceConstant s · X^{sourcePower s}`. -/
theorem derivativeSum_initializedInitial_le (s : ℕ) :
    derivativeSum s (initializedInitialHigh M D τ hτ hτT B δ hδ ξ hs α (truncation k) k) ≤
      (M.ℓ⁻¹)^s*k^s*α*(sourceConstant s*X^sourcePower s) ∧
    derivativeSum s (initializedInitialMean M D τ hτ hτT B δ hδ ξ hs α (truncation k) k) ≤
      (M.ℓ⁻¹)^s/k^2*(sourceConstant s*X^sourcePower s) := by
  have h := initialized_uniform_initial_bounds M D hTime τ hτ hτT B δ hδ hδ1 ξ hs α hα
    L NB LM (profileEnvelope X) hW hprofile k hk (initial_frequency_guard X k hX hfrequency) s
  have hc := source_bound s X hX
  have hell : 0 ≤ M.ℓ⁻¹ := (inv_pos.mpr M.ℓ_pos).le
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_left hc (by positivity)),
    h.2.trans (mul_le_mul_of_nonneg_left hc (by positivity))⟩

end Euler.PacketTerminalDatum
