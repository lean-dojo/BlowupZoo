/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Source.PressureRemainder
public import Euler.Packets.Initialized.Pressure.Budgets

/-!
# Leading force and remainder of the initialized pressure

The initialized finite pressure is the fast force of its angular pressure plus a covector
remainder of size `k⁻²`, by the source lemmas with the joined solver and the terminal primary.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 9 to 13.
-/

public section

noncomputable section

namespace Euler.PacketTerminalDatum

open Set InnerProductSpace Euler.SpatialCutoffs Euler.TransversePacketProvider
  Euler.PacketCylinderField Euler.PacketProfileRecursion

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

/-- The angular pressure, the angle derivative of the primary pressure jet. -/
abbrev initializedAngularPressure : ScalarField := sourceAngularPressure
    (initializedPrimary D τ hτ hτT B δ hδ ξ hs α)

variable (P : InitializedPacketBudget M hTime τ hτ hτT B δ ξ α)

/-- A chosen pressure budget at grade `p`. -/
def initializedPressureBudget (p : ℕ) :=
  Classical.choice (initializedPressureBudget_exists M D hTime τ hτ hτT B δ hδ ξ hs α P p)

end Euler.PacketTerminalDatum
