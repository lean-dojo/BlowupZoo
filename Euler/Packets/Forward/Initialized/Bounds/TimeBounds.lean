/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Forward.Initialized.Equations.ResidualEquation
public import Euler.Packets.Source.TimeBounds

/-!
# Time derivative of the zero-history packet

The time derivative of the normalized zero-history approximation is the source derivative field
of the forward solver; its word bound is `sourceNormalizedDerivativeField_bound`.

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

open Set Euler.SpatialCutoffs Euler.TransversePacketProvider Euler.PacketCylinderField

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T)
  (δ : ℝ) (hδ : 0 < δ) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

/-- The time derivative of the normalized zero-history field. -/
abbrev forwardInitializedNormalizedDerivativeField (N : ℕ) (k : ℝ) :=
  sourceNormalizedDerivativeField M hTime (.forward (InitialData.zero period D))
    (forwardInitializedPrimary D δ hδ ξ hs α) N k

end Euler.PacketTerminalDatum
