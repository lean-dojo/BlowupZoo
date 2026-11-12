/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Initialized.Correction.Data
public import Euler.Packets.Source.ResidualEquation

/-!
# Residual identity of the initialized packet

The velocity of the initialized packet and its time derivative as fields, and the all-order
approximation residual identity of its correction data; these are the source constructions for
the joined solver.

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
  Euler.PacketProfileRecursion Euler.AllOrderDriftCorrection

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

/-- The initialized velocity, the sum of the first `N + 1` assembled profiles. -/
abbrev initializedVelocity (N : ℕ) (κ : ℝ) : VectorField :=
  sourceVelocity M (Solver.joined τ hτ hτT B) (initializedPrimary D τ hτ hτT B δ hδ ξ hs α) N κ

/-- The residual identity of the initialized correction data. -/
abbrev initializedApproximationResidual (Ag : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k) :
    ApproximationResidual period D.T_pos
      (initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Ag N hN k hk) :=
  sourceApproximationResidual M hTime _ _ Ag N hN k hk

end Euler.PacketTerminalDatum
