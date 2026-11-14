/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Terminal.Admissible

import Euler.Analysis.Cutoffs.Spatial
public import Euler.Packets.Initialized.Profiles.Basic
public import Euler.Packets.Source.CorrectionData

/-!
# All-order data of the initialized correction

The fully initialized finite packet gives the data of the correction equation (3.51) of §3.6 at
frequency `k`: the field rescaled by `k` and the residual multiplied by the inverse source
coefficients. For even data and history both fields are odd.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.PacketTerminalDatum

open Set Euler.SpatialCutoffs Euler.TransversePacketProvider Euler.PacketCylinderField

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

/-- The initialized packet field at frequency `k`, rescaled by `k`. -/
@[expose] def initializedNormalizedField (N : ℕ) (k : ℝ) :=
  sourceNormalizedField M hTime (Solver.joined τ hτ hτT B)
    (initializedPrimary D τ hτ hτT B δ hδ ξ hs α) N k

/-- The all-order correction data of the initialized packet at frequency `k`. -/
@[expose] def initializedCorrectionData (Ag : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k) : Euler.AllOrderCorrectionData.Data period D.T :=
  sourceCorrectionData M hTime (Solver.joined τ hτ hτT B)
    (initializedPrimary D τ hτ hτT B δ hδ ξ hs α) Ag N hN k hk

/-- For even data and history, the initialized correction data have the parities used by the
drift correction. -/
theorem parityData_initializedCorrectionData (eM : Euler.MeanPacketProvider.EvenData M)
    (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
    (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
    (hDM : ∀ t x, D.M.field t (-x) = D.M.field t x)
    (hBH : ∀ t x, B.H.field t (-x) = B.H.field t x)
    (Ag : SourceCoefficientAgreement M D) (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k) :
    Euler.CorrectionAssembly.ParityData period
      (initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Ag N hN k hk) :=
  parityData_sourceCorrectionData M hTime _ _ eM hF hDM
    (Solver.joined_preservesParity τ hτ hτT B hSym hF hDM hBH)
    (Euler.TransversePacketPrimary.solution_jointParity τ hτ hτT B _ hSym hF hDM hBH
      (terminal_reflection δ hδ (α • ξ))) Ag N hN k hk

end Euler.PacketTerminalDatum
