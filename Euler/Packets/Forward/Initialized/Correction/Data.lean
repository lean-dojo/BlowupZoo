/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Terminal.Admissible

import Euler.Analysis.Cutoffs.Spatial
public import Euler.Packets.Forward.Initialized.Profiles.Basic
public import Euler.Packets.Source.CorrectionData

/-!
# All-order data of the zero-history correction

The zero-history finite packet gives the data of the correction equation (3.51) of §3.6 at
frequency `k`. For even data both fields are odd.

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
  Euler.CylinderFieldReflection Euler.LpCylinderTranslation

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T)
  (δ : ℝ) (hδ : 0 < δ) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

/-- The zero-history packet field at frequency `k`, rescaled by `k`. -/
@[expose] def forwardInitializedNormalizedField (N : ℕ) (k : ℝ) :=
  sourceNormalizedField M hTime (.forward (InitialData.zero period D))
    (forwardInitializedPrimary D δ hδ ξ hs α) N k

/-- The all-order correction data of the zero-history packet at frequency `k`. -/
@[expose] def forwardInitializedCorrectionData (Ag : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k) : Euler.AllOrderCorrectionData.Data period D.T :=
  sourceCorrectionData M hTime (.forward (InitialData.zero period D))
    (forwardInitializedPrimary D δ hδ ξ hs α) Ag N hN k hk

/-- For even data, the zero-history correction data have the parities used by the drift
correction. -/
theorem parityData_forwardInitializedCorrectionData (eM : Euler.MeanPacketProvider.EvenData M)
    (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
    (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
    (hDM : ∀ t x, D.M.field t (-x) = D.M.field t x)
    (Ag : SourceCoefficientAgreement M D) (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k) :
    Euler.CorrectionAssembly.ParityData period
      (forwardInitializedCorrectionData M D hTime δ hδ ξ hs α Ag N hN k hk) :=
  parityData_sourceCorrectionData M hTime _ _ eM hF hDM
    (Solver.forward_preservesParity _ hSym hF hDM (by
      change reflection period (0 : CylinderL2 period U) = -0
      simp only [map_zero, neg_zero]))
    ((Euler.PacketForwardPrimary.forcing D).solution_jointParity _ hSym hF hDM (JointOdd.zero D.T)
      (terminal_reflection δ hδ (α • ξ))) Ag N hN k hk

end Euler.PacketTerminalDatum
