/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cutoffs.Spatial
import Euler.Packets.Terminal.Admissible
public import Euler.Packets.Terminal.DatumBounds
public import Euler.Transverse.Packets.Forcing

/-!
# Terminal initial data

The compactly supported terminal wave `terminal` is an admissible terminal coordinate field: it
is supported in the data support, has mean zero and a smooth translation orbit. Its Sobolev blocks
have the fixed Gevrey bound.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketTerminalDatum

open Set Euler.SpatialCutoffs Euler.TransversePacketProvider Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.ParameterWordGevrey Euler.Gevrey
open scoped ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (δ : ℝ) (hδ : 0 < δ) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support)

/-- The terminal profile as supported, mean-zero initial data with a smooth
translation orbit. -/
@[expose] def initialData : InitialData period D where
  value := ⟨terminal δ hδ ξ, by
    exact terminal_supported δ hδ ξ D.support D.support_measurable hs⟩
  orbit := terminal_orbit_contDiff δ hδ ξ
  mean_zero := by exact terminal_average_zero δ hδ ξ

/-- The Sobolev blocks of the terminal initial data have the fixed Gevrey
bound with amplitude `scalarJetCost δ ‖ξ‖ terminalMass` at the word radius.
-/
theorem initialData_bound {ι : Type*} [Fintype ι]
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (hδ1 : δ ≤ 1) (n : ℕ) :
    block directions q (fun b ↦ translate period b
      ((initialData D δ hδ ξ hs).value : CylinderL2 period U)) n 0 ≤
      sobolevCoefficientAmplitude ι q (jetRadius δ) (scalarJetCost δ * ‖ξ‖ * terminalMass) *
        majorant (wordRadius ι δ) 0 n :=
  terminal_block_bound directions hd q δ hδ hδ1 ξ n 0

end Euler.PacketTerminalDatum
