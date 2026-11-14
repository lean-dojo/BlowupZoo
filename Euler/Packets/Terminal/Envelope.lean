/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Terminal.InitialData

/-!
# A common-radius envelope for the terminal datum

The compact terminal wave has Sobolev word bounds at a radius and cost fixed by the cutoff width
`δ`. They combine into the bound `wordCost ‖ξ‖ · majorant`, which persists at any larger radius, so
the terminal datum can share the common radius of the other packet inputs.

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
  Euler.LpCylinderTranslation Euler.ParameterWordGevrey Euler.Gevrey Euler.OperatorGevreyCalculus

variable {ι : Type*} [Fintype ι]

/-- The word radius of the terminal datum is nonnegative. -/
private theorem wordRadius_nonneg (δ : ℝ) : 0 ≤ wordRadius ι δ :=
  sobolevCoefficientRadius_nonneg (jetRadius δ) (jetRadius_nonneg δ)

/-- The word cost of the terminal datum is nonnegative. -/
theorem wordCost_nonneg (q : ℕ) (δ : ℝ) : 0 ≤ wordCost ι q δ :=
  sobolevCoefficientAmplitude_nonneg q (jetRadius δ) (scalarJetCost δ * terminalMass)
    (jetRadius_nonneg δ) (mul_nonneg (scalarJetCost_nonneg δ) terminalMass_nonneg)

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (δ : ℝ) (hδ : 0 < δ) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support)
  (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ) (hδ1 : δ ≤ 1)

include hd hδ1

/-- The translation orbit of the terminal initial datum has Sobolev blocks
at most `wordCost ‖ξ‖` times the majorant at the word radius. -/
private theorem initialData_word_bound (n : ℕ) :
    block directions q (fun a ↦ translate period a
      ((initialData D δ hδ ξ hs).value : CylinderL2 period U)) n 0 ≤
      (wordCost ι q δ*‖ξ‖)*majorant (wordRadius ι δ) 0 n := by
  apply (initialData_bound D δ hδ ξ hs directions hd q hδ1 n).trans_eq
  unfold wordCost sobolevCoefficientAmplitude
  ring

/-- The terminal word bound holds at every radius above the word radius. -/
theorem initialData_common_radius (R : ℝ) (hR : wordRadius ι δ ≤ R) (n : ℕ) :
    block directions q (fun a ↦ translate period a
      ((initialData D δ hδ ξ hs).value : CylinderL2 period U)) n 0 ≤
      (wordCost ι q δ*‖ξ‖)*majorant R 0 n :=
  (initialData_word_bound D δ hδ ξ hs directions hd q hδ1 n).trans
    (mul_le_mul_of_nonneg_left (majorant_radius_mono _ R (wordRadius_nonneg δ) hR 0 n)
      (mul_nonneg (wordCost_nonneg q δ) (norm_nonneg ξ)))

end Euler.PacketTerminalDatum
