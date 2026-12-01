/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Correction.Coefficient.Budget
public import Euler.Transverse.Packets.Budgets.Normal

/-!
# Coefficient budgets of the direct-forward branch

The source and normal budgets give the coefficient budget of the all-order correction of §3.6.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider.SourceBudget

open Euler.PacketCorrectionCoefficients Euler.OperatorGevreyCalculus

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (L : SourceBudget D) {R : ℝ} (NB : Euler.TransversePacketJoin.NormalBudget D 6 R)

/-- The correction coefficient budget at the larger of the two source radii. The frame, frame
derivative and inverse bounds of the source suffice, so the forward and joined budgets share it. -/
@[expose] def correctionCoefficients (P : ℝ) [Fact (0 < P)] : CorrectionCoefficientBudget D P :=
  correctionCoefficientBudget D P (max L.Rc NB.Rc) L.C₀ L.C₁ NB.C
    (L.Rc_nonneg.trans (le_max_left _ _)) L.C₀_nonneg L.C₁_nonneg NB.C_nonneg
    (fun n t x ↦ (L.frame_bound n t x).trans
      (mul_le_mul_of_nonneg_left
        (majorant_radius_mono L.Rc (max L.Rc NB.Rc) L.Rc_nonneg (le_max_left _ _) 0 n) L.C₀_nonneg))
    (fun n t x ↦ (L.frameDerivative_bound n t x).trans
      (mul_le_mul_of_nonneg_left
        (majorant_radius_mono L.Rc (max L.Rc NB.Rc) L.Rc_nonneg (le_max_left _ _) 0 n) L.C₁_nonneg))
    (fun n t x ↦ (NB.inverse_bound n t x).trans
      (mul_le_mul_of_nonneg_left
        (majorant_radius_mono NB.Rc (max L.Rc NB.Rc) NB.Rc_nonneg (le_max_right _ _) 0 n)
            NB.C_nonneg))

end Euler.TransversePacketProvider.SourceBudget
