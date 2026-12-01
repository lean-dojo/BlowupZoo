/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Pressure.Scalar.PressureGrade
public import Euler.Packets.Initialized.Profiles.Basic

/-!
# Pressure budgets of the initialized recursion

The joined solver has the angular budget and the terminal primary has the grade one angular bound,
so the initialized recursion has mean and angular pressure budgets at every grade.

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
  (D : Data U) (hTime : M.T = D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)
  (P : InitializedPacketBudget M hTime τ hτ hτT B δ ξ α)

/-- The initialized recursion has a pressure budget at every grade. -/
theorem initializedPressureBudget_exists (p : ℕ) :
    Nonempty (PressureBudget period M.T M.T_pos.le D.m₀
      (initializedProfiles M D τ hτ hτT B δ hδ ξ hs α p) P.scales P.joined.R p) :=
  sourcePressureBudget_exists M hTime _ _ P.joined.radius_bounds.1
    (P.joined.gradeBudget P.normal P.guards) P.mean P.mean_guards P.coefficients
    P.coefficientRadius_le P.termCost_le P.scales α P.alpha_pos P.growth
    (initializedPrimary_budget M D hTime τ hτ hτT B δ hδ ξ hs α P)
    (fun _ G F c hc p hp hF ↦
      P.joined.angular_grade_bound P.normal P.guards G F c hc p hp hF)
    (P.primary.angular_grade_bound P.normal _ P.primary_guards _ α P.alpha_pos
      (scaled_initialData_bound (L := P.joined) δ hδ P.delta_le_one ξ hs α P.alpha_pos
        P.wordRadius_le))
    p

end Euler.PacketTerminalDatum
