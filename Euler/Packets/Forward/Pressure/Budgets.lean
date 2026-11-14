/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Forward.ForcedBounds
import Euler.Packets.Terminal.Envelope

import Euler.Analysis.Cutoffs.Spatial
import Euler.Packets.Forward.Pressure.ScalarGrade
public import Euler.Packets.Forward.Initialized.Profiles.Basic

/-!
# Pressure budgets of the forward recursion

The forward solver has the angular budget and the zero-history primary has the grade one angular
bound, so the zero-history recursion has a pressure budget at every grade.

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
  Euler.ParameterWordGevrey Euler.LpCylinderTranslation Euler.CylinderSobolev Euler.Gevrey

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T)
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)
  (P : ForwardPacketBudget M hTime δ ξ α)

/-- The zero-history recursion has a pressure budget at every grade. -/
theorem forwardInitializedPressureBudget_exists (p : ℕ) :
    Nonempty (PressureBudget period M.T M.T_pos.le D.m₀
      (forwardInitializedProfiles M D δ hδ ξ hs α p) P.scales P.forward.R p) := by
  have hYb (n : ℕ) : block standardDirection 6
      (fun a ↦ translate period a ((initialData D δ hδ (α • ξ) hs).value :
        CylinderL2 period U)) n 0 ≤ (α*(wordCost (Fin 4) 6 δ*‖ξ‖))*majorant P.forward.R 0 n := by
    have hh := initialData_common_radius D δ hδ (α • ξ) hs standardDirection
      (fun i ↦ by cases i using Fin.cases <;> simp [Prod.norm_def]) 6 P.delta_le_one
      P.forward.R P.wordRadius_le n
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos P.alpha_pos, mul_assoc, mul_left_comm,
      mul_comm] using hh
  exact sourcePressureBudget_exists M hTime _ _ P.forward.radius_one
    (P.forward.forward_gradeBudget P.normal P.guards) P.mean P.mean_guards P.coefficients
    P.coefficientRadius_le P.termCost_le P.scales α P.alpha_pos P.growth
    (forwardInitialized_primary_budget M D hTime δ hδ ξ hs α P)
    (fun _ G F c hc p hp hF ↦
      (P.forward.forced_scalar_and_angular_grade_bound P.normal P.guards G F c hc p hp hF).2)
    (P.forward.primary_scalar_and_angular_grade_bound P.normal _ P.primary_guards _ α P.alpha_pos
      hYb).2 p

end Euler.PacketTerminalDatum
