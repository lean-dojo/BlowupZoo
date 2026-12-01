/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Initialized.Radius.Basic

/-!
# The common radius of the initialized packet

The common radius of the initialized packet is the maximum of the common radius of
the source budgets and the grade radius. The joined, normal, mean and primary budgets are
enlarged to this radius, and `initializedRadius_guards` shows that they meet all their grade
guards there.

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

open Euler.PacketCylinderField Euler.PacketProfileRecursion Euler.ParameterWordGevrey

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Euler.TransversePacketProvider.Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {M : Euler.MeanPacketProvider.Data} {Rm Tc : ℝ} {O : Operators}
  {C : CoefficientData period Tc O}
  (LM : Euler.MeanPacketProvider.Budget M 6 Rm)
  (L : Euler.TransversePacketJoin.Budget D τ hτ hτT (Fin 4) 6)
  (NB : Euler.TransversePacketJoin.NormalBudget D 6 L.R)
  (BC : CoefficientBudget C) (δ : ℝ) (ξ : U)

/-- The primary budget enlarged to the word radius of `δ`. -/
abbrev primaryRadiusBudget :=
    Euler.TransversePacketPrimary.enlargeForPrimary L (wordRadius (Fin 4) δ)

/-- The normal budget at the primary radius. -/
abbrev primaryRadiusNormal := NB.enlargeRadius (primaryRadiusBudget L δ).R
  (Euler.TransversePacketPrimary.le_requiredRadius L _)

/-- The primary grade budget at the primary radius. -/
abbrev primaryRadiusPrimary := Euler.TransversePacketPrimary.budget_enlargeForPrimary L
    (wordRadius (Fin 4) δ)

/-- The common radius of the initialized packet. -/
@[expose] def initializedRadius : ℝ :=
  max
      (Euler.PacketCommonRadius.commonRadius LM (primaryRadiusBudget L δ)
        (primaryRadiusNormal L NB δ) BC)
    ((primaryRadiusPrimary L δ).gradeRadius (P := period) (primaryRadiusNormal L NB δ)
      (wordCost (Fin 4) 6 δ*‖ξ‖))

include NB BC ξ in
/-- The primary radius is at most the common radius. -/
theorem primary_le_initializedRadius :
    (primaryRadiusBudget L δ).R ≤ initializedRadius LM L NB BC δ ξ :=
  (Euler.PacketCommonRadius.commonRadius_bounds LM (primaryRadiusBudget L δ)
    (primaryRadiusNormal L NB δ) BC).2.1.trans (le_max_left _ _)

include L NB BC δ ξ in
/-- The mean radius is at most the common radius. -/
theorem mean_le_initializedRadius : Rm ≤ initializedRadius LM L NB BC δ ξ :=
  (Euler.PacketCommonRadius.commonRadius_bounds LM (primaryRadiusBudget L δ)
    (primaryRadiusNormal L NB δ) BC).1.trans (le_max_left _ _)

/-- The joined budget at the common radius. -/
@[expose] def initializedJoinedBudget : Euler.TransversePacketJoin.Budget D τ hτ hτT (Fin 4) 6 :=
  (primaryRadiusBudget L δ).enlargeRadius (initializedRadius LM L NB BC δ ξ)
    (primary_le_initializedRadius LM L NB BC δ ξ)

/-- The primary budget at the common radius. -/
theorem budget_initializedJoinedBudget : Euler.TransversePacketPrimary.Budget
    (initializedJoinedBudget LM L NB BC δ ξ) :=
  (primaryRadiusPrimary L δ).enlargeRadius (initializedRadius LM L NB BC δ ξ)
    (primary_le_initializedRadius LM L NB BC δ ξ)

/-- The normal budget at the common radius. -/
@[expose] def initializedNormalBudget : Euler.TransversePacketJoin.NormalBudget D 6
    (initializedRadius LM L NB BC δ ξ) :=
  (primaryRadiusNormal L NB δ).enlargeRadius (initializedRadius LM L NB BC δ ξ)
    (primary_le_initializedRadius LM L NB BC δ ξ)

/-- The mean budget at the common radius. -/
def initializedMeanBudget : Euler.MeanPacketProvider.Budget M 6
    (initializedRadius LM L NB BC δ ξ) :=
  LM.enlargeRadius (initializedRadius LM L NB BC δ ξ) (mean_le_initializedRadius LM L NB BC δ ξ)

/-- The joined budget has the common radius. -/
@[simp] theorem initializedJoinedBudget_radius :
    (initializedJoinedBudget LM L NB BC δ ξ).R=initializedRadius LM L NB BC δ ξ := by rfl

/-- Enlargement keeps the time profile of the joined budget. -/
@[simp] theorem initializedJoinedBudget_profile :
    (initializedJoinedBudget LM L NB BC δ ξ).fullProfile=L.fullProfile := by rfl

/-- At the common radius the joined, mean and primary budgets meet their grade guards, and the
radius dominates the word radius of `δ`, the term cost and the Sobolev coefficient radius. -/
theorem initializedRadius_guards :
    Euler.TransversePacketJoin.Budget.GradeGuards (P := period)
      (initializedJoinedBudget LM L NB BC δ ξ) (initializedNormalBudget LM L NB BC δ ξ) ∧
    Euler.MeanPacketProvider.Budget.GradeGuards (initializedMeanBudget LM L NB BC δ ξ) ∧
    Euler.TransversePacketPrimary.Budget.GradeGuards (P := period)
      (budget_initializedJoinedBudget LM L NB BC δ ξ) (initializedNormalBudget LM L NB BC δ ξ)
      (wordCost (Fin 4) 6 δ*‖ξ‖) ∧
    wordRadius (Fin 4) δ ≤ initializedRadius LM L NB BC δ ξ ∧
    BC.termCost ≤ initializedRadius LM L NB BC δ ξ ∧
    sobolevCoefficientRadius (Fin 4) BC.Rc ≤ initializedRadius LM L NB BC δ ξ := by
  have hc := Euler.PacketCommonRadius.commonRadius_guards LM (primaryRadiusBudget L δ)
    (primaryRadiusNormal L NB δ) BC (initializedRadius LM L NB BC δ ξ) (le_max_left _ _)
  have hp := (primaryRadiusPrimary L δ).gradeRadius_guards (primaryRadiusNormal L NB δ)
    (wordCost (Fin 4) 6 δ*‖ξ‖) (mul_nonneg (wordCost_nonneg 6 δ) (norm_nonneg ξ))
    (initializedRadius LM L NB BC δ ξ) (le_max_right _ _)
  obtain ⟨hm, hl, wm, wl, hcost, hrc⟩ := hc
  obtain ⟨_, wp⟩ := hp
  exact ⟨wl, wm, wp, (Euler.TransversePacketPrimary.extra_le_requiredRadius L _).trans
    (primary_le_initializedRadius LM L NB BC δ ξ), hcost, hrc⟩

end Euler.PacketTerminalDatum
