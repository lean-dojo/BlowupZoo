/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.FamilyRule
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.BlockRadial
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.ColumnEnclosures

/-!
# The rule over the nodes for the columns of the November data

## Motivation

The bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the integrals over the
ball of radius `32` of the pairings of the fields of the blocks of the ball family: the 25 raw
residual columns with the stored eigenfunction and the fields `Q ψ̄_i`. The rule over the nodes
(`FamilyRule.lean`) is stated for any table fields `T` with three kinds of hypotheses: the
checks of the nodes, the frame components of the table parts at the nodes, and the radial
function of the pairing with the bounds of its derivatives. What is left of them for the
columns of the November data?

## The idea

For `T = columnTableField` the frame components at a node are the residual table minus the
multiplier times the weighted velocity table (`ColumnEnclosures.lean`), the four radial inputs
hold with no hypothesis, and the bounds of the derivatives of the orders `64` and `1` are
`blockRadialBound S a b` at any frequency budgets `S` of the tables of the columns
(`BlockRadial.lean`). So the enclosure of the integral of a pair holds from the checks of the
nodes, the budgets and one inequality for the remainder of the rule.

## Main results

* `abs_integral_ball_inner_blockField_columnTableField_sub_le` (one example, the November
  data; every block `g < 5` and every pair of entries `a ≤ b < 30`; the checks of the `2048`
  nodes and the budgets `S` of the tables are hypotheses): the integral over the ball of the
  pairing of the entries `a`, `b` of the block is within
  `panelGramError δ Z √(nodeRhoSqBound a) √(nodeRhoSqBound b) G_aa G_bb + 2π η` of
  `G_ab = panelGramValue panelScale 64 30 (ballBlockOut g) a b`, for every `η` that bounds the
  remainder `panelRemainder 64 (blockRadialBound S a b 64) (blockRadialBound S a b 1)`.

## Relations

`abs_integral_ball_inner_blockField_sub_panelGramValue_le` (`FamilyRule.lean`);
`isInvariantUnderAxisRotation_inner_blockField`, `integrableOn_inner_blockField`,
`contDiff_blockRadialFun`, `sq_mul_integral_inner_blockField_eq`,
`abs_iteratedDeriv_blockRadialFun_le`, `abs_deriv_blockRadialFun_le`, `blockRadialBound`
(`BlockRadial.lean`); `isTableField_columnTableField` (`Exact/OddBall/Columns.lean`);
`inner_frame_columnTableField_point_eq_mul_sub` (`ColumnEnclosures.lean`); `gramNodeU_pos`
(`NodeEnclosure.lean`), `Ball.gramNode_spec`. The conclusion has the form that
`ballEnclosures_of_blockField_enclosures` (`ColumnEnclosures.lean`) takes for every pair.

## What stays open

The checks of the nodes are a hypothesis here: the node family proves them. No number is
evaluated: the budgets are in `ColumnBudgets.lean`, the remainder in `RemainderBound.lean`,
the errors in `RuleNumbers.lean`, and the values of the pairs are slots of the totals.
-/

@[expose] public section

open MeasureTheory Real
open PDE.Analysis PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Exact.BallRule
open scoped RealInnerProductSpace ContDiff

namespace NavierStokes.Nonuniqueness.Exact.OddBall

-- the unifier compares the frame identity of the columns with the hypothesis of the rule,
-- whose terms hold the stored tables of the November data
set_option maxRecDepth 16384 in
/-- **The integral over the ball of a pair of fields of a block of the columns, from the rule
over the `2048` nodes.** Let every node of the rule with `64` panels have passed its six
checks, and let `S c i` be a frequency budget of the table `columnTableTrig c i` of the column
`c` at every angle. For a block `g < 5`, entries `a ≤ b < 30` and `η` with
`panelRemainder 64 (blockRadialBound S a b 64) (blockRadialBound S a b 1) ≤ η`:

`|∫_{B(0,32)} ⟨X_a, X_b⟩ - G_ab| ≤
  panelGramError δ Z √(nodeRhoSqBound a) √(nodeRhoSqBound b) G_aa G_bb + 2π η`,

with `X_k = blockField columnTableField g k`,
`G = panelGramValue panelScale 64 30 (ballBlockOut g)`,
`δ = 32 (64 · 4^8) (6 · 4² + sectorQRE 4) / 2^65` and `Z = sectorQRE 4 (scaledWeightBound + 1)`.
It is the rule of `FamilyRule.lean` at the columns: the frame components of the table parts
and the radial inputs are theorems there. -/
theorem abs_integral_ball_inner_blockField_columnTableField_sub_le
    (hchecks : ∀ p < 64, ∀ i < 32, ∃ out, NodeChecks p i out)
    {S : Fin 25 → Fin 3 → Polynomial ℝ}
    (hS : ∀ c i θ, HasFrequencyBudget (fun β ↦ (columnTableTrig c i).eval β θ) (S c i))
    {g : ℕ} (hg : g < 5) {a b : ℕ} (hab : a ≤ b) (hb : b < 30) {η : ℝ}
    (hη : panelRemainder 64 (blockRadialBound S a b 64) (blockRadialBound S a b 1) ≤ η) :
    |(∫ x in Metric.ball (0 : ℝ^3) 32,
          ⟪blockField columnTableField g a x, blockField columnTableField g b x⟫) -
        panelGramValue panelScale 64 30 (ballBlockOut g) a b| ≤
      panelGramError (32 * (64 * 4 ^ 8) * (6 * 4 ^ 2 + sectorQRE 4) / 2 ^ 65)
          (sectorQRE 4 * (scaledWeightBound + 1)) (√(nodeRhoSqBound a))
          (√(nodeRhoSqBound b)) (panelGramValue panelScale 64 30 (ballBlockOut g) a a)
          (panelGramValue panelScale 64 30 (ballBlockOut g) b b) + 2 * π * η := by
  exact abs_integral_ball_inner_blockField_sub_panelGramValue_le hchecks
    (fun p hp i hi c k θ hθ ↦ inner_frame_columnTableField_point_eq_mul_sub
      (gramNodeU_pos hi p) (gramNode_spec hp ⟨i, hi⟩).2.1 c k hθ)
    hg hab hb
    (isInvariantUnderAxisRotation_inner_blockField isTableField_columnTableField g a b)
    (integrableOn_inner_blockField isTableField_columnTableField g a b)
    (contDiff_blockRadialFun columnTableTrig g a b)
    (fun _ hr ↦ sq_mul_integral_inner_blockField_eq isTableField_columnTableField g a b hr)
    (fun x hx ↦ abs_iteratedDeriv_blockRadialFun_le hS g a b le_rfl hx)
    (fun x hx ↦ abs_deriv_blockRadialFun_le hS g a b hx) hη

end NavierStokes.Nonuniqueness.Exact.OddBall
