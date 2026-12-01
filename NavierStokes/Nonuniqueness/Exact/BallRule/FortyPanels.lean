/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.BallRule.PanelRule
public import NavierStokes.Nonuniqueness.Exact.Forcing.BallPairRule
public import NavierStokes.Nonuniqueness.Exact.Forcing.GramNodeWeights
public import NavierStokes.Nonuniqueness.Exact.Forcing.GramTableRule
public import NavierStokes.Nonuniqueness.Exact.Forcing.RuleTotals
public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.GramAssembly
public import NavierStokes.Nonuniqueness.Ball.QGram.TableRule
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallRule
public import NavierStokes.Nonuniqueness.Determinant.OddBallRule
public import NavierStokes.Nonuniqueness.Determinant.VelBallRule
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rule on the ball with `40` panels as a case of the rule for any number of panels

## Motivation

Level 8 and `Exact/Forcing/` state the steps of the radial rule on the ball of radius `32` for
`40` panels, each with its own proof: the integer weights and the nodes, the sum of the weights
of the rule, the slots of a total, the value and the error of a pair of fields and the rule
for an axisymmetric integrand, which level 8 states once more for each of three integrands of
its own. These statements serve the Gram enclosures of level 8 and the certificates of
(4.77) and (4.84) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43).
`Exact/BallRule/PanelRule.lean` states the same steps for any number `P` of panels and a scale
of every panel. Are the statements for `40` panels cases of the general ones?

## The idea

Yes, and Lean checks it. At `P = 40` and the scale `1` the objects of the general rule are the
objects of level 8. `PanelRule.lean` proves this for the integer weights, the slot sums and the
values. Five equations here do it for the remainder of the rule, the weights of the rule, the
sum of a panel, the total and the error of a pair. Two inequalities carry level 8's kernel
check of the sum of the `1280` integer weights into the notation of the general rule. With
these each statement for `40` panels follows from the general statement in a few lines. For an
integrand of level 8 the general rule takes the six facts that level 8 proves about it and the
number that bounds its remainder. Each link is an `example` whose type is read from the
old theorem (`type_of% @a`), so that no statement is copied by hand.

The statements for `40` panels write the remainder of the rule out, with the real number `40`
where the definition `panelRemainder` has the cast of the natural number `40`. The two agree by
`Nat.cast_ofNat`, and the same step turns `32 / P / 2` into `32 / 40 / 2`. The rule with one
rounding term and one error `ρ` of the rows is the general statement with two equal constant
errors. There `∑ ω ρ² ≤ (ρ √S)²` for the bound `S = 10923 + 1280 / 2 ^ 65` of the sum of the
weights `ω`, the rounding of the weights is `32 · 40 · T / 2 ^ 65 = 1280 T / 2 ^ 65`, and the
general error at `Z = RE S`, `Ra = Rb = ρ √S` is `Forcing.tabGramErrorOf`.

## Main results

All for one example, the rule with `40` panels of level 8.

* `panelRemainder_forty`, `panelRuleWeight_forty`, `panelPairSum_forty`,
  `panelPairTotal_forty`, `tabGramErrorOf_eq_panelGramError`: the remainder, the weight of the
  rule, the sum of a panel, the total and the error of a pair at `P = 40` and the scale `1`
  are the expressions of the statements for `40` panels.
* `sum_scaledNodeWeight_forty_le`, `sum_panelRuleWeight_forty_le`: the integer weights add up
  to at most `10923 · 2 ^ 64`, and the weights of the rule to at most `10923 + 1280 / 2 ^ 65`.
* Twenty-four `example`s, each a statement for `40` panels from the general one. Seven for the
  weights and the nodes: level 8's `abs_gramNodeWeight_sub_le`, `panelNode_eq`,
  `tabWeight_nonneg` and `sum_tabWeight_le`, `FiniteRank.panelNode_mem_Ioo`,
  `Forcing.abs_gramRuleWeight_sub_gramNodeWeight_le` and
  `Expansion.gramAngularPairing_panelNode_eq`.
* Eight for the totals and the values: level 8's `gramTotal_slot` and `abs_gramPairSum_le`,
  `Forcing.totalSlot_eq_tabPairSum`, `Forcing.totalSlot_eq_tabPairSum_of_panels`,
  `Forcing.sum_gramNodeWeight_mul_slotValue`, `Forcing.sum_gramNodeWeight_mul_tabPairValue`,
  `Forcing.sum_gramNodeWeight_mul_tabPairValue_of_totalSlot` and
  `Forcing.tabGramValue_eq_of_pi_sum_eq_zero`.
* Four for the error of a pair: `Forcing.tabGramError_mono`, `Forcing.le_tabGramError`,
  `Forcing.le_tabGramErrorOf` and `Forcing.tabGramError_le_of_sq_le`.
* Two for the rule: `Forcing.abs_integral_ball_sub_rule_le` and
  `Forcing.abs_integral_ball_sub_tabGramValue_le_of_radial_of_bound`.
* Three for the rule for an integrand of level 8: `FiniteRank.abs_integral_ball_evenTable_sub_le`
  (the energy of `q_a - P_a`), `Determinant.abs_integral_ball_oddTable_sub_le` (the energy of
  `q_a - T_a`) and `Determinant.abs_integral_ball_velCross_sub_le` (the cross integral
  `⟪q_a, F_b⟫`).

## Relations

The general statements are `abs_panelNodeWeight_sub_le`,
`abs_panelNodeWeight_sub_panelRuleWeight_le`, `panelRuleWeight_nonneg`, `panelNode_eq_of_lt`,
`panelNode_mem_Ioo_of_lt`, `sum_range_panelRuleWeight_le`, `abs_panelSlotSum_le_mul`,
`totalSlot_eq_panelSlotSum`, `totalSlot_eq_panelSlotSum_of_panels`,
`sum_scaledNodeWeight_mul_slotValue`, `sum_panelNodeWeight_mul_tabPairValue`,
`panelGramValue_eq_of_totalSlot`, `panelGramValue_eq_of_pi_sum_eq_zero`, `le_panelGramError`,
`panelGramError_mono`, `panelGramError_le_of_sqrt_le`, `abs_integral_ball_sub_panelRule_le` and
`abs_integral_ball_sub_panelGramValue_le_of_const`, with the links `panelNodeWeight_forty`,
`scaledNodeWeight_one`, `panelRuleWeight_eq_gramRuleWeight`, `panelSlotSum_forty`,
`panelGramValue_forty` (`Exact/BallRule/PanelRule.lean`) and the programs `panelPairSum`,
`panelPairTotal` (`Exact/BallRule/PanelRulePrograms.lean`). `sum_range_panelRuleWeight_le` is
the case of all panels of `sum_panelRuleWeight_le`. The statements for `40` panels are of
`Exact/Forcing/BallPairRule.lean`, `GramTableRule.lean`, `GramNodeWeights.lean` and
`RuleTotals.lean`, of level 8's `Ball/QGram/GramNodes.lean`, `GramAssembly.lean` and
`TableRule.lean`, and of `Profile/FiniteRank/IntermediateBallRule.lean`,
`Determinant/OddBallRule.lean` and `Determinant/VelBallRule.lean`. The four links of the
error of a pair go through `tabGramErrorOf_eq_panelGramError`, three of them after
`Forcing.tabGramError_eq_tabGramErrorOf` (`BallPairRule.lean`). The sum of the integer weights
is level 8's kernel check `sum_gramNodeWeight_le` (`GramAssembly.lean`). The link of the angular
pairing at a node uses `Expansion.gramAngularPairing_node_eq` (`Exact/Forcing/GramIntegral.lean`).
The three links of the rule for an integrand of level 8 take from level 8 the six facts of the
integrand (the invariance, the integrability, the radial function, its smoothness and its two
derivative bounds: `Profile/FiniteRank/IntermediateBallEnergy.lean`,
`IntermediateBallRemainder.lean`, `Determinant/OddBallEnergy.lean`, `OddBallRemainder.lean`,
`VelBallRule.lean`) and the number that bounds its remainder (`evenTable_remainder_le`,
`oddTable_remainder_le`, `velCross_remainder_le`), which is a bound of `panelRemainder 40` by
`panelRemainder_forty`.
`Forcing.abs_integral_ball_sub_tabGramValue_le_of_radial`, the bound `T = 2 ^ 24` of the pair
values, follows in `BallPairRule.lean` from the statement that is linked here. No module
imports this one; the axiom script `scripts/PrintAxiomsExactSolve.lean` does.

## What stays open

The list is complete for eight modules: `Ball/QGram/TableRule.lean`,
`Exact/Forcing/BallPairRule.lean`, `GramTableRule.lean`, `GramNodeWeights.lean`,
`GramRemainder.lean`, `Profile/FiniteRank/IntermediateBallRule.lean`,
`Determinant/OddBallRule.lean` and `Determinant/VelBallRule.lean`. Every statement of these
about the rule with `40` panels is linked above, named in Relations or named here. Other
modules are not surveyed.

Three statements are cases of a general statement and have no link:

* `Forcing.sum_abs_weight_const_mul` (`GramTableRule.lean`), a common factor of the node errors
  comes out of their weighted sum, holds for every `P` by `Finset.mul_sum`. `PanelRule.lean`
  has no statement of that form.
* `Forcing.sum_gramNodeWeight_add_le` (`GramNodeWeights.lean`) bounds the sum of the integer
  weights over `2 ^ 64`, each increased by `2⁻⁶⁵`. For `P` panels this is the middle step of
  the proof of `sum_panelRuleWeight_mul_scale_le_of_forall_mem` and not a statement.
* `Forcing.GramBudgets.abs_integral_ball_sub_tabGramValue_le` (`GramTableRule.lean`) is the
  statement of `abs_integral_ball_sub_panelGramValue_le_of_const` for the Gram integrand of an
  expansion with budgets. Its link needs the invariance, the integrability, the radial function
  and the smoothness of that integrand next to the derivative bounds
  `GramBudgets.abs_iteratedDeriv_le` (`GramRemainder.lean`), and is not short.

The others are not cases:

* Level 8's `tab_errSum_le` is stated for the rule values of level 8's node values `tabY`, and
  the error of a node has two free constants `c`, `d ≥ 0` where
  `sum_panelRuleWeight_mul_crossError_le` has `√6 ρ` and `6 ρ²` for one error `ρ`. For
  `d < c²` it does not follow from the general statement. Its four users take `c = √6 ρ` and
  `d = 6 ρ²`.
* Statements for the rule values of the node values `slotY` and `tabY`: level 8's
  `slot_value_sub_le`, `tab_value_sub_le`, `eight_pi_sq_mul_value` and
  `sum_tabWeight_mul_sqrt_le` (`TableRule.lean`),
  `Forcing.abs_integral_ball_sub_tabRule_le_of_radial`, `abs_slotValue_rule_sub_le` and
  `abs_rule_sub_tabGramValue_le_of_bound` (`BallPairRule.lean`),
  `Forcing.abs_rule_sub_tabGramValue_le` and
  `Forcing.GramBudgets.abs_integral_ball_sub_tabRule_le` (`GramTableRule.lean`). The general
  module adds over the nodes with the weights of the rule and has no statement in that form.
* Inequalities between real numbers, a step of that kind multiplied by `4π`:
  `Forcing.abs_eight_pi_sq_mul_sub_le_of_bound` (`BallPairRule.lean`) and
  `Forcing.abs_eight_pi_sq_mul_sub_le` (`GramTableRule.lean`), its case with the number
  `1280 · 2 ^ 24`. `Forcing.abs_sq_mul_sub_four_pi_mul_le` and
  `Forcing.abs_sub_eight_pi_sq_mul_le` (`GramTableRule.lean`) are of the same kind and have no
  number of panels in them. The general module uses the first.
* `Forcing.tabGramError_eq_tabGramErrorOf` (`BallPairRule.lean`) is the equation by definition
  of the two error functions for `40` panels, which three links of the error use.
* `Forcing.GramBudgets.abs_integral_ball_sub_gramNodeWeight_le` and
  `Forcing.GramBudgets.abs_integral_ball_sub_gramNodeWeight_le_of_uniform`
  (`GramNodeWeights.lean`) are about the Gram integrand of an expansion with budgets and level
  8's integer weights. They are the case `P = 40` of
  `GramBudgets.abs_integral_ball_sub_weighted_le` (`GramRemainder.lean`), which is stated for
  any `P` and is not a statement of `Exact/BallRule/`.
* Numbers and kernel checks of the rule with `40` panels are inputs of the general statements:
  level 8's `gramNodeWeight_le`, `sum_gramNodeWeight_le`, `gramNodeU_bounds` (facts about its
  `1280` nodes), `FiniteRank.radialRule_node_strict` (the `32` nodes), the remainder numbers
  `FiniteRank.evenTable_remainder_le`, `Determinant.oddTable_remainder_le` and
  `Determinant.velCross_remainder_le` of the three integrands, and
  `Forcing.gramBudgets_ofMarch_published` (`GramRemainder.lean`), the budgets of one expansion
  with the remainder constant for `40` panels. The other statements of `GramRemainder.lean`
  are for any number of panels.

The modules for `40` panels are built and are not edited. They keep their own proofs until the
assembly replaces these by the terms of the `example`s.
-/

public section

open Finset CAS.Numerics
open NavierStokes.Nonuniqueness.Ball (gramNodeWeight pairsWide tabPairSum tabWeight
  sum_gramNodeWeight_le)

namespace NavierStokes.Nonuniqueness.Exact.BallRule

/-! ### The objects of the general rule at `40` panels -/

/-- **The remainder of the rule at `40` panels.** For all real `B`, `D`, the number
`panelRemainder 40 B D` is the expression
`40 ((32 / 40 / 2)² D · 10⁻²⁹ + (32 / 40 / 2)⁶⁵ (B / 64!) · 17 · 10⁻²⁰)` that the statements for
`40` panels write out in their hypothesis on the remainder constant. The definition has the
cast of the natural number `40` where that expression has the real number `40`, and the two
are equal by `Nat.cast_ofNat`. -/
theorem panelRemainder_forty (B D : ℝ) :
    panelRemainder 40 B D =
      40 * ((32 / 40 / 2 : ℝ) ^ 2 * D * (1 / 10 ^ 29) +
        (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) * (B / ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) := by
  unfold panelRemainder
  simp only [Nat.cast_ofNat]

/-- **Level 8's weight of the rule is the case of `40` panels**: for every `x : ℕ × Fin 32`,
`panelRuleWeight 40 x.1 x.2` is `tabWeight x`, the number `(32 / 40 / 2) wᵢ r²` at node
`i = x.2` of panel `p = x.1`. The two definitions differ by the cast of `40`, which
`Nat.cast_ofNat` removes. -/
theorem panelRuleWeight_forty (x : ℕ × Fin 32) : panelRuleWeight 40 x.1 x.2 = tabWeight x := by
  unfold panelRuleWeight tabWeight
  simp only [Nat.cast_ofNat]

/-- **The sum of a panel at `40` panels and the scale `1`** is the sum of the wide pair rows of
the `32` nodes of the panel with level 8's weights: for all `n`, `out`, `p`,
`panelPairSum (fun _ ↦ 1) 40 n out p = ∑ᵢ gramNodeWeight p i · pairsWide n (out p i)`. The
scaled weight is `panelNodeWeight 40 p i` by `scaledNodeWeight_one`, and this is
`gramNodeWeight p i` by `panelNodeWeight_forty`. -/
theorem panelPairSum_forty (n : ℕ) (out : ℕ → ℕ → ℕ) (p : ℕ) :
    panelPairSum (fun _ ↦ 1) 40 n out p =
      ∑ i ∈ range 32, (gramNodeWeight p i : ℤ) * pairsWide n (out p i) := by
  unfold panelPairSum
  simp only [scaledNodeWeight_one, panelNodeWeight_forty]

/-- **The total at `40` panels and the scale `1`** is the sum over the `1280` nodes of the wide
pair rows with level 8's weights, for all `n` and `out`. This is the sum in the hypothesis of
`Forcing.totalSlot_eq_tabPairSum` and of level 8's `gramTotal_slot`. It follows panel by panel
from `panelPairSum_forty`. -/
theorem panelPairTotal_forty (n : ℕ) (out : ℕ → ℕ → ℕ) :
    panelPairTotal (fun _ ↦ 1) 40 n out =
      ∑ p ∈ range 40, ∑ i ∈ range 32, (gramNodeWeight p i : ℤ) * pairsWide n (out p i) := by
  unfold panelPairTotal
  exact sum_congr rfl fun p _ ↦ panelPairSum_forty n out p

/-- **The integer weights of the rule with `40` panels add up to at most `10923 · 2 ^ 64`**, in
the form of the hypothesis of `totalSlot_eq_panelSlotSum` at the scale `1`. It is level 8's
kernel check `sum_gramNodeWeight_le`, read through `scaledNodeWeight_one` and
`panelNodeWeight_forty`. -/
theorem sum_scaledNodeWeight_forty_le :
    ∑ p ∈ range 40, ∑ i ∈ range 32, scaledNodeWeight (fun _ ↦ 1) 40 p i ≤ 10923 * 2 ^ 64 := by
  simp only [scaledNodeWeight_one, panelNodeWeight_forty]
  exact sum_gramNodeWeight_le

/-- **The weights of the rule with `40` panels add up to at most `10923 + 1280 / 2 ^ 65`.** It
is the case `P = 40`, `N = 10923 · 2 ^ 64` of `sum_range_panelRuleWeight_le`, with level 8's
kernel check `sum_gramNodeWeight_le` of the integer weights and `32 · 40 = 1280`. -/
theorem sum_panelRuleWeight_forty_le :
    ∑ p ∈ range 40, ∑ i : Fin 32, panelRuleWeight 40 p i ≤ 10923 + 1280 / 2 ^ 65 := by
  have hN : ∑ p ∈ range 40, ∑ i ∈ range 32, panelNodeWeight 40 p i ≤ 10923 * 2 ^ 64 := by
    simp only [panelNodeWeight_forty]
    exact sum_gramNodeWeight_le
  exact (sum_range_panelRuleWeight_le hN).trans (le_of_eq (by norm_num))

/-- **The error of a pair for `40` panels is the general error of a pair.** For all real `δ`,
`RE`, `ρ`, `Va`, `Vb`, the number `Forcing.tabGramErrorOf δ RE ρ Va Vb` is
`panelGramError δ (RE S) (ρ √S) (ρ √S) Va Vb` with `S = 10923 + 1280 / 2 ^ 65`: one rounding
term `RE` at all nodes and one error `ρ` of both fields. The two expressions differ by
`√S · √S = S`. -/
theorem tabGramErrorOf_eq_panelGramError (δ RE ρ Va Vb : ℝ) :
    Forcing.tabGramErrorOf δ RE ρ Va Vb =
      panelGramError δ (RE * (10923 + 1280 / 2 ^ 65)) (ρ * √(10923 + 1280 / 2 ^ 65))
        (ρ * √(10923 + 1280 / 2 ^ 65)) Va Vb := by
  have h : √(10923 + 1280 / 2 ^ 65 : ℝ) * √(10923 + 1280 / 2 ^ 65) = 10923 + 1280 / 2 ^ 65 :=
    Real.mul_self_sqrt (by positivity)
  unfold Forcing.tabGramErrorOf panelGramError
  linear_combination (-(6 * ρ ^ 2)) * h

/-! ### The weights and the nodes -/

/-- Level 8's `abs_gramNodeWeight_sub_le`, the integer weight of a node against the weight of
the rule, is the case `P = 40` of `abs_panelNodeWeight_sub_le`. -/
example : type_of% @NavierStokes.Nonuniqueness.Ball.abs_gramNodeWeight_sub_le := by
  intro p i hi
  have h := abs_panelNodeWeight_sub_le (P := 40) (by norm_num) p i hi
  simpa only [panelNodeWeight_forty, Nat.cast_ofNat] using h

/-- Level 8's `panelNode_eq`, a node as a quotient of natural numbers, is the case `P = 40` of
`panelNode_eq_of_lt`. -/
example : type_of% @NavierStokes.Nonuniqueness.Ball.panelNode_eq := by
  intro p hp i
  exact panelNode_eq_of_lt hp i

/-- `FiniteRank.panelNode_mem_Ioo`, the nodes lie inside `(0, 32)`, is the case `P = 40` of
`panelNode_mem_Ioo_of_lt`. -/
example : type_of% @NavierStokes.Nonuniqueness.FiniteRank.panelNode_mem_Ioo := by
  intro p hp i
  exact panelNode_mem_Ioo_of_lt hp i

/-- Level 8's `sum_tabWeight_le` is `sum_panelRuleWeight_forty_le`, the case `P = 40` of
`sum_range_panelRuleWeight_le`, with the sum over the nodes written over the product set
`range 40 ×ˢ univ` and the weights written as `tabWeight` (`panelRuleWeight_forty`). -/
example : type_of% @NavierStokes.Nonuniqueness.Ball.sum_tabWeight_le := by
  have e : ∑ x ∈ range 40 ×ˢ (univ : Finset (Fin 32)), tabWeight x =
      ∑ x ∈ range 40 ×ˢ (univ : Finset (Fin 32)), panelRuleWeight 40 x.1 x.2 :=
    sum_congr rfl fun x _ ↦ (panelRuleWeight_forty x).symm
  exact (e.trans (Finset.sum_product' (range 40) univ fun p i ↦ panelRuleWeight 40 p i)).trans_le
    sum_panelRuleWeight_forty_le

/-- Level 8's `tabWeight_nonneg`, the weights of the rule are not negative, is the case
`P = 40` of `panelRuleWeight_nonneg`, with the weight written as `tabWeight`
(`panelRuleWeight_forty`). -/
example : type_of% @NavierStokes.Nonuniqueness.Ball.tabWeight_nonneg := by
  intro x
  exact (panelRuleWeight_nonneg 40 x.1 x.2).trans_eq (panelRuleWeight_forty x)

/-- `Forcing.abs_gramRuleWeight_sub_gramNodeWeight_le`, the weight of the rule against the
integer weight of a node, is the case `P = 40` of
`abs_panelNodeWeight_sub_panelRuleWeight_le`. The weight of the rule is
`Forcing.gramRuleWeight` by `panelRuleWeight_eq_gramRuleWeight`, and the integer weight is
level 8's by `panelNodeWeight_forty`. -/
example : type_of% @Forcing.abs_gramRuleWeight_sub_gramNodeWeight_le := by
  intro p hp i
  have h := abs_panelNodeWeight_sub_panelRuleWeight_le hp i
  rw [panelNodeWeight_forty, panelRuleWeight_eq_gramRuleWeight, abs_sub_comm] at h
  exact h

/-- `Expansion.gramAngularPairing_panelNode_eq`, the angular pairing of an expansion at a node
of the rule with `40` panels, is `Expansion.gramAngularPairing_node_eq`, the statement at a
radius `32 u / v`, at the node as a quotient of natural numbers, which is the case `P = 40` of
`panelNode_eq_of_lt`. -/
example : type_of% @Expansion.gramAngularPairing_panelNode_eq := by
  intro M L Q p hp i c d
  rw [panelNode_eq_of_lt hp i]
  exact Q.gramAngularPairing_node_eq c d

/-! ### The slots of a total and the value of a pair -/

/-- Level 8's `gramTotal_slot`, the slots of a total, is the case `P = 40`, scale `1`,
`S = 10923` of `totalSlot_eq_panelSlotSum`. The total is `panelPairTotal (fun _ ↦ 1) 40 n out`
by `panelPairTotal_forty`, and the weighted sum of a slot is `tabPairSum` written out
(`panelSlotSum_forty`). -/
example : type_of% @NavierStokes.Nonuniqueness.Ball.gramTotal_slot := by
  intro n hn out total h j hj
  have hT : (total : ℤ) = panelPairTotal (fun _ ↦ 1) 40 n out + zBias 256 n := by
    rw [panelPairTotal_forty]
    exact h
  have hslot := (totalSlot_eq_panelSlotSum (c := fun _ ↦ 1) (P := 40) (S := 10923) hn
    sum_scaledNodeWeight_forty_le (by norm_num) out hT hj).trans (panelSlotSum_forty out j)
  unfold tabPairSum at hslot
  exact hslot

/-- Level 8's `abs_gramPairSum_le`, the bound `2 ^ 213` of a weighted sum of a slot, is the case
`P = 40`, scale `1`, `S = 10923` of `abs_panelSlotSum_le_mul`: `10923 · 2 ^ 191 ≤ 2 ^ 213`. The
weighted sum is `tabPairSum` written out (`panelSlotSum_forty`). -/
example : type_of% @NavierStokes.Nonuniqueness.Ball.abs_gramPairSum_le := by
  intro out j
  have h := abs_panelSlotSum_le_mul (c := fun _ ↦ 1) (P := 40) (S := 10923)
    sum_scaledNodeWeight_forty_le out j
  rw [panelSlotSum_forty] at h
  unfold tabPairSum at h
  exact h.trans (by norm_num)

/-- `Forcing.totalSlot_eq_tabPairSum` is the case `P = 40`, scale `1`, `S = 10923` of
`totalSlot_eq_panelSlotSum`. The total is `panelPairTotal (fun _ ↦ 1) 40 n out` by
`panelPairTotal_forty`, and the weighted sum of a slot is `tabPairSum` by
`panelSlotSum_forty`. -/
example : type_of% @Forcing.totalSlot_eq_tabPairSum := by
  intro n hn out T hT k hk
  have hT' : (T : ℤ) = panelPairTotal (fun _ ↦ 1) 40 n out + zBias 256 n := by
    rw [panelPairTotal_forty]
    exact hT
  exact (totalSlot_eq_panelSlotSum (c := fun _ ↦ 1) (P := 40) (S := 10923) hn
    sum_scaledNodeWeight_forty_le (by norm_num) out hT' hk).trans (panelSlotSum_forty out k)

/-- `Forcing.totalSlot_eq_tabPairSum_of_panels` is the case `P = 40`, scale `1`, `S = 10923` of
`totalSlot_eq_panelSlotSum_of_panels`. The sum of a panel is
`panelPairSum (fun _ ↦ 1) 40 n out p` by `panelPairSum_forty`. -/
example : type_of% @Forcing.totalSlot_eq_tabPairSum_of_panels := by
  intro n hn out panel hpanel T hT k hk
  exact (totalSlot_eq_panelSlotSum_of_panels (c := fun _ ↦ 1) (P := 40) (S := 10923) hn
    sum_scaledNodeWeight_forty_le (by norm_num) out panel
    (fun p hp ↦ (hpanel p hp).trans (panelPairSum_forty n out p).symm) hT hk).trans
    (panelSlotSum_forty out k)

/-- `Forcing.sum_gramNodeWeight_mul_slotValue` is the case `P = 40` with the scale `1` of
`sum_scaledNodeWeight_mul_slotValue`, read through the links of the weights and of the slot
sums. -/
example : type_of% @Forcing.sum_gramNodeWeight_mul_slotValue := by
  intro out k
  have h := sum_scaledNodeWeight_mul_slotValue (fun _ ↦ 1) 40 out k
  simp only [scaledNodeWeight_one, panelNodeWeight_forty, panelSlotSum_forty] at h
  exact h

/-- `Forcing.sum_gramNodeWeight_mul_tabPairValue` is the case `P = 40` of
`sum_panelNodeWeight_mul_tabPairValue`. The value `panelGramValue (fun _ ↦ 1) 40 m out a b` is
`(R + (π / 2) S / 2 ^ 8) / 2 ^ 168` for the sums `R`, `S` of the two slots of the pair, with the
division carried out. -/
example : type_of% @Forcing.sum_gramNodeWeight_mul_tabPairValue := by
  intro m out a b
  have h := sum_panelNodeWeight_mul_tabPairValue 40 m out a b
  unfold panelGramValue at h
  simp only [panelNodeWeight_forty, panelSlotSum_forty] at h
  exact h.trans (by ring)

/-- `Forcing.sum_gramNodeWeight_mul_tabPairValue_of_totalSlot`, the value of a pair read from
the slots of a total, is the case `P = 40`, scale `1`, of `panelGramValue_eq_of_totalSlot` after
`sum_panelNodeWeight_mul_tabPairValue`. The slots of the total are the slot sums of the general
rule by `panelSlotSum_forty`, and the division is carried out as in the link of
`Forcing.sum_gramNodeWeight_mul_tabPairValue`. -/
example : type_of% @Forcing.sum_gramNodeWeight_mul_tabPairValue_of_totalSlot := by
  intro m n hmn out T hslot a b hab hb
  have h1 := sum_panelNodeWeight_mul_tabPairValue 40 m out a b
  have h2 := panelGramValue_eq_of_totalSlot (c := fun _ ↦ 1) (P := 40) (out := out) (T := T) hmn
    (fun k hk ↦ (hslot k hk).trans (panelSlotSum_forty out k).symm) hab hb
  simp only [panelNodeWeight_forty] at h1
  exact (h1.trans h2).trans (by ring)

/-- `Forcing.tabGramValue_eq_of_pi_sum_eq_zero`, the value of a pair whose second slot sums to
`0`, is the case `P = 40` with the scale `1` of `panelGramValue_eq_of_pi_sum_eq_zero`: the
value and the two slot sums are those of level 8 by `panelGramValue_forty` and
`panelSlotSum_forty`. -/
example : type_of% @Forcing.tabGramValue_eq_of_pi_sum_eq_zero := by
  intro n out a b h
  have h2 := panelGramValue_eq_of_pi_sum_eq_zero (c := fun _ ↦ 1) (P := 40) (n := n) (a := a)
    (b := b) ((panelSlotSum_forty out _).trans h)
  rw [panelGramValue_forty, panelSlotSum_forty] at h2
  exact h2

/-! ### The error of a pair -/

/-- `Forcing.tabGramError_mono`, the error of a pair for `40` panels is monotone, is the case
`Z = RE S`, `Ra = Rb = ρ √S` with `S = 10923 + 1280 / 2 ^ 65` of `panelGramError_mono`, after
`Forcing.tabGramError_eq_tabGramErrorOf` and `tabGramErrorOf_eq_panelGramError` on both
sides. -/
example : type_of% @Forcing.tabGramError_mono := by
  intro RE RE' ρ ρ' Va Va' Vb Vb' hRE hρ0 hρ ha hb
  have hS0 : (0 : ℝ) ≤ 10923 + 1280 / 2 ^ 65 := by positivity
  have hR0 : 0 ≤ ρ * √(10923 + 1280 / 2 ^ 65) := mul_nonneg hρ0 (Real.sqrt_nonneg _)
  have hR : ρ * √(10923 + 1280 / 2 ^ 65) ≤ ρ' * √(10923 + 1280 / 2 ^ 65) :=
    mul_le_mul_of_nonneg_right hρ (Real.sqrt_nonneg _)
  rw [Forcing.tabGramError_eq_tabGramErrorOf, Forcing.tabGramError_eq_tabGramErrorOf,
    tabGramErrorOf_eq_panelGramError, tabGramErrorOf_eq_panelGramError]
  exact panelGramError_mono le_rfl (mul_le_mul_of_nonneg_right hRE hS0) hR0 hR hR0 hR ha hb

/-- `Forcing.le_tabGramError`, a bound by the error of a pair for `40` panels, is the case
`δ = 1280 · 2 ^ 24 / 2 ^ 65`, `Z = RE S`, `Ra = Rb = ρ √S` of `le_panelGramError`, after the
same two equations. The two left sides differ by `√S · √S = S`. -/
example : type_of% @Forcing.le_tabGramError := by
  intro RE ρ Va Vb xa xb hρ ha hb
  have hS : √(10923 + 1280 / 2 ^ 65 : ℝ) * √(10923 + 1280 / 2 ^ 65) = 10923 + 1280 / 2 ^ 65 :=
    Real.mul_self_sqrt (by positivity)
  have hR : 0 ≤ ρ * √(10923 + 1280 / 2 ^ 65) := mul_nonneg hρ (Real.sqrt_nonneg _)
  have h := le_panelGramError (Z := RE * (10923 + 1280 / 2 ^ 65))
    (le_refl (1280 * 2 ^ 24 / 2 ^ 65 : ℝ)) le_rfl hR le_rfl hR le_rfl ha hb
  rw [Forcing.tabGramError_eq_tabGramErrorOf, tabGramErrorOf_eq_panelGramError]
  refine le_trans (le_of_eq ?_) h
  linear_combination (-(6 * ρ ^ 2)) * hS

/-- `Forcing.le_tabGramErrorOf`, the same bound with a free rounding `δ` of the weights, is the
case `Z = RE S`, `Ra = Rb = ρ √S` of `le_panelGramError`, after
`tabGramErrorOf_eq_panelGramError`. The two left sides differ by `√S · √S = S`. -/
example : type_of% @Forcing.le_tabGramErrorOf := by
  intro δ RE ρ Va Vb xa xb hρ ha hb
  have hS : √(10923 + 1280 / 2 ^ 65 : ℝ) * √(10923 + 1280 / 2 ^ 65) = 10923 + 1280 / 2 ^ 65 :=
    Real.mul_self_sqrt (by positivity)
  have hR : 0 ≤ ρ * √(10923 + 1280 / 2 ^ 65) := mul_nonneg hρ (Real.sqrt_nonneg _)
  have h := le_panelGramError (Z := RE * (10923 + 1280 / 2 ^ 65)) (le_refl δ) le_rfl hR le_rfl hR
    le_rfl ha hb
  rw [tabGramErrorOf_eq_panelGramError]
  refine le_trans (le_of_eq ?_) h
  linear_combination (-(6 * ρ ^ 2)) * hS

/-- `Forcing.tabGramError_le_of_sq_le`, the bound of the error of a pair without square roots,
is the case `sa = sb = s` of `panelGramError_le_of_sqrt_le` with `√S ≤ 105`: the general bound
has `5 ρ √S s` where the statement for `40` panels has `525 ρ s`. -/
example : type_of% @Forcing.tabGramError_le_of_sq_le := by
  intro RE ρ Va Vb s hρ hs ha hb
  have hS : √(10923 + 1280 / 2 ^ 65 : ℝ) * √(10923 + 1280 / 2 ^ 65) = 10923 + 1280 / 2 ^ 65 :=
    Real.mul_self_sqrt (by positivity)
  have hS105 : √(10923 + 1280 / 2 ^ 65 : ℝ) ≤ 105 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hR : 0 ≤ ρ * √(10923 + 1280 / 2 ^ 65) := mul_nonneg hρ (Real.sqrt_nonneg _)
  have h := panelGramError_le_of_sqrt_le (Z := RE * (10923 + 1280 / 2 ^ 65)) hR hR
    ((Real.sqrt_le_left hs).mpr ha) ((Real.sqrt_le_left hs).mpr hb)
  have hprod : ρ * √(10923 + 1280 / 2 ^ 65) * s ≤ ρ * 105 * s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS105 hρ) hs
  rw [Forcing.tabGramError_eq_tabGramErrorOf, tabGramErrorOf_eq_panelGramError]
  refine h.trans ?_
  linear_combination 5 * hprod + 6 * ρ ^ 2 * hS

/-! ### The rule for an axisymmetric integrand -/

/-- `Forcing.abs_integral_ball_sub_rule_le`, the rule for an axisymmetric integrand with `40`
panels, is the case `P = 40` of `abs_integral_ball_sub_panelRule_le`. Its hypothesis on the
remainder constant is `panelRemainder 40 B D ≤ c` by `panelRemainder_forty`. -/
example : type_of% @Forcing.abs_integral_ball_sub_rule_le := by
  intro F hrot hF f hf hfF B D c hB hD hc y e hy
  have h := abs_integral_ball_sub_panelRule_le hrot hF hf hfF hB hD (P := 40) (by norm_num)
    ((panelRemainder_forty B D).trans_le hc) y e hy
  simpa only [Nat.cast_ofNat] using h

/-- `Forcing.abs_integral_ball_sub_tabGramValue_le_of_radial_of_bound` is the case `P = 40` of
`abs_integral_ball_sub_panelGramValue_le_of_const` with the two errors equal to the constant
`ρ`, `S = 10923 + 1280 / 2 ^ 65` and `Ra = Rb = ρ √S`. The sums `∑ ω ρ²` are at most `(ρ √S)²`
by `sum_panelRuleWeight_forty_le`, the values are `Forcing.tabGramValue` by
`panelGramValue_forty`, the rounding of the weights is `32 · 40 · T / 2 ^ 65 = 1280 T / 2 ^ 65`,
and the error is `Forcing.tabGramErrorOf` by `tabGramErrorOf_eq_panelGramError`. -/
example :
    type_of% @Forcing.abs_integral_ball_sub_tabGramValue_le_of_radial_of_bound := by
  intro F hrot hF f hf hfF B D c hB hD hc n out a b RE ρ hRE hρ hnode ha hb T hTab hTa hTb
  have hS0 : (0 : ℝ) ≤ 10923 + 1280 / 2 ^ 65 := by positivity
  have hR : 0 ≤ ρ * √(10923 + 1280 / 2 ^ 65) := mul_nonneg hρ (Real.sqrt_nonneg _)
  have hρ2 : ∑ p ∈ range 40, ∑ i : Fin 32, panelRuleWeight 40 p i * ρ ^ 2 ≤
      (ρ * √(10923 + 1280 / 2 ^ 65)) ^ 2 := by
    have e : ∑ p ∈ range 40, ∑ i : Fin 32, panelRuleWeight 40 p i * ρ ^ 2 =
        (∑ p ∈ range 40, ∑ i : Fin 32, panelRuleWeight 40 p i) * ρ ^ 2 := by
      rw [sum_mul]
      exact sum_congr rfl fun p _ ↦ (sum_mul _ _ _).symm
    rw [e, mul_pow ρ, Real.sq_sqrt hS0]
    exact (mul_le_mul_of_nonneg_right sum_panelRuleWeight_forty_le (sq_nonneg ρ)).trans
      (le_of_eq (mul_comm _ _))
  have h := abs_integral_ball_sub_panelGramValue_le_of_const hrot hF hf hfF hB hD (P := 40)
    (by norm_num) ((panelRemainder_forty B D).trans_le hc) n out a b hRE (fun _ _ ↦ ρ)
    (fun _ _ ↦ ρ) hnode ha hb hR hR sum_panelRuleWeight_forty_le hρ2 hρ2 hTab hTa hTb
  have hδ : (32 : ℝ) * ((40 : ℕ) : ℝ) * T / 2 ^ 65 = 1280 * T / 2 ^ 65 := by norm_num
  simp only [panelGramValue_forty] at h
  rw [tabGramErrorOf_eq_panelGramError, ← hδ]
  exact h

/-! ### The rule for three integrands of level 8 -/

section EvenTable

open NavierStokes.Nonuniqueness.FiniteRank (isInvariantUnderAxisRotation_evenTable
  integrableOn_evenTable contDiff_evenTableRadial sq_mul_integral_evenTable_eq
  abs_iteratedDeriv_evenTableRadial_le evenTable_remainder_le)

/-- Level 8's `abs_integral_ball_evenTable_sub_le`, the rule for the energy of `q_a - P_a`, is
the case `P = 40` of `abs_integral_ball_sub_panelRule_le` for that integrand, with the radial
function `evenTableRadial a` and its derivative bounds `23 · 10 ^ 120` and `3 · 10 ^ 15`. The
remainder is `evenTable_remainder_le`, a bound of `panelRemainder 40` at these two numbers by
`panelRemainder_forty`. -/
example : type_of% @NavierStokes.Nonuniqueness.FiniteRank.abs_integral_ball_evenTable_sub_le := by
  intro a y e hy
  have h := abs_integral_ball_sub_panelRule_le (isInvariantUnderAxisRotation_evenTable a)
    (integrableOn_evenTable a 32) (contDiff_evenTableRadial a)
    (fun r hr ↦ sq_mul_integral_evenTable_eq a hr)
    (fun x hx ↦ (abs_iteratedDeriv_evenTableRadial_le a hx).1)
    (fun x hx ↦ (abs_iteratedDeriv_evenTableRadial_le a hx).2) (P := 40) (by norm_num)
    ((panelRemainder_forty _ _).trans_le evenTable_remainder_le) y e
    (fun p hp i ↦ by
      rw [← sq_mul_integral_evenTable_eq a (panelNode_mem_Ioo_of_lt hp i)]
      exact hy p hp i)
  simpa only [Nat.cast_ofNat] using h

end EvenTable

section OddTable

open NavierStokes.Nonuniqueness.Determinant (isInvariantUnderAxisRotation_oddTable
  integrableOn_oddTable contDiff_oddTableRadial sq_mul_integral_oddTable_eq
  abs_iteratedDeriv_oddTableRadial_le oddTable_remainder_le)

/-- Level 8's `abs_integral_ball_oddTable_sub_le`, the rule for the energy of `q_a - T_a` of the
odd fields, is the case `P = 40` of `abs_integral_ball_sub_panelRule_le` for that integrand,
with the radial function `oddTableRadial a` and its derivative bounds `5 · 10 ^ 119` and
`3 · 10 ^ 13`. The remainder is `oddTable_remainder_le`, a bound of `panelRemainder 40` at these
two numbers by `panelRemainder_forty`. -/
example : type_of% @NavierStokes.Nonuniqueness.Determinant.abs_integral_ball_oddTable_sub_le := by
  intro a y e hy
  have h := abs_integral_ball_sub_panelRule_le (isInvariantUnderAxisRotation_oddTable a)
    (integrableOn_oddTable a) (contDiff_oddTableRadial a)
    (fun r hr ↦ sq_mul_integral_oddTable_eq a hr)
    (fun x hx ↦ (abs_iteratedDeriv_oddTableRadial_le a hx).1)
    (fun x hx ↦ (abs_iteratedDeriv_oddTableRadial_le a hx).2) (P := 40) (by norm_num)
    ((panelRemainder_forty _ _).trans_le oddTable_remainder_le) y e
    (fun p hp i ↦ by
      rw [← sq_mul_integral_oddTable_eq a (panelNode_mem_Ioo_of_lt hp i)]
      exact hy p hp i)
  simpa only [Nat.cast_ofNat] using h

end OddTable

section VelCross

open NavierStokes.Nonuniqueness.Ball (eigenvectorNormalization)
open NavierStokes.Nonuniqueness.Determinant (isInvariantUnderAxisRotation_velCross
  integrableOn_velCross contDiff_velCrossRadial sq_mul_integral_velCross_eq
  abs_iteratedDeriv_velCrossRadial_le velCross_remainder_le)

/-- Level 8's `abs_integral_ball_velCross_sub_le`, the rule for the cross integral `⟪q_a, F_b⟫`
of a compensated odd field and a frozen velocity, is the case `P = 40` of
`abs_integral_ball_sub_panelRule_le` for that integrand, with the radial function
`velCrossRadial K a b` and its derivative bounds `3 · 10 ^ 122` and `2 · 10 ^ 12`. The remainder
is `velCross_remainder_le`, a bound of `panelRemainder 40` at these two numbers by
`panelRemainder_forty`. -/
example : type_of% @NavierStokes.Nonuniqueness.Determinant.abs_integral_ball_velCross_sub_le := by
  intro K B hK a b hb y e hy
  have h := abs_integral_ball_sub_panelRule_le (isInvariantUnderAxisRotation_velCross a _)
    (integrableOn_velCross a (F := (-eigenvectorNormalization) • B b))
    (contDiff_velCrossRadial K a b) (fun r hr ↦ sq_mul_integral_velCross_eq hK a hb hr)
    (fun x hx ↦ (abs_iteratedDeriv_velCrossRadial_le hK a hb hx).1)
    (fun x hx ↦ (abs_iteratedDeriv_velCrossRadial_le hK a hb hx).2) (P := 40) (by norm_num)
    ((panelRemainder_forty _ _).trans_le velCross_remainder_le) y e
    (fun p hp i ↦ by
      rw [← sq_mul_integral_velCross_eq hK a hb (panelNode_mem_Ioo_of_lt hp i)]
      exact hy p hp i)
  simpa only [Nat.cast_ofNat] using h

end VelCross

end NavierStokes.Nonuniqueness.Exact.BallRule
