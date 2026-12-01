/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.BallRule.PanelRule
public import NavierStokes.Nonuniqueness.Exact.OddBall.Columns
public import Upstream.SymLean.Continuum.Quadrature.Gaussian.HermiteRuleWeightSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weights of the rule on the ball times the squares of the weights of the tables

## Motivation

A field known through tables at the scale `22` has, on the meridian of the node of radius `r`,
frame components `W = cos² β / sin β` times its tables, `β = arctan (r / 22)`. The weight `W`
is about `22 / r` near the origin, so the errors of the table rows of such a field grow there
like `1 / r`. The rule over the ball asks for the sum over the nodes of the squares of these
errors with the weights `ω` of the rule. Is `∑ ω W²` bounded, and by what?

## The idea

The weight of the rule at a node is `(32 / P / 2) wᵢ r²`, with the weight `wᵢ` of the 32-node
rule, and `r W = 22 cos β` exactly. So `ω W² = (32 / P / 2) wᵢ (22 cos β)² ≤ (32 / P / 2) · 484 wᵢ`:
the factor `r²` of the volume element cancels the growth of `W²`. The weights `wᵢ` add up to
`2`, because the rule integrates the constant `1` over `[-1, 1]` exactly, and there are `P`
panels: the sum is at most `484 · 32`.

## Main results

* `sum_radialRule_weight` (one example, level 8's rule): the 32 value weights add up to `2`.
  It is the case of the staged `HermiteRule.sum_weight`, which holds for every rule with exact
  moments.
* `panelNode_mul_cos_sq_div_sin_ballBeta` (all `P`, panels `p < P`, nodes `i`): `r W = 22 cos β`.
* `panelRuleWeight_mul_sq_cos_sq_div_sin_ballBeta_le` (the same scope):
  `ω W² ≤ (32 / P / 2) · 484 wᵢ`.
* `sum_panelRuleWeight_mul_sq_cos_sq_div_sin_ballBeta_le` (all `P > 0`): `∑ ω W² ≤ 484 · 32`.

## Relations

`panelRuleWeight`, `panelNode_eq_of_lt`, `panelNode_mem_Ioo_of_lt`
(`Exact/BallRule/PanelRule.lean`);
level 8's `radialRule`, `radialRule_valid`, `radialRule_weight_pos` (`Ball/RadialRule.lean`) and
`ballBeta` (`Determinant/OddBallRowsSpec.lean`); `OddBall.arctan_node_div_eq_ballBeta`
(`Exact/OddBall/Columns.lean`); PDEAtlas's staged `mul_cos_sq_div_sin_arctan`
(`Upstream/PDEAtlas/CoordinateSystems/Spherical/TableFieldMeridian.lean`); SymLean's staged
`HermiteRule.sum_weight`
(`Upstream/SymLean/Continuum/Quadrature/Gaussian/HermiteRuleWeightSum.lean`). The users are the
sum of the squares of the errors of the column of the table of the residual of the solve
(`ExactCert/AuxSolve/BallNodeErrors.lean`) and the same sum for the 25 columns of the ball
family of the odd residual columns (`ExactCert/OddBall/FamilyRule.lean`).

## What stays open

Nothing here. A weight other than `cos² β / sin β`, the weight of a field known through tables
at another scale, is not treated.
-/

@[expose] public noncomputable section

open Real Finset
open PDE.CoordinateSystems.Spherical (mul_cos_sq_div_sin_arctan)
open NavierStokes.Nonuniqueness.Ball (radialRule radialRule_valid radialRule_weight_pos
  gramNodeU gramNodeV)
open NavierStokes.Nonuniqueness.Determinant (ballBeta)
open NavierStokes.Nonuniqueness.Exact.OddBall (arctan_node_div_eq_ballBeta)

namespace NavierStokes.Nonuniqueness.Exact.BallRule

/-- **The value weights of the 32-node rule add up to `2`**: the rule integrates the constant
`1` over `[-1, 1]` exactly, and the slope weights multiply the derivative of the constant. It
is `HermiteRule.sum_weight` at level 8's rule, whose moments below the degree `64` are exact
(`radialRule_valid`). -/
theorem sum_radialRule_weight : ∑ i, (radialRule.weight i : ℝ) = 2 :=
  radialRule.sum_weight (by norm_num) radialRule_valid.1

/-- **The radius of a node times the weight of its tables.** At the node `i` of the panel
`p < P` of the rule with `P` panels, of radius `r = 32 u / v`, the product
`r · cos² β / sin β` is `22 cos β` for `β = ballBeta u v`: the compactified radius is
`arctan (r / 22)`. -/
theorem panelNode_mul_cos_sq_div_sin_ballBeta {P p : ℕ} (hp : p < P) (i : Fin 32) :
    radialRule.panelNode 0 32 P p i *
        (cos (ballBeta (gramNodeU p i) (gramNodeV P i)) ^ 2 /
          sin (ballBeta (gramNodeU p i) (gramNodeV P i))) =
      22 * cos (ballBeta (gramNodeU p i) (gramNodeV P i)) := by
  have e : arctan (radialRule.panelNode 0 32 P p i / 22) =
      ballBeta (gramNodeU p i) (gramNodeV P i) := by
    rw [panelNode_eq_of_lt hp i]
    exact arctan_node_div_eq_ballBeta _ _
  have h := mul_cos_sq_div_sin_arctan (κ := 22) (by norm_num) (panelNode_mem_Ioo_of_lt hp i).1
  rw [e] at h
  exact h

/-- **The weight of the rule times the square of the weight of the tables at a node** is at
most `(32 / P / 2) · 484 wᵢ`, for the weight `wᵢ` of the 32-node rule: the weight of the rule
is `(32 / P / 2) wᵢ r²`, and `r · cos² β / sin β = 22 cos β` is at most `22` in absolute
value. -/
theorem panelRuleWeight_mul_sq_cos_sq_div_sin_ballBeta_le {P p : ℕ} (hp : p < P) (i : Fin 32) :
    panelRuleWeight P p i *
        (cos (ballBeta (gramNodeU p i) (gramNodeV P i)) ^ 2 /
          sin (ballBeta (gramNodeU p i) (gramNodeV P i))) ^ 2 ≤
      32 / (P : ℝ) / 2 * 484 * (radialRule.weight i : ℝ) := by
  have hw : (0 : ℝ) ≤ radialRule.weight i := by exact_mod_cast (radialRule_weight_pos i).le
  have hc := cos_sq_le_one (ballBeta (gramNodeU p i) (gramNodeV P i))
  have h := panelNode_mul_cos_sq_div_sin_ballBeta hp i
  have hsq : radialRule.panelNode 0 32 P p i ^ 2 *
      (cos (ballBeta (gramNodeU p i) (gramNodeV P i)) ^ 2 /
        sin (ballBeta (gramNodeU p i) (gramNodeV P i))) ^ 2 ≤ 484 := by
    rw [← mul_pow, h, mul_pow]
    linarith
  unfold panelRuleWeight
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hsq (mul_nonneg (by positivity) hw)).trans
    (le_of_eq (mul_right_comm _ _ _))

/-- **The sum over the nodes of the weight of the rule times the square of the weight of the
tables is at most `484 · 32`**, for the rule with `P > 0` panels: each term is at most
`(32 / P / 2) · 484 wᵢ`, the weights `wᵢ` add up to `2`, and there are `P` panels. -/
theorem sum_panelRuleWeight_mul_sq_cos_sq_div_sin_ballBeta_le {P : ℕ} (hP : 0 < P) :
    ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i *
        (cos (ballBeta (gramNodeU p i) (gramNodeV P i)) ^ 2 /
          sin (ballBeta (gramNodeU p i) (gramNodeV P i))) ^ 2 ≤
      484 * 32 := by
  have hP' : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hsum : ∑ i : Fin 32, 32 / (P : ℝ) / 2 * 484 * (radialRule.weight i : ℝ) =
      32 / (P : ℝ) / 2 * 484 * 2 := by
    rw [← mul_sum, sum_radialRule_weight]
  have e : (P : ℝ) * (32 / (P : ℝ) / 2 * 484 * 2) = (P : ℝ) * (16 / (P : ℝ)) * 968 := by
    ring
  calc ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i *
        (cos (ballBeta (gramNodeU p i) (gramNodeV P i)) ^ 2 /
          sin (ballBeta (gramNodeU p i) (gramNodeV P i))) ^ 2
      ≤ ∑ _p ∈ range P, ∑ i : Fin 32, 32 / (P : ℝ) / 2 * 484 * (radialRule.weight i : ℝ) :=
        sum_le_sum fun p hp ↦ sum_le_sum fun i _ ↦
          panelRuleWeight_mul_sq_cos_sq_div_sin_ballBeta_le (mem_range.mp hp) i
    _ = 484 * 32 := by
        rw [hsum, sum_const, card_range, nsmul_eq_mul, e, mul_div_cancel₀ _ hP']
        norm_num

end NavierStokes.Nonuniqueness.Exact.BallRule
