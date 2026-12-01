/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.ColumnEnclosures
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import NavierStokes.Nonuniqueness.Exact.BallRule.PanelRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `BallEnclosures` from the pair enclosures of the rule over the nodes

## Motivation

For every block `g < 5` and every pair `a ≤ b < 30` of its entries, the rule over the `2048`
nodes of the ball family encloses the integral over the ball `Ω` of radius `32` of
`⟨X_a, X_b⟩`, for the fields `X_k = blockField columnTableField g k`, by the value of the pair
read from the outputs of the node kernel. The error of the rule depends on the pair through
the values of the two diagonal pairs. The bound (4.78) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) asks for `OddMatrix.BallEnclosures r₁₂ r_Ω`. Which statements
about the values of the pairs are left between the two?

## The idea

Write `G g a b` for the value of the pair `(a, b)` of the block `g`. The error of the rule is
monotone in the two diagonal values. The entries `a < 25` of a block are the columns `X_a`,
which are small, and the entries from `25` on are fields `Q ψ̄_i`, which are not. So take a
bound `V_c` of the diagonal values of the columns and a bound `V_q` of all diagonal values.
The error of the rule is then one number for each of three kinds of pairs: `ε_c` for two
columns, `ε_q` for a column and a field `Q ψ̄_i`, and `ε_qq` for the diagonal pair of a field
`Q ψ̄_i`:

`|∫_Ω ⟨X_a, X_b⟩ - G g a b| ≤ ε_c`, `ε_q` or `ε_qq`.

The diagonal pairs then give `∫_Ω |X_j|² ≤ V_c + ε_c` for the columns and
`∫_Ω |Q ψ̄_i|² ≤ V_q + ε_qq`, so numbers `s_c`, `s_q ≥ 0` with `V_c + ε_c ≤ s_c²` and
`V_q + ε_qq ≤ s_q²` bound the norms on the ball of the columns and of the fields `Q ψ̄_i`. The
column `j < 25` is an entry of every block, and `Q ψ̄_i` is the entry `25 + i mod 5` of the
block `⌊i / 5⌋`. With `|‖v_raw‖⁻¹ - 1| ≤ ρ ≤ 1/2`, the reduction
`ballEnclosures_of_blockField_enclosures` gives `BallEnclosures r₁₂ r_Ω` when, at the stored
centres,

* `|ν_i⁻¹| (ε_q + 2 |μ_j| ρ s_q) + |ν_i⁻¹ G(⌊i / 5⌋, j, 25 + i mod 5) - c^BR_ij| ≤ r₁₂` for all
  `i`, `j < 25`;
* `ε_c + 2 ρ (|μ_j| + |μ_i|) s_c + 4 ρ² |μ_i| |μ_j| + |G(0, i, j) - c^R_ij| ≤ r_Ω` for
  `i ≤ j < 25`.

## Main results

All for one example, the ball family of the November data.

* `ballGramValue`: the value `G g a b` of a pair of a block, a real number read from the
  outputs of the node kernel at the `2048` nodes.
* `ballEnclosures_of_pair_enclosures_of_bounds` (all errors `δ`, `Z`, `R ≥ 0`, `η` of the
  rule, all bounds `V_c`, `V_q`, `ε_c`, `ε_q`, `ε_qq`, `s_c`, `s_q`, `ρ ≤ 1/2` and all radii):
  `BallEnclosures r₁₂ r_Ω` from the pair enclosures of the rule, the two bounds of the
  diagonal values and the two comparisons with the centres.

## Relations

`ballEnclosures_of_blockField_enclosures` (`ExactCert/OddBall/ColumnEnclosures.lean`) is the
reduction; `BallRule.panelGramValue`, `panelGramError` and `panelGramError_mono`
(`Exact/BallRule/PanelRule.lean`) are the value and the error of a pair, and
`BallRule.abs_integral_ball_sub_panelGramValue_le` states the pair enclosure of the first
hypothesis for an integrand with a radial function. `ballBlockOut` (`NodeFacts.lean`) and
`panelScale` (`PanelSums.lean`) are the outputs and the scales of the panels. The values are
slots of the totals of the blocks (`BallRule.panelGramValue_eq_totalSlot_div`,
`signedSlot_total_eq` of `TotalSums.lean`).

## What stays open

The pair enclosures, the bounds of the diagonal values, the bound `ρ` and the two comparisons
with the centres are hypotheses. No number is evaluated here.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddBall

open MeasureTheory
open NavierStokes.Nonuniqueness.Exact.BallRule (panelGramValue panelGramError
  panelGramError_mono)
open NavierStokes.Nonuniqueness.Exact.OddMatrix (BallEnclosures centerBR centerR)
open NavierStokes.Nonuniqueness.Exact.November (multiplier rawNorm oddEigenTable)
open scoped Real RealInnerProductSpace

/-- **The value of the pair `(a, b)` of the block `g` of the ball family**: the value
`BallRule.panelGramValue` of the pair of `30` fields from the outputs `ballBlockOut g` of the
node kernel at the nodes of the rule with `64` panels and the scales `panelScale` of the
panels. For `a ≤ b < 30` the rule over the nodes compares it with the integral over the ball of
radius `32` of `⟨X_a, X_b⟩`, `X_k = blockField columnTableField g k`. -/
def ballGramValue (g a b : ℕ) : ℝ := panelGramValue panelScale 64 30 (ballBlockOut g) a b

/-- **`BallEnclosures` from the pair enclosures of the rule over the nodes, with two bounds of
the diagonal values.** Let `Ω` be the ball of radius `32`,
`X_k = blockField columnTableField g k` the fields of the entries of the block `g` and
`G g a b = ballGramValue g a b`. Suppose that

* for every block `g < 5` and all `a ≤ b < 30`, `∫_Ω ⟨X_a, X_b⟩` is within
  `panelGramError δ Z R R (G g a a) (G g b b) + 2π η` of `G g a b`, with one set of numbers
  `δ`, `Z`, `R ≥ 0`, `η`;
* `G g a a ≤ Vc` for the columns `a < 25` and `G g a a ≤ Vq` for all entries `a < 30` of
  every block;
* the error `panelGramError δ Z R R · · + 2π η` is at most `εc` at `(Vc, Vc)`, at most `εq` at
  `(Vc, Vq)` and at most `εqq` at `(Vq, Vq)`;
* `‖v_raw‖⁻¹` is within `ρ ≤ 1/2` of `1`;
* `sc`, `sq ≥ 0` satisfy `Vc + εc ≤ sc²` and `Vq + εqq ≤ sq²`;
* `|ν_i⁻¹| (εq + 2 |μ_j| ρ sq) + |ν_i⁻¹ G(⌊i / 5⌋, j, 25 + i mod 5) - c|` is at most `r₁₂`
  for all `i`, `j < 25`, with `c = centerBR i j / 2^30`;
* `εc + (2 ρ (|μ_j| + |μ_i|) sc + 4 ρ² |μ_i| |μ_j|) + |G(0, i, j) - c|` is at most `rΩ` for
  `i ≤ j < 25`, with `c = centerR i j / 2^30`.

Then `BallEnclosures r₁₂ rΩ` holds. The error of a pair is monotone in the diagonal values,
so a pair of two columns is within `εc` of its value, a pair of a column and a field `Q ψ̄_i`
within `εq`, and the diagonal pair of a field `Q ψ̄_i` within `εqq`. The diagonal pairs give
`∫_Ω |X_j|² ≤ Vc + εc ≤ sc²` and `∫_Ω |Q ψ̄_i|² ≤ Vq + εqq ≤ sq²`, and
`ballEnclosures_of_blockField_enclosures` applies with the block `0` for the pairs of two
columns and the block `⌊i / 5⌋` for `Q ψ̄_i`. -/
theorem ballEnclosures_of_pair_enclosures_of_bounds
    {δ Z R η Vc Vq εc εq εqq ρ sc sq r₁₂ rΩ : ℝ} (hR : 0 ≤ R)
    (hpair : ∀ g < 5, ∀ a b, a ≤ b → b < 30 →
      |(∫ y in Metric.ball (0 : ℝ^3) 32,
          ⟪blockField columnTableField g a y, blockField columnTableField g b y⟫) -
        ballGramValue g a b| ≤
        panelGramError δ Z R R (ballGramValue g a a) (ballGramValue g b b) + 2 * π * η)
    (hVc : ∀ g < 5, ∀ a < 25, ballGramValue g a a ≤ Vc)
    (hVq : ∀ g < 5, ∀ a < 30, ballGramValue g a a ≤ Vq)
    (hεc : panelGramError δ Z R R Vc Vc + 2 * π * η ≤ εc)
    (hεq : panelGramError δ Z R R Vc Vq + 2 * π * η ≤ εq)
    (hεqq : panelGramError δ Z R R Vq Vq + 2 * π * η ≤ εqq)
    (hρ : |rawNorm⁻¹ - 1| ≤ ρ) (hρ2 : ρ ≤ 1 / 2)
    (hsc0 : 0 ≤ sc) (hsc : Vc + εc ≤ sc ^ 2) (hsq0 : 0 ≤ sq) (hsq : Vq + εqq ≤ sq ^ 2)
    (h₁₂ : ∀ i j : Fin 25,
      |(oddEigenTable.eigenvalue i)⁻¹| * (εq + 2 * |multiplier j| * ρ * sq) +
        |(oddEigenTable.eigenvalue i)⁻¹ * ballGramValue ((i : ℕ) / 5) j (25 + (i : ℕ) % 5) -
          (centerBR i j : ℝ) / 2 ^ 30| ≤ r₁₂)
    (hΩ : ∀ i j : Fin 25, i ≤ j →
      εc + (2 * ρ * (|multiplier j| + |multiplier i|) * sc +
          4 * ρ ^ 2 * |multiplier i| * |multiplier j|) +
        |ballGramValue 0 i j - (centerR i j : ℝ) / 2 ^ 30| ≤ rΩ) :
    BallEnclosures r₁₂ rΩ := by
  -- a pair with bounds of its two diagonal values
  have key : ∀ Va Vb e : ℝ, panelGramError δ Z R R Va Vb + 2 * π * η ≤ e →
      ∀ g < 5, ∀ a b, a ≤ b → b < 30 → ballGramValue g a a ≤ Va → ballGramValue g b b ≤ Vb →
      |(∫ y in Metric.ball (0 : ℝ^3) 32,
          ⟪blockField columnTableField g a y, blockField columnTableField g b y⟫) -
        ballGramValue g a b| ≤ e := fun Va Vb e he g hg a b hab hb ha' hb' ↦
    (hpair g hg a b hab hb).trans ((add_le_add (panelGramError_mono le_rfl le_rfl hR le_rfl hR
      le_rfl ha' hb') le_rfl).trans he)
  -- the diagonal integrals of the columns and of all entries
  have hdiagc : ∀ g < 5, ∀ a < 25,
      ∫ y in Metric.ball (0 : ℝ^3) 32,
        ⟪blockField columnTableField g a y, blockField columnTableField g a y⟫ ≤ Vc + εc := by
    intro g hg a ha
    have h1 := (abs_le.mp (key Vc Vc εc hεc g hg a a le_rfl (ha.trans (by norm_num))
      (hVc g hg a ha) (hVc g hg a ha))).2
    have h2 := hVc g hg a ha
    linarith
  have hdiagq : ∀ g < 5, ∀ a < 30,
      ∫ y in Metric.ball (0 : ℝ^3) 32,
        ⟪blockField columnTableField g a y, blockField columnTableField g a y⟫ ≤ Vq + εqq := by
    intro g hg a ha
    have h1 := (abs_le.mp (key Vq Vq εqq hεqq g hg a a le_rfl ha (hVq g hg a ha)
      (hVq g hg a ha))).2
    have h2 := hVq g hg a ha
    linarith
  have h05 : (0 : ℕ) < 5 := by norm_num
  -- the condition on `rΩ` in the form of the reduction
  have hΩ' : ∀ i j : Fin 25, i ≤ j →
      εc + (2 * ρ * (|multiplier j| * sc + |multiplier i| * sc) +
          4 * ρ ^ 2 * |multiplier i| * |multiplier j|) +
        |ballGramValue 0 i j - (centerR i j : ℝ) / 2 ^ 30| ≤ rΩ := by
    intro i j hij
    have e : 2 * ρ * (|multiplier j| * sc + |multiplier i| * sc) =
        2 * ρ * (|multiplier j| + |multiplier i|) * sc := by ring
    rw [e]
    exact hΩ i j hij
  -- the entries of the blocks
  have hi5 : ∀ i : Fin 25, (i : ℕ) / 5 < 5 := fun i ↦ by
    have h := i.isLt
    omega
  have hi30 : ∀ i : Fin 25, 25 + (i : ℕ) % 5 < 30 := fun i ↦ by omega
  have hj30 : ∀ j : Fin 25, (j : ℕ) < 30 := fun j ↦ j.isLt.trans (by norm_num)
  have hjle : ∀ i j : Fin 25, (j : ℕ) ≤ 25 + (i : ℕ) % 5 := fun i j ↦ by
    have h := j.isLt
    omega
  exact ballEnclosures_of_blockField_enclosures (a := fun _ ↦ sq) (x := fun _ ↦ sc)
    (cA := fun i j ↦ ballGramValue ((i : ℕ) / 5) j (25 + (i : ℕ) % 5)) (eA := fun _ _ ↦ εq)
    (cX := fun i j ↦ ballGramValue 0 i j) (eX := fun _ _ ↦ εc) 0 hρ hρ2
    (fun _ ↦ hsq0) (fun _ ↦ hsc0)
    (fun i ↦ (hdiagq _ (hi5 i) _ (hi30 i)).trans hsq)
    (fun j ↦ (hdiagc 0 h05 j j.isLt).trans hsc)
    (fun i j ↦ key Vc Vq εq hεq _ (hi5 i) j _ (hjle i j) (hi30 i) (hVc _ (hi5 i) j j.isLt)
      (hVq _ (hi5 i) _ (hi30 i)))
    (fun i j hij ↦ key Vc Vc εc hεc 0 h05 i j (Fin.le_def.mp hij) (hj30 j)
      (hVc 0 h05 i i.isLt) (hVc 0 h05 j j.isLt)) h₁₂ hΩ'

end NavierStokes.Nonuniqueness.Exact.OddBall
