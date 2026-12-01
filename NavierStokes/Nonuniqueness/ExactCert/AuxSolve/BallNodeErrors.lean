/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallBlock
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import NavierStokes.Nonuniqueness.Exact.BallRule.ScaledWeightSum
public import NavierStokes.Nonuniqueness.Exact.BallRule.TableWeightSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The ball family of the residual of the solve: the errors of a node and their sums

## Motivation

The rule over the ball for a pair `(a, b)` of entries of the block of the solve of (4.87) of
Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) takes, from the node theorem of the family
(`solveBallBlock_cs`), the rounding `nodeRoundErr (solveBallShift p)` of a pairing and the
pointwise errors `solveRho … a`, `solveRho … b` of the rows of the two entries at every node,
and asks for three numbers: bounds of `∑ ω RE`, `∑ ω ρ_a²` and `∑ ω ρ_b²` over the `2048`
nodes with the weights `ω` of the rule. How large are the errors of a node, and which closed
numbers bound the three sums for the scales of this family?

## The idea

The rounding of a pairing is `4^s` times a number below `3.4 · 10⁻¹²`. The error of the rows of
an entry without a table (every entry but the column `0`) is `2^s` times a number below
`2.5 · 10⁻¹²`, from the errors of the entry rows and of the rows of the modes. The error of
the rows of the column `0` has the distance of the table of `T⁰` in addition, and this
distance is affine in the weight `cos² β / sin β / 2^s` of the node: the error is at most
`2^s · 3.1 · 10⁻¹¹` plus `7.6 · 10⁻¹²` times `W = cos² β / sin β`. The weight `W` is large near
the origin: it is `22 cos β / r` at the node of radius `r`.

In a sum over the nodes the scale enters as `4^s`, and the weights of the rule times `4^s` add
up to at most `14969`: the kernel has checked the sum of the scaled integer weights. The part
with `W` enters as `∑ ω W²`, which is at most `484 · 32` because `r W = 22 cos β`: the factor
`r²` of the weight of the rule cancels the growth of `W²` at the origin.

## Main results

All for one example, the November data and the caps of the family; the bounds of the errors
for all nodes `r = 32 u / v` and all scales, the sums for the rule with `64` panels.

* `tableRowErr_le`, `rowTableErr_le` (all real arguments within the stated sizes): the two
  error functions of level 8 and of the table program at the constants of the odd sector.
* `solveTableErr_nonneg`, `solveTableErr_le` (all nodes, scales and caps up to those of the
  family): `0 ≤ solveTableErr … ≤ 11 / 10^12 + 3 / 10^12 · w`, `w = cos² β / sin β / 2^s`.
* `solveRho_of_pos`, `solveRho_zero`, `solveRho_nonneg`, `solveRho_le_of_pos`,
  `solveRho_zero_le` (the same scope): the error of the rows of an entry `k ≥ 1` is at most
  `2^s · 25 / 10^13`, that of the column `0` at most `2^s · 31 / 10^12 + 76 / 10^13 · W`.
* `solvePanelScale_cast`, `sum_panelRuleWeight_mul_four_pow_solveBallShift_le`: the weights of
  the rule times `4 ^ solveBallShift p` add up to at most `14969`.
* `sum_panelRuleWeight_mul_nodeRoundErr_solveBallShift_le`,
  `sum_panelRuleWeight_mul_solveRho_sq_le_of_pos`,
  `sum_panelRuleWeight_mul_solveRho_zero_sq_le`: the three sums of the rule, at most
  `14969 · 34 / 10^13`, `(123 · 25 / 10^13)²` and `(56 / 10^10)²`, with no hypothesis.

## Relations

`solveRho`, `solveTableErr`, `solveBallBlock_cs`, `solveBallShift_le`
(`ExactCert/AuxSolve/BallBlock.lean`), `blockRho_columnZero_zero`, `blockRho_columnZero_of_pos`,
`columnZero` (`BallBlockPairs.lean`), `solvePanelScale`, `sum_scaledNodeWeight_solvePanelScale_le`
(`BallNodeFacts.lean`); `BallRule.sum_panelRuleWeight_mul_scale_le`
(`Exact/BallRule/ScaledWeightSum.lean`),
`BallRule.sum_panelRuleWeight_mul_sq_cos_sq_div_sin_ballBeta_le`
(`Exact/BallRule/TableWeightSum.lean`), `BallRule.panelRuleWeight`
(`Exact/BallRule/PanelRule.lean`); `OddBall.nodeRoundErr`, `entryRowErr`, `four_pow_eq_sq`
and the bounds `OddBall.sectorQRE_four_le` (`sectorQRE 4 ≤ 34 / 10^13`), `entryRowErr_nonneg`,
`entryRowErr_le` (`0 ≤ entryRowErr s ≤ 22 / 10^14` at every scale)
(`ExactCert/OddBall/NodeEnclosure.lean`), `blockRho_nonneg` (`ColumnNode.lean`), `rowTableErr`
(`Exact/OddBall/TableRowSound.lean`); level 8's `tableRowErr`, `sqrt_two_pi_le`
(`Ball/QGram/TableFieldError.lean`), `oddRowError_le` (`Exact/Forcing/NovemberFieldRows.lean`),
`sectorQRE` (`Exact/Forcing/SectorQNode.lean`), `sin_ballBeta_pos`
(`Determinant/OddBallRowsSpec.lean`). The three sums are the hypotheses `hZ`, `hρa`, `hρb` of
`BallRule.abs_integral_ball_sub_panelGramValue_le` for the node statement `solveBallBlock_cs`:
the column `0` with the third sum and every other entry with the second. Nothing here is
stated for the scales or the errors of the ball family of the odd residual columns.

## What stays open

No constant is sharp: the three sums are far below the accuracy `10⁻⁵` that the pairings
need, and the values of the diagonal pairs that multiply them are not looked at here. The
two bounds of the errors that do not mention the block of the solve (`tableRowErr_le`,
`rowTableErr_le`) belong next to the definitions that they bound.
-/

@[expose] public noncomputable section

open Real Finset
open NavierStokes.Nonuniqueness.Ball (gramNodeU gramNodeV gramNode_spec tableRowErr
  sqrt_two_pi_le)
open NavierStokes.Nonuniqueness.Exact.Forcing (sectorQRE sectorQRE_nonneg)
open NavierStokes.Nonuniqueness.Exact.OddBall
open NavierStokes.Nonuniqueness.Exact.BallRule
open NavierStokes.Nonuniqueness.Determinant (ballBeta sin_ballBeta_pos)
open NavierStokes.Nonuniqueness.Exact.November (oddRowError oddRowError_le oddRowError_nonneg)

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

/-! ### The error of the rows of an entry and the distance of a table, as functions -/

/-- **The pointwise error of the rows of an entry at the constants of the odd sector.** For
reals with `εQ ≤ 22 / 10^14` (the entry rows), `0 ≤ εψ ≤ 5 / 10^14` (the rows of the
modes), `εt ≥ 0` (the distance of the table) and `τ ≤ 2 + εt` (the bound of the table):
`tableRowErr εQ εψ εt 2 12 τ ≤ 25 / 10^13 + 252 / 100 · εt`. -/
theorem tableRowErr_le {εQ εψ εt τ : ℝ} (hQ : εQ ≤ 22 / 10 ^ 14)
    (hψ0 : 0 ≤ εψ) (hψ : εψ ≤ 5 / 10 ^ 14) (ht0 : 0 ≤ εt) (hτ : τ ≤ 2 + εt) :
    tableRowErr εQ εψ εt 2 12 τ ≤ 25 / 10 ^ 13 + 252 / 100 * εt := by
  have h1 : (12 + εQ) * εψ ≤ 13 * (5 / 10 ^ 14) :=
    mul_le_mul (by linarith) hψ hψ0 (by norm_num)
  have h2 : √(2 * π) * εt ≤ 251 / 100 * εt := mul_le_mul_of_nonneg_right sqrt_two_pi_le ht0
  unfold tableRowErr
  linarith

/-- **The distance of a table from its exact table at the constants of the block of the
solve.** For every weight `w`, a size `S ≤ 3` of the rows and a cap `capT ≤ 2^10` of the
dropped tails, with the error `2` of the integer weight and the distance
`11/10^13 + 4/10^13` of the rows: `rowTableErr w 2 (11/10^13 + 4/10^13) S capT` is at most
`11 / 10^12 + 3 / 10^12 · w`. -/
theorem rowTableErr_le {S : ℝ} (hS : S ≤ 3) {capT : ℕ} (hT : capT ≤ 2 ^ 10) (w : ℝ) :
    rowTableErr w 2 (11 / 10 ^ 13 + 4 / 10 ^ 13) S capT ≤ 11 / 10 ^ 12 + 3 / 10 ^ 12 * w := by
  have hT' : (capT : ℝ) ≤ 2 ^ 10 := by exact_mod_cast hT
  unfold rowTableErr
  linarith

/-! ### The distance of the table of the column `0` -/

/-- The distance of the table of the column `0` from its exact table is nonnegative, at every
node `r = 32 u / v` with `u, v > 0`, every scale and all caps. -/
theorem solveTableErr_nonneg {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (s capA capB capT : ℕ) :
    0 ≤ solveTableErr u v s capA capB capT := by
  have hw : 0 ≤ cos (ballBeta u v) ^ 2 / sin (ballBeta u v) / 2 ^ s :=
    div_nonneg (div_nonneg (sq_nonneg _) (sin_ballBeta_pos hu hv).le) (by positivity)
  unfold solveTableErr rowTableErr
  generalize cos (ballBeta u v) ^ 2 / sin (ballBeta u v) / 2 ^ s = w at hw ⊢
  positivity

/-- **The distance of the table of the column `0` is affine in the weight of the node.** For
all nodes, every scale and caps `capA ≤ 2^231`, `capB ≤ 2^231` of the rows and `capT ≤ 2^10`
of the dropped tails: `solveTableErr u v s capA capB capT ≤ 11 / 10^12 + 3 / 10^12 · w` with
the weight `w = cos² β / sin β / 2^s` of the node. The size of the rows is
`(capA + capB) / (22² · 2^222) ≤ 3`. -/
theorem solveTableErr_le {capA capB capT : ℕ} (hA : capA ≤ 2 ^ 231) (hB : capB ≤ 2 ^ 231)
    (hT : capT ≤ 2 ^ 10) (u v s : ℕ) :
    solveTableErr u v s capA capB capT ≤
      11 / 10 ^ 12 + 3 / 10 ^ 12 * (cos (ballBeta u v) ^ 2 / sin (ballBeta u v) / 2 ^ s) := by
  have hAB : ((capA + capB : ℕ) : ℝ) ≤ 2 ^ 232 := by
    have e : (2 : ℕ) ^ 232 = 2 ^ 231 + 2 ^ 231 := by norm_num
    have h : capA + capB ≤ 2 ^ 232 := by
      rw [e]
      exact Nat.add_le_add hA hB
    exact_mod_cast h
  have h61 : ((2 ^ 61 : ℕ) : ℝ) ≠ 0 := by positivity
  have h3 : (2 : ℝ) ^ 232 / (22 ^ 2 * 2 ^ 222) ≤ 3 := by norm_num
  have hsize : ((2 ^ 61 * (capA + capB) : ℕ) : ℝ) / (((2 ^ 61 : ℕ) : ℝ) * (22 ^ 2 * 2 ^ 222)) ≤
      3 := by
    rw [Nat.cast_mul, mul_div_mul_left _ _ h61]
    exact (div_le_div_of_nonneg_right hAB (by positivity)).trans h3
  exact rowTableErr_le hsize hT _

/-! ### The pointwise error of the rows of an entry -/

/-- A family over the columns that is a nonnegative number at the column `0` and zero at the
others is nonnegative at every column. -/
theorem columnZero_nonneg {x : ℝ} (hx : 0 ≤ x) (a : ℕ) : 0 ≤ columnZero x a := by
  cases a with
  | zero => exact hx
  | succ _ => exact le_rfl

/-- **The error of the rows of an entry other than the column `0`**, at every node, scale and
caps: `2^s` times the error of a field without a table. The columns `1` to `24` have the zero
table, and the entries from `25` on have none. -/
theorem solveRho_of_pos (u v s capA capB capH capT : ℕ) {k : ℕ} (hk : 0 < k) :
    solveRho u v s capA capB capH capT k =
      2 ^ s * tableRowErr (entryRowErr s) oddRowError 0 2 12 0 := by
  unfold solveRho
  rw [blockRho_columnZero_of_pos _ _ _ hk]

/-- **The error of the rows of the column `0`**, at every node, scale and caps: `2^s` times the
error of a column whose table has the distance `solveTableErr u v s capA capB capT` and the
bound `2 capH / 2^48` plus that distance. -/
theorem solveRho_zero (u v s capA capB capH capT : ℕ) :
    solveRho u v s capA capB capH capT 0 =
      2 ^ s * tableRowErr (entryRowErr s) oddRowError (solveTableErr u v s capA capB capT) 2 12
        (2 * (capH : ℝ) / 2 ^ 48 + solveTableErr u v s capA capB capT) := by
  unfold solveRho
  rw [blockRho_columnZero_zero]

/-- The pointwise error of the rows of every entry of the block of the solve is nonnegative,
at every node `r = 32 u / v` with `u, v > 0`, every scale and all caps. -/
theorem solveRho_nonneg {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (s capA capB capH capT k : ℕ) :
    0 ≤ solveRho u v s capA capB capH capT k := by
  have ht0 := solveTableErr_nonneg hu hv s capA capB capT
  have hτ0 : 0 ≤ 2 * (capH : ℝ) / 2 ^ 48 + solveTableErr u v s capA capB capT :=
    add_nonneg (by positivity) ht0
  unfold solveRho
  exact mul_nonneg (by positivity) (blockRho_nonneg (entryRowErr_nonneg s)
    (fun a _ ↦ columnZero_nonneg ht0 a) (fun a _ ↦ columnZero_nonneg hτ0 a) k)

/-- **The error of the rows of an entry other than the column `0` is at most
`2^s · 25 / 10^13`**, at every node, scale and caps: the errors of the entry rows and of the
rows of the modes at the constants of the odd sector. -/
theorem solveRho_le_of_pos (u v s capA capB capH capT : ℕ) {k : ℕ} (hk : 0 < k) :
    solveRho u v s capA capB capH capT k ≤ 2 ^ s * (25 / 10 ^ 13) := by
  have h := tableRowErr_le (εt := 0) (τ := 0) (entryRowErr_le s)
    oddRowError_nonneg oddRowError_le le_rfl (by norm_num)
  rw [solveRho_of_pos u v s capA capB capH capT hk]
  exact mul_le_mul_of_nonneg_left (h.trans (le_of_eq (by ring))) (by positivity)

/-- **The error of the rows of the column `0` is affine in the weight of the node.** At every
node `r = 32 u / v` with `u, v > 0`, every scale `s` and caps `capA ≤ 2^231`, `capB ≤ 2^231`,
`capH ≤ 2^48`, `capT ≤ 2^10`:

`solveRho u v s capA capB capH capT 0 ≤ 2^s · 31 / 10^12 + 76 / 10^13 · W`, `W = cos² β / sin β`

at `β = ballBeta u v`. The first part is the error of a column whose table is within
`11 / 10^12` of its exact table; the second is the distance `3 / 10^12 · W / 2^s` of the rows
of the table of `T⁰`, times `2^s` and the factor `√(2π) + 2 / 2^60 ≤ 252 / 100`. -/
theorem solveRho_zero_le {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (s : ℕ)
    {capA capB capH capT : ℕ} (hA : capA ≤ 2 ^ 231) (hB : capB ≤ 2 ^ 231)
    (hH : capH ≤ 2 ^ 48) (hT : capT ≤ 2 ^ 10) :
    solveRho u v s capA capB capH capT 0 ≤
      2 ^ s * (31 / 10 ^ 12) + 76 / 10 ^ 13 * (cos (ballBeta u v) ^ 2 / sin (ballBeta u v)) := by
  have h2 : (0 : ℝ) < 2 ^ s := by positivity
  have hw : 0 ≤ cos (ballBeta u v) ^ 2 / sin (ballBeta u v) / 2 ^ s :=
    div_nonneg (div_nonneg (sq_nonneg _) (sin_ballBeta_pos hu hv).le) h2.le
  have ht0 := solveTableErr_nonneg hu hv s capA capB capT
  have ht := solveTableErr_le hA hB hT u v s
  have hH' : (capH : ℝ) ≤ 2 ^ 48 := by exact_mod_cast hH
  have h48 : (0 : ℝ) < 2 ^ 48 := by positivity
  have hcap : 2 * (capH : ℝ) / 2 ^ 48 ≤ 2 := by
    rw [div_le_iff₀ h48]
    linarith
  have hτ : 2 * (capH : ℝ) / 2 ^ 48 + solveTableErr u v s capA capB capT ≤
      2 + solveTableErr u v s capA capB capT := by linarith
  have h := tableRowErr_le (entryRowErr_le s) oddRowError_nonneg
    oddRowError_le ht0 hτ
  have hT' : tableRowErr (entryRowErr s) oddRowError (solveTableErr u v s capA capB capT) 2 12
      (2 * (capH : ℝ) / 2 ^ 48 + solveTableErr u v s capA capB capT) ≤
      31 / 10 ^ 12 + 76 / 10 ^ 13 * (cos (ballBeta u v) ^ 2 / sin (ballBeta u v) / 2 ^ s) := by
    linarith
  have hmul : (2 : ℝ) ^ s * (cos (ballBeta u v) ^ 2 / sin (ballBeta u v) / 2 ^ s) =
      cos (ballBeta u v) ^ 2 / sin (ballBeta u v) := mul_div_cancel₀ _ h2.ne'
  rw [solveRho_zero]
  calc 2 ^ s * tableRowErr (entryRowErr s) oddRowError (solveTableErr u v s capA capB capT) 2
        12 (2 * (capH : ℝ) / 2 ^ 48 + solveTableErr u v s capA capB capT)
      ≤ 2 ^ s * (31 / 10 ^ 12 +
          76 / 10 ^ 13 * (cos (ballBeta u v) ^ 2 / sin (ballBeta u v) / 2 ^ s)) :=
        mul_le_mul_of_nonneg_left hT' h2.le
    _ = 2 ^ s * (31 / 10 ^ 12) + 76 / 10 ^ 13 *
          (2 ^ s * (cos (ballBeta u v) ^ 2 / sin (ballBeta u v) / 2 ^ s)) := by ring
    _ = 2 ^ s * (31 / 10 ^ 12) +
          76 / 10 ^ 13 * (cos (ballBeta u v) ^ 2 / sin (ballBeta u v)) := by rw [hmul]

/-! ### The weights of the rule with the scales of the family -/

/-- The scale of the panel `p` as a real number is `4 ^ solveBallShift p`. -/
theorem solvePanelScale_cast (p : ℕ) : (solvePanelScale p : ℝ) = 4 ^ solveBallShift p := by
  rw [solvePanelScale_eq, Nat.cast_pow, Nat.cast_ofNat]

/-- **The weights of the rule times `4 ^ solveBallShift p` add up to at most `14969`** over
the `2048` nodes of the rule with `64` panels: the scaled integer weights add up to at most
`14968 · 2^64` (a kernel check of the family), every scale is at most `4^8`, and each of the
`2048` integer weights is within `2⁻⁶⁵` of the weight of the rule. -/
theorem sum_panelRuleWeight_mul_four_pow_solveBallShift_le :
    ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i * (4 : ℝ) ^ solveBallShift p ≤
      14969 := by
  have hc : ∀ p < 64, solvePanelScale p ≤ 4 ^ 8 := fun p _ ↦ by
    rw [solvePanelScale_eq]
    exact Nat.pow_le_pow_right (by norm_num) (solveBallShift_le p)
  have h := sum_panelRuleWeight_mul_scale_le hc sum_scaledNodeWeight_solvePanelScale_le
  have e : ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i * (4 : ℝ) ^ solveBallShift p =
      ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i * (solvePanelScale p : ℝ) :=
    sum_congr rfl fun p _ ↦ sum_congr rfl fun i _ ↦ by rw [solvePanelScale_cast]
  rw [e]
  refine h.trans ?_
  norm_num

/-! ### The three sums of the rule -/

/-- **The sum of the rounding of the pairings over the nodes** of the rule with `64` panels,
with the weights `ω` of the rule and the scales of the family:
`∑ ω · nodeRoundErr (solveBallShift p) ≤ 14969 · 34 / 10^13`. This is the hypothesis `hZ` of
the rule for every pair of entries. -/
theorem sum_panelRuleWeight_mul_nodeRoundErr_solveBallShift_le :
    ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i * nodeRoundErr (solveBallShift p) ≤
      14969 * (34 / 10 ^ 13) := by
  have e : ∑ p ∈ range 64, ∑ i : Fin 32,
        panelRuleWeight 64 p i * nodeRoundErr (solveBallShift p) =
      (∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i * (4 : ℝ) ^ solveBallShift p) *
        sectorQRE 4 := by
    rw [sum_mul]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    unfold nodeRoundErr
    ring
  rw [e]
  exact mul_le_mul sum_panelRuleWeight_mul_four_pow_solveBallShift_le sectorQRE_four_le
    (sectorQRE_nonneg (by norm_num)) (by norm_num)

/-- **The sum of the squares of the errors of the rows of an entry other than the column `0`
over the nodes** of the rule with `64` panels, at the caps of the family: for every entry
`k ≥ 1`, `∑ ω ρ_k² ≤ (123 · 25 / 10^13)²`. The error is at most `2^s · 25 / 10^13`, the
weights times `4^s` add up to at most `14969 ≤ 123²`. This is the hypothesis `hρb` of the rule
for the pair `(0, e)` and both `hρa`, `hρb` for the pair `(e, 25)`. -/
theorem sum_panelRuleWeight_mul_solveRho_sq_le_of_pos {k : ℕ} (hk : 0 < k) :
    ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i *
        solveRho (gramNodeU p i) (gramNodeV 64 i) (solveBallShift p) (Nat.pow 2 231)
          (Nat.pow 2 231) (Nat.pow 2 48) (Nat.pow 2 10) k ^ 2 ≤
      (123 * (25 / 10 ^ 13)) ^ 2 := by
  have hpt : ∀ p ∈ range 64, ∀ i : Fin 32,
      panelRuleWeight 64 p i *
          solveRho (gramNodeU p i) (gramNodeV 64 i) (solveBallShift p) (Nat.pow 2 231)
            (Nat.pow 2 231) (Nat.pow 2 48) (Nat.pow 2 10) k ^ 2 ≤
        panelRuleWeight 64 p i * (4 : ℝ) ^ solveBallShift p * (25 / 10 ^ 13) ^ 2 :=
    fun p hp i ↦ by
      have hp' : p < 64 := mem_range.mp hp
      have h0 := solveRho_nonneg (gramNodeU_pos i.isLt p) (gramNode_spec hp' i).2.1
        (solveBallShift p) (Nat.pow 2 231) (Nat.pow 2 231) (Nat.pow 2 48) (Nat.pow 2 10) k
      have h1 := solveRho_le_of_pos (gramNodeU p i) (gramNodeV 64 i) (solveBallShift p)
        (Nat.pow 2 231) (Nat.pow 2 231) (Nat.pow 2 48) (Nat.pow 2 10) hk
      have h2 := pow_le_pow_left₀ h0 h1 2
      rw [mul_pow, ← four_pow_eq_sq] at h2
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (panelRuleWeight_nonneg 64 p i)
  calc ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i *
        solveRho (gramNodeU p i) (gramNodeV 64 i) (solveBallShift p) (Nat.pow 2 231)
          (Nat.pow 2 231) (Nat.pow 2 48) (Nat.pow 2 10) k ^ 2
      ≤ ∑ p ∈ range 64, ∑ i : Fin 32,
          panelRuleWeight 64 p i * (4 : ℝ) ^ solveBallShift p * (25 / 10 ^ 13) ^ 2 :=
        sum_le_sum fun p hp ↦ sum_le_sum fun i _ ↦ hpt p hp i
    _ = (∑ p ∈ range 64, ∑ i : Fin 32,
          panelRuleWeight 64 p i * (4 : ℝ) ^ solveBallShift p) * (25 / 10 ^ 13) ^ 2 := by
        rw [sum_mul]
        exact sum_congr rfl fun p _ ↦ (sum_mul _ _ _).symm
    _ ≤ 14969 * (25 / 10 ^ 13) ^ 2 :=
        mul_le_mul_of_nonneg_right sum_panelRuleWeight_mul_four_pow_solveBallShift_le
          (by positivity)
    _ ≤ (123 * (25 / 10 ^ 13)) ^ 2 := by norm_num

/-- **The sum of the squares of the errors of the rows of the column `0` over the nodes** of
the rule with `64` panels, at the caps of the family: `∑ ω ρ_0² ≤ (56 / 10^10)²`. The error is
at most `2^s · 31 / 10^12 + 76 / 10^13 · W` with the weight `W = cos² β / sin β` of the tables
at the node, the square of a sum is at most twice the sum of the squares, the weights of the
rule times `4^s` add up to at most `14969`, and the weights times `W²` to at most `484 · 32`
(`BallRule.sum_panelRuleWeight_mul_sq_cos_sq_div_sin_ballBeta_le`). This is the hypothesis
`hρa` of the rule for the pair `(0, e)`. -/
theorem sum_panelRuleWeight_mul_solveRho_zero_sq_le :
    ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i *
        solveRho (gramNodeU p i) (gramNodeV 64 i) (solveBallShift p) (Nat.pow 2 231)
          (Nat.pow 2 231) (Nat.pow 2 48) (Nat.pow 2 10) 0 ^ 2 ≤
      (56 / 10 ^ 10) ^ 2 := by
  have hW : ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i *
      (cos (ballBeta (gramNodeU p i) (gramNodeV 64 i)) ^ 2 /
        sin (ballBeta (gramNodeU p i) (gramNodeV 64 i))) ^ 2 ≤ 484 * 32 :=
    sum_panelRuleWeight_mul_sq_cos_sq_div_sin_ballBeta_le (by norm_num)
  have hpt : ∀ p ∈ range 64, ∀ i : Fin 32,
      panelRuleWeight 64 p i *
          solveRho (gramNodeU p i) (gramNodeV 64 i) (solveBallShift p) (Nat.pow 2 231)
            (Nat.pow 2 231) (Nat.pow 2 48) (Nat.pow 2 10) 0 ^ 2 ≤
        2 * (31 / 10 ^ 12) ^ 2 * (panelRuleWeight 64 p i * (4 : ℝ) ^ solveBallShift p) +
          2 * (76 / 10 ^ 13) ^ 2 * (panelRuleWeight 64 p i *
            (cos (ballBeta (gramNodeU p i) (gramNodeV 64 i)) ^ 2 /
              sin (ballBeta (gramNodeU p i) (gramNodeV 64 i))) ^ 2) :=
    fun p hp i ↦ by
      have hp' : p < 64 := mem_range.mp hp
      have hu : 0 < gramNodeU p i := gramNodeU_pos i.isLt p
      have hv : 0 < gramNodeV 64 i := (gramNode_spec hp' i).2.1
      have h0 := solveRho_nonneg hu hv (solveBallShift p) (Nat.pow 2 231) (Nat.pow 2 231)
        (Nat.pow 2 48) (Nat.pow 2 10) 0
      have h1 := solveRho_zero_le hu hv (solveBallShift p) (capA := Nat.pow 2 231)
        (capB := Nat.pow 2 231) (capH := Nat.pow 2 48) (capT := Nat.pow 2 10) le_rfl le_rfl
        le_rfl le_rfl
      have hω := panelRuleWeight_nonneg 64 p i
      have h4 := four_pow_eq_sq (solveBallShift p)
      have hsq := (pow_le_pow_left₀ h0 h1 2).trans _root_.add_sq_le
      have h3 := mul_le_mul_of_nonneg_left hsq hω
      rw [mul_pow, mul_pow, ← h4] at h3
      refine h3.trans (le_of_eq ?_)
      ring
  calc ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i *
        solveRho (gramNodeU p i) (gramNodeV 64 i) (solveBallShift p) (Nat.pow 2 231)
          (Nat.pow 2 231) (Nat.pow 2 48) (Nat.pow 2 10) 0 ^ 2
      ≤ ∑ p ∈ range 64, ∑ i : Fin 32,
          (2 * (31 / 10 ^ 12) ^ 2 * (panelRuleWeight 64 p i * (4 : ℝ) ^ solveBallShift p) +
            2 * (76 / 10 ^ 13) ^ 2 * (panelRuleWeight 64 p i *
              (cos (ballBeta (gramNodeU p i) (gramNodeV 64 i)) ^ 2 /
                sin (ballBeta (gramNodeU p i) (gramNodeV 64 i))) ^ 2)) :=
        sum_le_sum fun p hp ↦ sum_le_sum fun i _ ↦ hpt p hp i
    _ = 2 * (31 / 10 ^ 12) ^ 2 * (∑ p ∈ range 64, ∑ i : Fin 32,
            panelRuleWeight 64 p i * (4 : ℝ) ^ solveBallShift p) +
          2 * (76 / 10 ^ 13) ^ 2 * ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i *
            (cos (ballBeta (gramNodeU p i) (gramNodeV 64 i)) ^ 2 /
              sin (ballBeta (gramNodeU p i) (gramNodeV 64 i))) ^ 2 := by
        simp only [mul_sum, sum_add_distrib]
    _ ≤ 2 * (31 / 10 ^ 12) ^ 2 * 14969 + 2 * (76 / 10 ^ 13) ^ 2 * (484 * 32) :=
        add_le_add
          (mul_le_mul_of_nonneg_left sum_panelRuleWeight_mul_four_pow_solveBallShift_le
            (by positivity))
          (mul_le_mul_of_nonneg_left hW (by positivity))
    _ ≤ (56 / 10 ^ 10) ^ 2 := by norm_num

end NavierStokes.Nonuniqueness.Exact.AuxSolve
