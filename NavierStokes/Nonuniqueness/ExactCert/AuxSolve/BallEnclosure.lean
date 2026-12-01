/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallPairingRule
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallBlock
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeFacts
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.BlockRadial
public import NavierStokes.Nonuniqueness.Exact.BallRule.PanelRule
import Mathlib.Tactic.NormNum

/-!
# The pairs of the block of the solve on the ball: the rule over the nodes

## Motivation

The residual of the solve of the trial of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
pp. 39 and 43) follows from three norms and one lower bound of the sum `∑_j c⁰_j ⟨T⁰, q_j⟩` of
25 pairings (`ResidualClosing.lean`), and that sum has a lower bound from enclosures of the
integrals over the ball of radius `32` of 50 pairs of entries of the block of the solve
(`BallPairingRule.lean`). The node family of the block gives the value of every pair at each
of the `2048` nodes of the rule with `64` panels, within a Cauchy-Schwarz error
(`solveBallBlock_cs`). Which enclosure of the integral of a pair follows from the rule over the
nodes, and what is then left to prove for the lower bound of the pairing sum?

## The idea

The rule over the nodes for an axisymmetric integrand
(`BallRule.abs_integral_ball_sub_panelGramValue_le`) asks three things of the pairing
`⟨X_a, X_b⟩` of two entries `X_k = blockField (solveColumns T⁰) 0 k`.

The statement about every node. A node whose two checks pass has the statement of
`solveBallBlock_cs` for its output `solveBallOut p i`, at the radius `32 u / v` of the node,
which is the node of the rule (`BallRule.panelNode_eq_of_lt`), and with the scale
`4 ^ solveBallShift p`, which is the natural number `solvePanelScale p`. Its last part, divided
by the scale, bounds the values of the pairs at the nodes by `6 · 4² + sectorQRE 4`.

The radial inputs. The columns of the block are known through the tables `columnZero p` of
`T⁰` (`isTableField_solveColumns`), so the pairing is invariant under the rotations about the
axis and integrable on the ball, its radial function is smooth, and the derivatives of the
radial function of the orders `64` and `1` are at most `blockRadialBound S a b n` for budgets
`S` of the tables of the columns (`BlockRadial.lean`). Only the column `0` has a table: for
the budgets `columnZero S₀` the entry `0` has the budget `S₀` of the table of `T⁰` and every
other entry has the budget `0`. So the bound of a pair is one of two numbers at every order,
that of the pair `(0, 25)` if the pair has the entry `0`, and that of the pair `(25, 25)` if
it has not.

Three sums over the nodes: of the rounding of the node kernel, and of the squares of the
errors of the rows of the two entries. They are hypotheses here.

The lower bound of the pairing sum then follows from
`le_sum_centerC_mul_integral_inner_auxiliaryTablePart_qOdd`, with the values
`panelGramValue solvePanelScale 64 30 solveBallOut` of the pairs and any errors that are at
least the errors of the rule at the 50 pairs.

## Main results

* `abs_tabPairValue_solveBallOut_le` (one example, the block of the solve of the November
  data; every node `p < 64`, `i < 32` and all entries `a ≤ b < 30`; conditional on the checks of
  that node): the value of a pair at the node is at most `6 · 4² + sectorQRE 4` in absolute
  value.
* `blockBudget_columnZero_zero`, `blockBudget_columnZero_of_pos`,
  `blockRadialBound_columnZero_zero`, `blockRadialBound_columnZero_of_pos` (scope: all budgets
  `S₀`, all entries and orders): the budgets of the entries of a block with one table, and the
  bound of the derivatives of the radial function of a pair in its four parts.
* `abs_integral_ball_inner_blockField_solveColumns_sub_panelGramValue_le` (one example, the
  block of the solve of the November data on the rule with `64` panels; all entries
  `a ≤ b < 30`, all budgets `S` of the tables of the columns and all numbers `B`, `D`, `η`,
  `Z`, `Ra`, `Rb`; conditional on the checks of the `2048` nodes, on the budgets, on the
  bounds `B`, `D`, `η` and on the three sums): the integral of `⟨X_a, X_b⟩` over the ball is
  within `panelGramError … + 2π η` of `panelGramValue solvePanelScale 64 30 solveBallOut a b`.
* `le_sum_centerC_mul_integral_inner_auxiliaryTablePart_qOdd_of_solveBallNodeChecks` (the
  same example, with a budget `S₀` of the table of `T⁰`; conditional on the same hypotheses,
  stated once for all pairs, and on an inequality between numbers): the lower bound `P` of the
  pairing sum `∑_j c⁰_j ⟨T⁰, q_j⟩`.

## Relations

Uses `BallRule.abs_integral_ball_sub_panelGramValue_le`, `panelNode_eq_of_lt`, `panelGramValue`,
`panelGramError`, `panelRemainder`, `panelRuleWeight` (`Exact/BallRule/PanelRule.lean`);
`isInvariantUnderAxisRotation_inner_blockField`, `integrableOn_inner_blockField`,
`contDiff_blockRadialFun`, `sq_mul_integral_inner_blockField_eq`,
`abs_iteratedDeriv_blockRadialFun_le`, `abs_deriv_blockRadialFun_le`, `blockRadialBound`,
`blockBudget` (`ExactCert/OddBall/BlockRadial.lean`); `solveBallBlock_cs`, `solveRho`
(`BallBlock.lean`); `SolveBallNodeChecks`, `solvePanelScale`, `solvePanelScale_eq`
(`BallNodeFacts.lean`); `isTableField_solveColumns`, `hasFrequencyBudget_columnZero`,
`le_sum_centerC_mul_integral_inner_auxiliaryTablePart_qOdd` (`BallPairingRule.lean`);
`columnZero`, `solveColumns`, `solveEntry` (`BallBlockPairs.lean`);
`November.isTableField_auxiliaryTablePart` (`Exact/AuxSolve/Reduction.lean`). `BallClosing.lean`
applies the last result (`integral_norm_sq_auxiliaryResidual_sub_smul_le_of_ballTotals`), with
`blockRadialBound_columnZero_zero` and `blockRadialBound_columnZero_of_pos` for the bounds of
the derivatives. The conclusion of the last result is the hypothesis `hP` of
`integral_norm_sq_auxiliaryResidual_sub_smul_le_of_norms_of_le_pairingSum`
(`ExactCert/AuxSolve/ResidualClosing.lean`).

## What stays open

Everything is conditional. The checks of the `2048` nodes are a hypothesis, in the form of
`solveBallNodeChecks_of_lt` of the generated totals of the family (`BallTotals.lean`), which
needs every node module. The budget of the table of `T⁰` is a hypothesis, and so are the
numbers `B`, `D` that bound `blockRadialBound` at the orders `64` and `1`, the number `η` that
bounds the remainder of the rule, the three sums of the node errors, the errors `E` and the
inequality between numbers for `P`. No number is evaluated here, and (4.87) is not proved
here.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Real Finset
open PDE.Analysis (HasFrequencyBudget)
open NavierStokes.Nonuniqueness.Ball (gramNodeU gramNodeV tabPairValue)
open NavierStokes.Nonuniqueness.Exact.Forcing (sectorQRE)
open NavierStokes.Nonuniqueness.Exact.OddBall NavierStokes.Nonuniqueness.Exact.BallRule
open NavierStokes.Nonuniqueness.Exact.OddMatrix (centerC)
open NavierStokes.Nonuniqueness.Exact.November (auxiliaryTablePart auxiliaryTablePartTrig
  isTableField_auxiliaryTablePart qOdd oddK6Lam)
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

/-! ### The values of the pairs at the nodes -/

/-- **The value of a pair of entries of the block of the solve at a checked node is at most
`6 · 4² + sectorQRE 4` in absolute value.** Let the node `i < 32` of the panel `p < 64` of the
rule with `64` panels have its checks, `SolveBallNodeChecks p i out` for a number `out`. Then
for all entries `a ≤ b < 30` the value `tabPairValue 30 (solveBallOut p i) a b` of the pair in
the output of the node is at most `6 · 4² + sectorQRE 4` in absolute value. It is the last
part of `solveBallBlock_cs`, divided by the scale `4 ^ solveBallShift p` of the panel. The rule
over the nodes asks this bound of the pairs `(a, b)`, `(a, a)` and `(b, b)` at every node. -/
theorem abs_tabPairValue_solveBallOut_le {p i out : ℕ} (hp : p < 64) (hi : i < 32)
    (hnode : SolveBallNodeChecks p i out) {a b : ℕ} (hab : a ≤ b) (hb : b < 30) :
    |tabPairValue 30 (solveBallOut p i) a b| ≤ 6 * 4 ^ 2 + sectorQRE 4 := by
  have h := (solveBallBlock_cs hp hi hnode.rows hnode.output hab hb).2.2.2
  have h4 : (0 : ℝ) < 4 ^ solveBallShift p := pow_pos (by norm_num) _
  rw [abs_mul, abs_of_pos h4] at h
  exact le_of_mul_le_mul_left h h4

/-! ### The budgets of the entries of a block with one table -/

/-- **The budgets of the entry `0` of a block whose column `0` alone has a table** are the
budgets `S₀` of that table. -/
theorem blockBudget_columnZero_zero (S₀ : Fin 3 → Polynomial ℝ) :
    blockBudget (fun c : Fin 25 ↦ columnZero S₀ c) 0 = S₀ := by
  have h : (0 : ℕ) < 25 := by norm_num
  exact blockBudget_of_lt (fun c : Fin 25 ↦ columnZero S₀ c) h

/-- **The budgets of every other entry of a block whose column `0` alone has a table are
zero**: a column `1 ≤ k < 25` has the zero table, and the entries from `25` on have no
table. -/
theorem blockBudget_columnZero_of_pos (S₀ : Fin 3 → Polynomial ℝ) {k : ℕ} (hk : 0 < k) :
    blockBudget (fun c : Fin 25 ↦ columnZero S₀ c) k = 0 := by
  by_cases h : k < 25
  · rw [blockBudget_of_lt (fun c : Fin 25 ↦ columnZero S₀ c) h]
    exact columnZero_of_ne S₀ hk.ne'
  · exact blockBudget_of_not_lt (fun c : Fin 25 ↦ columnZero S₀ c) h

/-- **The bound of the derivatives of the radial function of a pair with the entry `0`**, for
a block whose column `0` alone has a table, with the budgets `S₀`: for every entry `b ≥ 1` and
every order `n`, `blockRadialBound` of the pair `(0, b)` is the part "table times table" of
`S₀` and `0`, the part "modes times table" of `S₀`, that of the budget `0`, and the part
"modes times modes". It does not depend on `b`. -/
theorem blockRadialBound_columnZero_zero (S₀ : Fin 3 → Polynomial ℝ) {b : ℕ} (hb : 0 < b)
    (n : ℕ) :
    blockRadialBound (fun c : Fin 25 ↦ columnZero S₀ c) 0 b n =
      tableTableBound S₀ 0 n + modeTableBound oddRowBudget oddRate oddAmplitude S₀ n +
        modeTableBound oddRowBudget oddRate oddAmplitude 0 n +
        modeModeBound oddRowBudget oddRateSum oddAmplitude oddAmplitude n := by
  unfold blockRadialBound
  rw [blockBudget_columnZero_zero S₀, blockBudget_columnZero_of_pos S₀ hb]

/-- **The bound of the derivatives of the radial function of a pair without the entry `0`**,
for a block whose column `0` alone has a table: for all entries `a ≥ 1`, `b ≥ 1` and every
order `n`, `blockRadialBound` of the pair `(a, b)` is the four parts at the budgets `0`. It
does not depend on `a`, `b` or `S₀`. -/
theorem blockRadialBound_columnZero_of_pos (S₀ : Fin 3 → Polynomial ℝ) {a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) (n : ℕ) :
    blockRadialBound (fun c : Fin 25 ↦ columnZero S₀ c) a b n =
      tableTableBound 0 0 n + modeTableBound oddRowBudget oddRate oddAmplitude 0 n +
        modeTableBound oddRowBudget oddRate oddAmplitude 0 n +
        modeModeBound oddRowBudget oddRateSum oddAmplitude oddAmplitude n := by
  unfold blockRadialBound
  rw [blockBudget_columnZero_of_pos S₀ ha, blockBudget_columnZero_of_pos S₀ hb]

/-! ### The rule over the nodes for a pair of entries -/

/-- **The rule over the `2048` nodes for a pair of entries of the block of the solve.** Let
`T⁰ = auxiliaryTablePart (23187 / 100000)` and `X_k = blockField (solveColumns T⁰) 0 k`, and
let every node `i < 32` of every panel `p < 64` of the rule with `64` panels have its checks
(`SolveBallNodeChecks`). Let the tables `columnZero p c` of the columns, with `p` the tables
of `T⁰`, have the frequency budgets `S c i` at every angle. For entries `a ≤ b < 30` let `B`
and `D` be at least `blockRadialBound S a b 64` and `blockRadialBound S a b 1`, and let `η`
bound `panelRemainder 64 B D`. Let `Z`, `Ra ≥ 0`, `Rb ≥ 0` bound the three sums over the nodes
with the weights `ω` of the rule: `∑ ω · nodeRoundErr (solveBallShift p) ≤ Z` and
`∑ ω ρ_k² ≤ R_k²` for `k = a, b`, with the error `ρ_k = solveRho …` of the rows of the entry
`k` at the caps of the family. Then

`|∫_{B(0,32)} ⟨X_a, X_b⟩ - G_ab| ≤
  panelGramError (32 (∑ₚ solvePanelScale p) (6 · 4² + sectorQRE 4) / 2 ^ 65) Z Ra Rb G_aa G_bb
    + 2π η`,

with `G = panelGramValue solvePanelScale 64 30 solveBallOut`. It is
`BallRule.abs_integral_ball_sub_panelGramValue_le` with the statement about a node from
`solveBallBlock_cs`, whose radius `32 u / v` is the node of the rule, and the radial inputs of
`BlockRadial.lean` at the columns `solveColumns T⁰`, which are known through tables
(`isTableField_solveColumns`). -/
theorem abs_integral_ball_inner_blockField_solveColumns_sub_panelGramValue_le
    (hnodes : ∀ p < 64, ∀ i < 32, ∃ out, SolveBallNodeChecks p i out)
    {S : Fin 25 → Fin 3 → Polynomial ℝ}
    (hS : ∀ (c : Fin 25) (i : Fin 3) (θ : ℝ), HasFrequencyBudget
      (fun β ↦ (columnZero (auxiliaryTablePartTrig (23187 / 100000)) c i).eval β θ) (S c i))
    {a b : ℕ} (hab : a ≤ b) (hb : b < 30) {B D η : ℝ} (hB : blockRadialBound S a b 64 ≤ B)
    (hD : blockRadialBound S a b 1 ≤ D) (hη : panelRemainder 64 B D ≤ η) {Z Ra Rb : ℝ}
    (hRa : 0 ≤ Ra) (hRb : 0 ≤ Rb)
    (hZ : ∑ p ∈ range 64, ∑ i : Fin 32,
      panelRuleWeight 64 p i * nodeRoundErr (solveBallShift p) ≤ Z)
    (hρa : ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i *
      solveRho (gramNodeU p i) (gramNodeV 64 i) (solveBallShift p) (Nat.pow 2 231)
        (Nat.pow 2 231) (Nat.pow 2 48) (Nat.pow 2 10) a ^ 2 ≤ Ra ^ 2)
    (hρb : ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i *
      solveRho (gramNodeU p i) (gramNodeV 64 i) (solveBallShift p) (Nat.pow 2 231)
        (Nat.pow 2 231) (Nat.pow 2 48) (Nat.pow 2 10) b ^ 2 ≤ Rb ^ 2) :
    |(∫ x in ball (0 : ℝ^3) 32,
          ⟪blockField (solveColumns (auxiliaryTablePart (23187 / 100000))) 0 a x,
            blockField (solveColumns (auxiliaryTablePart (23187 / 100000))) 0 b x⟫) -
        panelGramValue solvePanelScale 64 30 solveBallOut a b| ≤
      panelGramError
          (32 * (∑ p ∈ range 64, (solvePanelScale p : ℝ)) * (6 * 4 ^ 2 + sectorQRE 4) / 2 ^ 65)
          Z Ra Rb (panelGramValue solvePanelScale 64 30 solveBallOut a a)
          (panelGramValue solvePanelScale 64 30 solveBallOut b b) + 2 * π * η := by
  have hT := isTableField_solveColumns (isTableField_auxiliaryTablePart (23187 / 100000))
  have hc : ∀ p : ℕ, ((solvePanelScale p : ℕ) : ℝ) = 4 ^ solveBallShift p := fun p ↦ by
    rw [solvePanelScale_eq, Nat.cast_pow, Nat.cast_ofNat]
  have key := fun (p : ℕ) (hp : p < 64) (i : Fin 32) ↦
    solveBallBlock_cs hp i.isLt (hnodes p hp i i.isLt).choose_spec.rows
      (hnodes p hp i i.isLt).choose_spec.output hab hb
  refine abs_integral_ball_sub_panelGramValue_le (P := 64)
    (isInvariantUnderAxisRotation_inner_blockField hT 0 a b)
    (integrableOn_inner_blockField hT 0 a b) (contDiff_blockRadialFun _ 0 a b)
    (fun r hr ↦ sq_mul_integral_inner_blockField_eq hT 0 a b hr)
    (fun x hx ↦ (abs_iteratedDeriv_blockRadialFun_le hS 0 a b le_rfl hx).trans hB)
    (fun x hx ↦ (abs_deriv_blockRadialFun_le hS 0 a b hx).trans hD) (by norm_num) hη
    solvePanelScale 30 solveBallOut a b (fun p _ ↦ nodeRoundErr (solveBallShift p))
    (fun p i ↦ solveRho (gramNodeU p i) (gramNodeV 64 i) (solveBallShift p) (Nat.pow 2 231)
      (Nat.pow 2 231) (Nat.pow 2 48) (Nat.pow 2 10) a)
    (fun p i ↦ solveRho (gramNodeU p i) (gramNodeV 64 i) (solveBallShift p) (Nat.pow 2 231)
      (Nat.pow 2 231) (Nat.pow 2 48) (Nat.pow 2 10) b)
    (fun p hp i ↦ ?_) (fun p hp i ↦ ?_) (fun p hp i ↦ ?_) hRa hRb hZ hρa hρb
    (fun p hp i hi ↦
      abs_tabPairValue_solveBallOut_le hp hi (hnodes p hp i hi).choose_spec hab hb)
    (fun p hp i hi ↦ abs_tabPairValue_solveBallOut_le hp hi (hnodes p hp i hi).choose_spec
      (le_refl a) (lt_of_le_of_lt hab hb))
    (fun p hp i hi ↦ abs_tabPairValue_solveBallOut_le hp hi (hnodes p hp i hi).choose_spec
      (le_refl b) hb)
  · rw [panelNode_eq_of_lt hp i, hc p]
    exact (key p hp i).1
  · rw [hc p]
    exact (key p hp i).2.1
  · rw [hc p]
    exact (key p hp i).2.2.1

/-! ### The pairing sum from below -/

/-- **The pairing sum of the solve from below, from the checks of the nodes.** Let
`T⁰ = auxiliaryTablePart (23187 / 100000)`, let every node of the rule with `64` panels have
its checks, and let the tables of `T⁰` have the frequency budgets `S₀` at every angle. Let `B`
and `D` be at least `blockRadialBound` at the orders `64` and `1` of the pairs `(0, 25)` and
`(25, 25)`, for the budgets `columnZero S₀` of the columns, and let `η` bound
`panelRemainder 64 B D`. Let `Z`, `R₀ ≥ 0`, `R₁ ≥ 0` bound the sums over the nodes of the
rounding, of the squares of the errors of the rows of the entry `0`, and of those of every
entry `k ≥ 1`. With `G = panelGramValue solvePanelScale 64 30 solveBallOut`,
`δ = 32 (∑ₚ solvePanelScale p) (6 · 4² + sectorQRE 4) / 2 ^ 65` and `e_j = solveEntry j`, let
`E` satisfy, for every `j < 25`,

`panelGramError δ Z R₀ R₁ G_{0,0} G_{e_j,e_j} + 2π η ≤ E 0 e_j` and
`panelGramError δ Z R₁ R₁ G_{e_j,e_j} G_{25,25} + 2π η ≤ E e_j 25`.

If, with the stored centres `c⁰_j` and the eigenvalues `λ̄_j = oddK6Lam j / 2^54`,

`P ≤ ∑_j c⁰_j (2^54 / oddK6Lam j) (G_{0,e_j} - G_{e_j,25}) -
  ∑_j |c⁰_j| (2^54 / oddK6Lam j) (E 0 e_j + E e_j 25)`,

then `P ≤ ∑_j c⁰_j ∫ ⟨T⁰, q_j⟩`. The rule over the nodes encloses the 50 pairs `(0, e_j)` and
`(e_j, 25)`; an entry `e_j ≥ 1` has the budget `0`, so the bounds of the pairs `(0, 25)` and
`(25, 25)` are those of all of them; and
`le_sum_centerC_mul_integral_inner_auxiliaryTablePart_qOdd` gives the sum. -/
theorem le_sum_centerC_mul_integral_inner_auxiliaryTablePart_qOdd_of_solveBallNodeChecks
    (hnodes : ∀ p < 64, ∀ i < 32, ∃ out, SolveBallNodeChecks p i out)
    {S₀ : Fin 3 → Polynomial ℝ}
    (hS₀ : ∀ (i : Fin 3) (θ : ℝ), HasFrequencyBudget
      (fun β ↦ (auxiliaryTablePartTrig (23187 / 100000) i).eval β θ) (S₀ i))
    {B D η : ℝ}
    (hB₀ : blockRadialBound (fun c : Fin 25 ↦ columnZero S₀ c) 0 25 64 ≤ B)
    (hB₁ : blockRadialBound (fun c : Fin 25 ↦ columnZero S₀ c) 25 25 64 ≤ B)
    (hD₀ : blockRadialBound (fun c : Fin 25 ↦ columnZero S₀ c) 0 25 1 ≤ D)
    (hD₁ : blockRadialBound (fun c : Fin 25 ↦ columnZero S₀ c) 25 25 1 ≤ D)
    (hη : panelRemainder 64 B D ≤ η) {Z R₀ R₁ : ℝ} (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁)
    (hZ : ∑ p ∈ range 64, ∑ i : Fin 32,
      panelRuleWeight 64 p i * nodeRoundErr (solveBallShift p) ≤ Z)
    (hρ₀ : ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i *
      solveRho (gramNodeU p i) (gramNodeV 64 i) (solveBallShift p) (Nat.pow 2 231)
        (Nat.pow 2 231) (Nat.pow 2 48) (Nat.pow 2 10) 0 ^ 2 ≤ R₀ ^ 2)
    (hρ₁ : ∀ k : ℕ, 0 < k → ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i *
      solveRho (gramNodeU p i) (gramNodeV 64 i) (solveBallShift p) (Nat.pow 2 231)
        (Nat.pow 2 231) (Nat.pow 2 48) (Nat.pow 2 10) k ^ 2 ≤ R₁ ^ 2)
    (E : ℕ → ℕ → ℝ)
    (hE₁ : ∀ j : Fin 25, panelGramError
        (32 * (∑ p ∈ range 64, (solvePanelScale p : ℝ)) * (6 * 4 ^ 2 + sectorQRE 4) / 2 ^ 65)
        Z R₀ R₁ (panelGramValue solvePanelScale 64 30 solveBallOut 0 0)
        (panelGramValue solvePanelScale 64 30 solveBallOut (solveEntry j) (solveEntry j)) +
      2 * π * η ≤ E 0 (solveEntry j))
    (hE₂ : ∀ j : Fin 25, panelGramError
        (32 * (∑ p ∈ range 64, (solvePanelScale p : ℝ)) * (6 * 4 ^ 2 + sectorQRE 4) / 2 ^ 65)
        Z R₁ R₁ (panelGramValue solvePanelScale 64 30 solveBallOut (solveEntry j) (solveEntry j))
        (panelGramValue solvePanelScale 64 30 solveBallOut 25 25) +
      2 * π * η ≤ E (solveEntry j) 25)
    {P : ℝ}
    (hP : P ≤ ∑ j, ((centerC j : ℚ) : ℝ) * (2 ^ 54 / (oddK6Lam j : ℝ) *
          (panelGramValue solvePanelScale 64 30 solveBallOut 0 (solveEntry j) -
            panelGramValue solvePanelScale 64 30 solveBallOut (solveEntry j) 25)) -
        ∑ j, |((centerC j : ℚ) : ℝ)| * (2 ^ 54 / (oddK6Lam j : ℝ) *
          (E 0 (solveEntry j) + E (solveEntry j) 25))) :
    P ≤ ∑ j, ((centerC j : ℚ) : ℝ) *
      ∫ y, ⟪auxiliaryTablePart (23187 / 100000) y, qOdd j y⟫ := by
  have hS : ∀ (c : Fin 25) (i : Fin 3) (θ : ℝ), HasFrequencyBudget
      (fun β ↦ (columnZero (auxiliaryTablePartTrig (23187 / 100000)) c i).eval β θ)
      (columnZero S₀ c i) := fun c i θ ↦ hasFrequencyBudget_columnZero hS₀ c i θ
  have h25 : (0 : ℕ) < 25 := by norm_num
  have hb₀ : ∀ (j : Fin 25) (n : ℕ),
      blockRadialBound (fun c : Fin 25 ↦ columnZero S₀ c) 0 (solveEntry j) n =
        blockRadialBound (fun c : Fin 25 ↦ columnZero S₀ c) 0 25 n := fun j n ↦
    (blockRadialBound_columnZero_zero S₀ (solveEntry_pos j) n).trans
      (blockRadialBound_columnZero_zero S₀ h25 n).symm
  have hb₁ : ∀ (j : Fin 25) (n : ℕ),
      blockRadialBound (fun c : Fin 25 ↦ columnZero S₀ c) (solveEntry j) 25 n =
        blockRadialBound (fun c : Fin 25 ↦ columnZero S₀ c) 25 25 n := fun j n ↦
    (blockRadialBound_columnZero_of_pos S₀ (solveEntry_pos j) h25 n).trans
      (blockRadialBound_columnZero_of_pos S₀ h25 h25 n).symm
  refine le_sum_centerC_mul_integral_inner_auxiliaryTablePart_qOdd (23187 / 100000)
    (panelGramValue solvePanelScale 64 30 solveBallOut) E (fun j ↦ ?_) (fun j ↦ ?_) hP
  · exact (abs_integral_ball_inner_blockField_solveColumns_sub_panelGramValue_le hnodes
      (S := fun c : Fin 25 ↦ columnZero S₀ c) hS (a := 0) (b := solveEntry j) (Nat.zero_le _)
      (lt_of_le_of_lt (solveEntry_le j) (by norm_num)) ((hb₀ j 64).le.trans hB₀)
      ((hb₀ j 1).le.trans hD₀) hη hR₀ hR₁ hZ hρ₀ (hρ₁ _ (solveEntry_pos j))).trans (hE₁ j)
  · exact (abs_integral_ball_inner_blockField_solveColumns_sub_panelGramValue_le hnodes
      (S := fun c : Fin 25 ↦ columnZero S₀ c) hS (a := solveEntry j) (b := 25)
      (solveEntry_le j) (by norm_num) ((hb₁ j 64).le.trans hB₁) ((hb₁ j 1).le.trans hD₁) hη
      hR₁ hR₁ hZ (hρ₁ _ (solveEntry_pos j)) (hρ₁ 25 h25)).trans (hE₂ j)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
