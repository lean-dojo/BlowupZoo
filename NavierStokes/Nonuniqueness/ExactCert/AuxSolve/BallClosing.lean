/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallEnclosure
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeErrors
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.SolveBudgetNumbers
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.ResidualFromPairing
import Mathlib.Tactic.NormNum

/-!
# The residual of the solve from the checks of the nodes and three facts about the totals

## Motivation

The residual of the solve of the trial of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
pp. 39 and 43) follows from one lower bound of the pairing sum `∑_j c⁰_j ⟨T⁰, q_j⟩`
(`ResidualFromPairing.lean`), and the pairing sum has a lower bound from the checks of the
`2048` nodes of the ball family, a budget of the tables of `T⁰`, two bounds of derivatives of
radial functions, the remainder of the rule, three sums of node errors and errors of the 50
pairs (`BallEnclosure.lean`). Which of these can be closed before the node family is complete,
and what is then left to read from the totals of the family?

## The idea

In a block whose column `0` alone has a table, the bound of the derivative of order `n` of the
radial function of a pair is a sum of four parts, and the parts at the budget `0` vanish. So
the bound of a pair `(0, b)` with `b ≥ 1` is the part "modes times table" of the budget of the
table plus the part "modes times modes", and the bound of a pair without the entry `0` is the
part "modes times modes" alone.

For the tables of `T⁰` the part "modes times table" is at most `11 · 10^130` at the order `64`
and `11 · 10^14` at the order `1` (`SolveBudgetNumbers.lean`), and the part "modes times modes"
is at most `10^120` and `10^13` (`BlockRadial.lean`, with the amplitude `1030`). So `12 · 10^130`
and `12 · 10^14` bound the derivatives of the orders `64` and `1` of every pair but `(0, 0)`.
The remainder of the rule with `64` panels divides the bound of the order `64` by `64!` and by
`4^65`: with these two numbers it is `5.6 · 10⁻¹⁴`, below `10⁻¹³`.

The error of the rule for a pair has the three sums of the node errors, which are closed
numbers (`BallNodeErrors.lean`), and the square roots of the two diagonal values of the pair.
With caps `4096` of the diagonal value of the entry `0` and `96` of the others, the error of
each of the 50 pairs is below `10⁻⁶`. The cap `96` has little room: the largest of the `25`
values is that of the entry `25`, the field `Q ψ̄_0`, which is `95.3867` in the total of the
Gram family of the odd sector (`November.oddQTotalLit`); the next is `37.92`. The centres
over the eigenvalues add up to at most `18` in absolute value, one check of rational numbers,
so the 50 errors move the pairing sum by at
most `18 · 2 · 10⁻⁶ < 10⁻⁴`. What is left is the checks of the nodes, the two caps, and one
inequality between the values of the pairs.

## Main results

* `OddBall.tableTableBound_zero_right`, `OddBall.modeTableBound_zero` (scope: all budgets, row
  budgets, rates, amplitudes and orders): the parts "table times table" and "modes times
  table" of the bound of a radial function vanish at the budget `0`.
* `blockRadialBound_columnZero_zero_eq`, `blockRadialBound_columnZero_of_pos_eq`,
  `blockRadialBound_columnZero_le` (scope: all budgets `S₀` of the one table, all entries
  `b ≥ 1`, all orders): the bound of a pair of a block with one table in two parts, in one
  part, and from bounds of the two parts.
* `blockRadialBound_auxiliaryTablePartCaps_64_le`, `blockRadialBound_auxiliaryTablePartCaps_one_le`
  (one example, the tables of `T⁰` of the November data; all pairs `(a, b)` with `b ≥ 1`):
  the bounds `12 · 10^130` and `12 · 10^14`.
* `panelRemainder_auxiliaryTablePartCaps_le` (the same example, the rule with `64` panels):
  the remainder of the rule at these two numbers is at most `10⁻¹³`.
* `sum_solvePanelScale_le`, `solveGramDelta_le` (the scales of the family): the scales of the
  panels add up to at most `64 · 4^8`, and the first argument of the error of a pair is at
  most `10⁻⁹`.
* `panelGramError_solve_add_le` (one example, the numbers of the family; all diagonal values
  up to the caps): the error of a pair with the remainder is at most `10⁻⁶`.
* `centerEigenWeightSum` (a definition that the kernel evaluates), `centerEigenWeightSum_le`,
  `sum_abs_centerC_mul_le` (one example, the stored centres and eigenvalues):
  `∑_j |c⁰_j| / λ̄_j ≤ 18`.
* `integral_norm_sq_auxiliaryResidual_sub_smul_le_of_ballTotals` (one example, the November
  data; conditional on the checks of the `2048` nodes, on the two caps of the diagonal values
  and on one inequality between the values of the pairs): `‖Z - η w̄‖² ≤ 46 / 10⁴`.

## Relations

Uses `OddBall.tableTableBound`, `modeTableBound`, `modeTableMoment`
(`Exact/OddBall/RadialBound.lean`), `PDE.Analysis.budgetMoment_zero`, `budgetWeightedSum_zero`
(staged); `blockRadialBound_columnZero_zero`, `blockRadialBound_columnZero_of_pos`,
`le_sum_centerC_mul_integral_inner_auxiliaryTablePart_qOdd_of_solveBallNodeChecks`
(`BallEnclosure.lean`); `OddBall.modeTableBound_auxiliaryTablePartCaps_64_le`, `…_one_le`
(`SolveBudgetNumbers.lean`); `OddPrograms.hasFrequencyBudget_eval_auxiliaryTablePartTrig`,
`abs_massWeight_le` (`SolveBudgetRows.lean`); `OddBall.modeModeBound_oddRowBudget_64_le`,
`…_one_le`, `oddAmplitude` (`ExactCert/OddBall/BlockRadial.lean`); `BallRule.panelRemainder`,
`panelGramError`, `panelGramError_mono`, `panelGramError_le_of_sqrt_le`
(`Exact/BallRule/PanelRule.lean`); `OddBall.sectorQRE_four_le`
(`ExactCert/OddBall/NodeEnclosure.lean`); `solvePanelScale_cast` and the three sums of the node
errors (`BallNodeErrors.lean`); `solveBallShift_le` (`BallBlock.lean`); `November.oddK6Lam`
(`ExactCert/Capture/Odd/Vectors.lean`), `OddMatrix.centerC`
(`ExactCert/OddMatrix/AuxiliaryData.lean`);
`integral_norm_sq_auxiliaryResidual_sub_smul_le_of_le_pairingSum` (`ResidualFromPairing.lean`).
The two statements about the budget `0` are general and belong in
`Exact/OddBall/RadialBound.lean`. The factorial `64!` is evaluated as in level 8's
`Ball.gram_remainder_constant_le` (`Ball/QGram/GramRemainder.lean`): by `rfl` against its
decimal numeral, and the inequality between rational numbers by `norm_num`. The sum of the
weights of the centres is checked as `centerGramBound_le` is (`GramCheck.lean`).
`BallTotalClosing.lean` applies the last statement
(`integral_norm_sq_auxiliaryResidual_sub_smul_le_of_total`): three tests of a total of the
family give its three hypotheses about the values of the pairs.

## What stays open

The last statement is conditional on three hypotheses that need the node family: the checks
of the `2048` nodes (`solveBallNodeChecks_of_lt` of the generated `BallTotals.lean`), the caps
`4096` and `96` of the diagonal values, and the inequality
`148.3638 + 10⁻⁴ ≤ ∑_j c⁰_j (2^54 / oddK6Lam j) (V 0 e_j - V e_j 25)` between the values of the
pairs, which are read from the totals of the family. No number is sharp: the errors are far
below the room `10⁻⁴`. (4.87) and `OddMatrix.AuxiliaryEnclosures.solveResidual` are not proved
here.
-/

@[expose] public noncomputable section

open MeasureTheory Real Finset
open PDE.Analysis (bandPoly budgetMoment_zero budgetWeightedSum_zero)
open NavierStokes.Nonuniqueness.Exact.Forcing (sectorQRE sectorQRE_nonneg)
open NavierStokes.Nonuniqueness.Exact.OddBall NavierStokes.Nonuniqueness.Exact.BallRule
open NavierStokes.Nonuniqueness.Exact.OddPrograms (auxiliaryTablePartCaps
  hasFrequencyBudget_eval_auxiliaryTablePartTrig abs_massWeight_le)
open NavierStokes.Nonuniqueness.Exact.OddMatrix (centerC)
open NavierStokes.Nonuniqueness.Exact.November (auxiliaryResidual rawAuxiliary oddK6Lam)

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-! ### The parts of the bound of a radial function at the budget `0` -/

/-- **The part "table times table" vanishes when one budget is `0`**: for all budgets `S` and
every order `n`, `tableTableBound S 0 n = 0`. The product of a budget with `0` is `0`, and the
moment of the zero budget is `0` (`PDE.Analysis.budgetMoment_zero`). The statement belongs in
`Exact/OddBall/RadialBound.lean`. -/
theorem tableTableBound_zero_right (S : Fin 3 → Polynomial ℝ) (n : ℕ) :
    tableTableBound S 0 n = 0 := by
  unfold tableTableBound
  simp only [Pi.zero_apply, mul_zero, budgetMoment_zero, Finset.sum_const_zero]

/-- **The part "modes times table" vanishes at the budget `0`**: for all row budgets `qw`, every
rate `ρ₀`, amplitude `A` and order `n`, `modeTableBound qw ρ₀ A 0 n = 0`. The weighted sum of the
zero budget is `0` (`PDE.Analysis.budgetWeightedSum_zero`). The statement belongs in
`Exact/OddBall/RadialBound.lean`. -/
theorem modeTableBound_zero {M : ℕ} (qw : Fin M → ℝ) (ρ₀ A : ℝ) (n : ℕ) :
    modeTableBound qw ρ₀ A 0 n = 0 := by
  unfold modeTableBound modeTableMoment
  simp only [Pi.zero_apply, budgetWeightedSum_zero, Finset.sum_const_zero, mul_zero]

end NavierStokes.Nonuniqueness.Exact.OddBall

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

/-! ### The bounds of the derivatives of the radial functions of the pairs -/

/-- **The bound of a pair with the entry `0` in two parts**, for a block whose column `0` alone
has a table, with the budgets `S₀`: for every entry `b ≥ 1` and every order `n`,
`blockRadialBound` of the pair `(0, b)` is the part "modes times table" of `S₀` plus the part
"modes times modes". It is `blockRadialBound_columnZero_zero` without the two parts at the
budget `0`. -/
theorem blockRadialBound_columnZero_zero_eq (S₀ : Fin 3 → Polynomial ℝ) {b : ℕ} (hb : 0 < b)
    (n : ℕ) :
    blockRadialBound (fun c : Fin 25 ↦ columnZero S₀ c) 0 b n =
      modeTableBound oddRowBudget oddRate oddAmplitude S₀ n +
        modeModeBound oddRowBudget oddRateSum oddAmplitude oddAmplitude n := by
  rw [blockRadialBound_columnZero_zero S₀ hb]
  simp only [tableTableBound_zero_right, modeTableBound_zero, zero_add, add_zero]

/-- **The bound of a pair without the entry `0` is the part "modes times modes"**, for a block
whose column `0` alone has a table: for all entries `a ≥ 1`, `b ≥ 1` and every order `n`. It is
`blockRadialBound_columnZero_of_pos` without the three parts at the budget `0`. -/
theorem blockRadialBound_columnZero_of_pos_eq (S₀ : Fin 3 → Polynomial ℝ) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    blockRadialBound (fun c : Fin 25 ↦ columnZero S₀ c) a b n =
      modeModeBound oddRowBudget oddRateSum oddAmplitude oddAmplitude n := by
  rw [blockRadialBound_columnZero_of_pos S₀ ha hb]
  simp only [tableTableBound_zero_right, modeTableBound_zero, zero_add]

/-- **The bound of every pair but `(0, 0)` from bounds of two parts**, for a block whose column
`0` alone has a table, with the budgets `S₀`: if the part "modes times table" of `S₀` at the
order `n` is at most `M ≥ 0` and the part "modes times modes" at most `G`, then for every entry
`a` and every entry `b ≥ 1`, `blockRadialBound` of the pair `(a, b)` at the order `n` is at
most `M + G`. -/
theorem blockRadialBound_columnZero_le {S₀ : Fin 3 → Polynomial ℝ} {n : ℕ} {M G : ℝ}
    (hM : modeTableBound oddRowBudget oddRate oddAmplitude S₀ n ≤ M)
    (hG : modeModeBound oddRowBudget oddRateSum oddAmplitude oddAmplitude n ≤ G) (hM0 : 0 ≤ M)
    (a : ℕ) {b : ℕ} (hb : 0 < b) :
    blockRadialBound (fun c : Fin 25 ↦ columnZero S₀ c) a b n ≤ M + G := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [blockRadialBound_columnZero_zero_eq S₀ hb]
    exact add_le_add hM hG
  · rw [blockRadialBound_columnZero_of_pos_eq S₀ ha hb]
    exact hG.trans (le_add_of_nonneg_left hM0)

/-- **The derivatives of order `64` of the radial functions of the pairs of the block of the
solve are at most `12 · 10^130`**: for the budgets `bandPoly 64 (auxiliaryTablePartCaps i)` of
the tables of `T⁰`, every entry `a` and every entry `b ≥ 1`, `blockRadialBound` of the pair
`(a, b)` at the order `64` is at most `12 · 10^130`. The part "modes times table" is at most
`11 · 10^130` and the part "modes times modes" at most `3 · 32² · 1030² · 45 · 10^108`, which is
below `10^120`. -/
theorem blockRadialBound_auxiliaryTablePartCaps_64_le (a : ℕ) {b : ℕ} (hb : 0 < b) :
    blockRadialBound (fun c : Fin 25 ↦
        columnZero (fun i : Fin 3 ↦ bandPoly 64 (auxiliaryTablePartCaps i)) c) a b 64 ≤
      12 * 10 ^ 130 := by
  have hG : modeModeBound oddRowBudget oddRateSum oddAmplitude oddAmplitude 64 ≤ 10 ^ 120 := by
    refine modeModeBound_oddRowBudget_64_le.trans ?_
    unfold oddAmplitude
    norm_num
  exact (blockRadialBound_columnZero_le modeTableBound_auxiliaryTablePartCaps_64_le hG
    (by norm_num) a hb).trans (by norm_num)

/-- **The first derivatives of the radial functions of the pairs of the block of the solve are
at most `12 · 10^14`**: for the budgets `bandPoly 64 (auxiliaryTablePartCaps i)` of the tables
of `T⁰`, every entry `a` and every entry `b ≥ 1`, `blockRadialBound` of the pair `(a, b)` at the
order `1` is at most `12 · 10^14`. The part "modes times table" is at most `11 · 10^14` and the
part "modes times modes" at most `3 · 32² · 1030² · 2400`, which is below `10^13`. -/
theorem blockRadialBound_auxiliaryTablePartCaps_one_le (a : ℕ) {b : ℕ} (hb : 0 < b) :
    blockRadialBound (fun c : Fin 25 ↦
        columnZero (fun i : Fin 3 ↦ bandPoly 64 (auxiliaryTablePartCaps i)) c) a b 1 ≤
      12 * 10 ^ 14 := by
  have hG : modeModeBound oddRowBudget oddRateSum oddAmplitude oddAmplitude 1 ≤ 10 ^ 13 := by
    refine modeModeBound_oddRowBudget_one_le.trans ?_
    unfold oddAmplitude
    norm_num
  exact (blockRadialBound_columnZero_le modeTableBound_auxiliaryTablePartCaps_one_le hG
    (by norm_num) a hb).trans (by norm_num)

/-! ### The remainder of the rule -/

/-- **The remainder of the rule with `64` panels for the pairs of the block of the solve is at
most `10⁻¹³`**: `panelRemainder 64 B D` at the bounds `B = 12 · 10^130` of the derivative of
order `64` and `D = 12 · 10^14` of the first derivative. Its value is `5.6 · 10⁻¹⁴`: the first
term is `4 D · 10⁻²⁹`, and the second divides `B` by `64!` and by `4^65`. The factorial is
evaluated against its decimal numeral, and the inequality is one between rational numbers. -/
theorem panelRemainder_auxiliaryTablePartCaps_le :
    panelRemainder 64 (12 * 10 ^ 130) (12 * 10 ^ 14) ≤ 1 / 10 ^ 13 := by
  have hf : (2 * 32).factorial =
      126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 :=
    rfl
  unfold panelRemainder
  rw [hf]
  norm_num

/-! ### The scales of the panels and the first argument of the error of a pair -/

/-- **The scales of the `64` panels add up to at most `64 · 4^8`**: every scale
`4 ^ solveBallShift p` is at most `4^8`. The sum is `66526`; the crude bound is enough for the
error of a pair. -/
theorem sum_solvePanelScale_le : ∑ p ∈ range 64, (solvePanelScale p : ℝ) ≤ 64 * 4 ^ 8 := by
  have h : ∀ p ∈ range 64, (solvePanelScale p : ℝ) ≤ 4 ^ 8 := fun p _ ↦ by
    rw [solvePanelScale_cast]
    exact pow_le_pow_right₀ (by norm_num) (solveBallShift_le p)
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  exact hs.trans (le_of_eq (by norm_num))

/-- **The first argument of the error of a pair of the block of the solve is at most `10⁻⁹`**:
the number `32 (∑ₚ solvePanelScale p) (6 · 4² + sectorQRE 4) / 2 ^ 65`, the bound of the values
of the pairs at the nodes times the distance of the integer weights from the weights of the
rule. The scales add up to at most `64 · 4^8` and `sectorQRE 4 ≤ 34 / 10^13`; the value of the
bound is `3.5 · 10⁻¹⁰`. -/
theorem solveGramDelta_le :
    32 * (∑ p ∈ range 64, (solvePanelScale p : ℝ)) * (6 * 4 ^ 2 + sectorQRE 4) / 2 ^ 65 ≤
      1 / 10 ^ 9 := by
  have hT : 6 * 4 ^ 2 + sectorQRE 4 ≤ 6 * 4 ^ 2 + 34 / 10 ^ 13 :=
    add_le_add le_rfl sectorQRE_four_le
  have hT0 : (0 : ℝ) ≤ 6 * 4 ^ 2 + sectorQRE 4 :=
    add_nonneg (by norm_num) (sectorQRE_nonneg (by norm_num))
  have hS : 32 * (∑ p ∈ range 64, (solvePanelScale p : ℝ)) ≤ 32 * (64 * 4 ^ 8) :=
    mul_le_mul_of_nonneg_left sum_solvePanelScale_le (by norm_num)
  have hnum := mul_le_mul hS hT hT0 (by norm_num : (0 : ℝ) ≤ 32 * (64 * 4 ^ 8))
  refine (div_le_div_of_nonneg_right hnum (by norm_num)).trans ?_
  norm_num

/-! ### One closed error for the 50 pairs -/

/-- **One closed error for the pairs of the block of the solve: `10⁻⁶`.** Let `Va ≤ 4096` and
`Vb ≤ 96` be the diagonal values of the two entries of a pair, and let the first entry have
the sum of squared errors `Ra²` with `0 ≤ Ra ≤ 56 / 10^10`, the second `(123 · 25 / 10^13)²`.
Then the error of the rule over the nodes for the pair, with the rounding sum
`14969 · 34 / 10^13` and the remainder `10⁻¹³`, is at most `10⁻⁶`:

`panelGramError δ Z Ra R₁ Va Vb + 2π · 10⁻¹³ ≤ 10⁻⁶`.

The first argument `δ` is at most `10⁻⁹`, the two square roots are at most `65` and `10`,
`π ≤ 4`, and the bound that results is `2.42 · 10⁻⁷`. The pair `(0, e)` has `Ra = 56 / 10^10`,
and the pair `(e, 25)` has `Ra = 123 · 25 / 10^13`, which is smaller. -/
theorem panelGramError_solve_add_le {Ra Va Vb : ℝ} (hRa0 : 0 ≤ Ra) (hRa : Ra ≤ 56 / 10 ^ 10)
    (hVa : Va ≤ 4096) (hVb : Vb ≤ 96) :
    panelGramError
        (32 * (∑ p ∈ range 64, (solvePanelScale p : ℝ)) * (6 * 4 ^ 2 + sectorQRE 4) / 2 ^ 65)
        (14969 * (34 / 10 ^ 13)) Ra (123 * (25 / 10 ^ 13)) Va Vb + 2 * π * (1 / 10 ^ 13) ≤
      1 / 10 ^ 6 := by
  have hmono := panelGramError_mono solveGramDelta_le (le_refl (14969 * (34 / 10 ^ 13) : ℝ))
    hRa0 hRa (by norm_num : (0 : ℝ) ≤ 123 * (25 / 10 ^ 13))
    (le_refl (123 * (25 / 10 ^ 13) : ℝ)) hVa hVb
  have hs0 : √((4096 : ℝ) + 1 / 10 ^ 9 + 14969 * (34 / 10 ^ 13)) ≤ 65 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs1 : √((96 : ℝ) + 1 / 10 ^ 9 + 14969 * (34 / 10 ^ 13)) ≤ 10 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcl := panelGramError_le_of_sqrt_le (δ := 1 / 10 ^ 9) (Z := 14969 * (34 / 10 ^ 13))
    (Ra := 56 / 10 ^ 10) (Rb := 123 * (25 / 10 ^ 13)) (by norm_num) (by norm_num) hs0 hs1
  have hπ : 2 * π * (1 / 10 ^ 13) ≤ 2 * 4 * (1 / 10 ^ 13) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Real.pi_le_four (by norm_num))
      (by norm_num)
  refine (add_le_add (hmono.trans hcl) hπ).trans ?_
  norm_num

/-! ### The weights of the centres -/

/-- **The sum of the weights of the centres**, a rational number: `∑_j |c⁰_j| · 2^54 / oddK6Lam j`,
the absolute values of the stored centres over the retained odd eigenvalues
`λ̄_j = oddK6Lam j / 2^54`. An error `ε` of each of the 25 pairings `⟨T⁰, Q ψ̄_j⟩` moves the
pairing sum by at most this number times `ε`. -/
def centerEigenWeightSum : ℚ := ∑ j : Fin 25, |centerC j| * (2 ^ 54 / (oddK6Lam j : ℚ))

/-- The sum of the weights of the centres is at most `18`: a kernel check of the stored centres
and of the stored numerators of the eigenvalues. Its float value is `17.7`. -/
theorem centerEigenWeightSum_le : centerEigenWeightSum ≤ 18 := by
  cega

/-- **`∑_j |c⁰_j| / λ̄_j ≤ 18`**, in the form of the second sum of the lower bound of the pairing
sum: `∑_j |c⁰_j| (2^54 / oddK6Lam j) ≤ 18` in real numbers, from the kernel check
`centerEigenWeightSum_le`. -/
theorem sum_abs_centerC_mul_le :
    ∑ j, |((centerC j : ℚ) : ℝ)| * (2 ^ 54 / (oddK6Lam j : ℝ)) ≤ 18 := by
  have h : ((centerEigenWeightSum : ℚ) : ℝ) ≤ ((18 : ℚ) : ℝ) :=
    Rat.cast_le.mpr centerEigenWeightSum_le
  unfold centerEigenWeightSum at h
  push_cast at h
  exact h

/-! ### The residual of the solve from the totals of the family -/

/-- **The residual of the solve of the trial from the checks of the nodes and three facts about
the totals of the ball family.** Let `V a b = panelGramValue solvePanelScale 64 30 solveBallOut a b`
be the value of the pair `(a, b)` of entries of the block of the solve, read from the outputs of
the `2048` nodes of the rule with `64` panels. If every node has its checks, the diagonal value
of the entry `0` is at most `4096`, those of the entries `1` to `25` are at most `96`, and

`148.3638 + 10⁻⁴ ≤ ∑_j c⁰_j (2^54 / oddK6Lam j) (V 0 e_j - V e_j 25)`, `e_j = solveEntry j`,

then `‖Z - η w̄‖² ≤ 46 / 10⁴` at `η = 23187 / 100000`: the field `solveResidual` of
`OddMatrix.AuxiliaryEnclosures`. Every other hypothesis of
`le_sum_centerC_mul_integral_inner_auxiliaryTablePart_qOdd_of_solveBallNodeChecks` is
discharged here: the budget of the tables of `T⁰`, the bounds `12 · 10^130` and `12 · 10^14` of
the derivatives, the remainder `10⁻¹³`, the three sums of the node errors, and the error
`10⁻⁶` of each of the 50 pairs. The errors move the pairing sum by at most `18 · 2 · 10⁻⁶`,
which is below `10⁻⁴`, and `integral_norm_sq_auxiliaryResidual_sub_smul_le_of_le_pairingSum`
gives the residual from `148.3638 ≤ ∑_j c⁰_j ⟨T⁰, q_j⟩`. -/
theorem integral_norm_sq_auxiliaryResidual_sub_smul_le_of_ballTotals
    (hnodes : ∀ p < 64, ∀ i < 32, ∃ out, SolveBallNodeChecks p i out)
    (hV₀ : panelGramValue solvePanelScale 64 30 solveBallOut 0 0 ≤ 4096)
    (hV₁ : ∀ k : ℕ, 0 < k → k ≤ 25 →
      panelGramValue solvePanelScale 64 30 solveBallOut k k ≤ 96)
    (hP : (1483638 / 10 ^ 4 : ℝ) + 1 / 10 ^ 4 ≤ ∑ j, ((centerC j : ℚ) : ℝ) *
      (2 ^ 54 / (oddK6Lam j : ℝ) *
        (panelGramValue solvePanelScale 64 30 solveBallOut 0 (solveEntry j) -
          panelGramValue solvePanelScale 64 30 solveBallOut (solveEntry j) 25))) :
    ∫ x, ‖auxiliaryResidual (fun j ↦ ((centerC j : ℚ) : ℝ)) x -
      (23187 / 100000 : ℝ) • rawAuxiliary.cartesianVelocity x‖ ^ 2 ≤ 46 / 10 ^ 4 := by
  have h25 : (0 : ℕ) < 25 := by norm_num
  have he : ∑ j, |((centerC j : ℚ) : ℝ)| *
        (2 ^ 54 / (oddK6Lam j : ℝ) * (1 / 10 ^ 6 + 1 / 10 ^ 6)) =
      (∑ j, |((centerC j : ℚ) : ℝ)| * (2 ^ 54 / (oddK6Lam j : ℝ))) *
        (1 / 10 ^ 6 + 1 / 10 ^ 6) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
  have h18 : (∑ j, |((centerC j : ℚ) : ℝ)| * (2 ^ 54 / (oddK6Lam j : ℝ))) *
      (1 / 10 ^ 6 + 1 / 10 ^ 6) ≤ 1 / 10 ^ 4 :=
    (mul_le_mul_of_nonneg_right sum_abs_centerC_mul_le (by norm_num)).trans (by norm_num)
  have hlast : (1483638 / 10 ^ 4 : ℝ) ≤
      ∑ j, ((centerC j : ℚ) : ℝ) * (2 ^ 54 / (oddK6Lam j : ℝ) *
          (panelGramValue solvePanelScale 64 30 solveBallOut 0 (solveEntry j) -
            panelGramValue solvePanelScale 64 30 solveBallOut (solveEntry j) 25)) -
        ∑ j, |((centerC j : ℚ) : ℝ)| *
          (2 ^ 54 / (oddK6Lam j : ℝ) * (1 / 10 ^ 6 + 1 / 10 ^ 6)) := by
    rw [he]
    exact le_sub_iff_add_le.mpr ((add_le_add le_rfl h18).trans hP)
  exact integral_norm_sq_auxiliaryResidual_sub_smul_le_of_le_pairingSum
    (le_sum_centerC_mul_integral_inner_auxiliaryTablePart_qOdd_of_solveBallNodeChecks hnodes
      (S₀ := fun i : Fin 3 ↦ bandPoly 64 (auxiliaryTablePartCaps i))
      (fun i θ ↦ hasFrequencyBudget_eval_auxiliaryTablePartTrig abs_massWeight_le i θ)
      (blockRadialBound_auxiliaryTablePartCaps_64_le 0 h25)
      (blockRadialBound_auxiliaryTablePartCaps_64_le 25 h25)
      (blockRadialBound_auxiliaryTablePartCaps_one_le 0 h25)
      (blockRadialBound_auxiliaryTablePartCaps_one_le 25 h25)
      panelRemainder_auxiliaryTablePartCaps_le (by norm_num) (by norm_num)
      sum_panelRuleWeight_mul_nodeRoundErr_solveBallShift_le
      sum_panelRuleWeight_mul_solveRho_zero_sq_le
      (fun k hk ↦ sum_panelRuleWeight_mul_solveRho_sq_le_of_pos hk) (fun _ _ ↦ 1 / 10 ^ 6)
      (fun j ↦ panelGramError_solve_add_le (Ra := 56 / 10 ^ 10) (by norm_num) le_rfl hV₀
        (hV₁ _ (solveEntry_pos j) (solveEntry_le j)))
      (fun j ↦ panelGramError_solve_add_le (Ra := 123 * (25 / 10 ^ 13)) (by norm_num)
        (by norm_num) ((hV₁ _ (solveEntry_pos j) (solveEntry_le j)).trans (by norm_num))
        (hV₁ 25 h25 le_rfl))
      hlast)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
