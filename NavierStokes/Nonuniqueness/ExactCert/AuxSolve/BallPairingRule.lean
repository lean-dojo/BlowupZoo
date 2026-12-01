/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallBlockPairs
public import NavierStokes.Nonuniqueness.Exact.AuxSolve.Reduction
public import NavierStokes.Nonuniqueness.Exact.OddBall.RadialBound
public import NavierStokes.Nonuniqueness.Exact.Ball.MatrixProblem
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.OddValues
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.AuxiliaryData
public import NavierStokes.Nonuniqueness.Ball.QGram.TableRounding
public import Upstream.PDEAtlas.Analysis.Scalar.WeightedSumEnclosure
import Mathlib.Tactic.Linarith

/-!
# The pairing sum of the solve from below, from enclosures of pairs of the block on the ball

## Motivation

The residual of the solve of the trial of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
pp. 39 and 43) follows from three norms and one lower bound `P ≤ ∑_j c⁰_j ⟨T⁰, q_j⟩` of a sum of
25 pairings of the table part `T⁰` of the residual with the fields `q_j = (λ̄_j)⁻¹ Q ψ̄_j`
(`ResidualClosing.lean`). Each pairing is `(λ̄_j)⁻¹` times an integral over the ball of radius
`32`, and that integral is the difference of the integrals of two pairs of entries of the
block of the solve (`BallBlockPairs.lean`). The rule over the ball encloses the integral of a
pair of entries by a number read from the node family. Which lower bound of the pairing sum
follows from such enclosures?

## The idea

Let `X_k` be the entries of the block of the solve for a field `G`, and `e_j` the entry whose
field is `Q ψ̄_j`. If the integrals over the ball of `⟨X_0, X_{e_j}⟩` and of `⟨X_{e_j}, X_25⟩`
are within `E_1`, `E_2` of numbers `V_1`, `V_2`, then the integral of `⟨Q ψ̄_j, G⟩` is within
`E_1 + E_2` of `V_1 - V_2`. The eigenvalue `λ̄_j` is positive, so the pairing `⟨G, q_j⟩` is
within `(λ̄_j)⁻¹ (E_1 + E_2)` of `(λ̄_j)⁻¹ (V_1 - V_2)`. A weighted sum of numbers known within
errors is within the sum of the absolute weights times the errors of the weighted sum of the
centres, whatever the signs of the weights; the lower half of this is the bound.

## Main results

* `isTableField_solveColumns`, `hasFrequencyBudget_columnZero` (scope: all fields `G` known
  through tables `p` at any scale and with any parities, all budgets of the tables, all
  columns): the columns of the block of the solve are known through the tables `columnZero p`,
  which have the budgets `columnZero S`. These are what a rule over the ball asks of the fields
  of a block.
* `abs_setIntegral_inner_Q_oddPsiFun_sub_le` (scope: all square integrable `G`, all `j < 25`,
  all numbers): the integral over the ball of `⟨Q ψ̄_j, G⟩` from enclosures of the two pairs.
* `abs_integral_inner_qOdd_sub_le` (scope: all fields `G`, all `j < 25`, all numbers): the
  pairing `∫ ⟨G, q_j⟩` from an enclosure of the integral over the ball of `⟨Q ψ̄_j, G⟩`. With
  the previous result it encloses each pairing of the sum in the hypothesis `hP` of
  `November.integral_norm_sq_auxiliaryResidual_sub_smul_le`.
* `le_sum_mul_integral_inner_qOdd` (scope: all square integrable `G`, all real weights, all
  values `V a b` and errors `E a b` of the pairs): the weighted sum of the 25 pairings from
  below.
* `le_sum_centerC_mul_integral_inner_auxiliaryTablePart_qOdd` (one example, the November data:
  the field `T⁰` at every mass weight `η` and the stored centres; all values `V`, errors `E`
  and numbers `P`): the hypothesis `hP` of
  `integral_norm_sq_auxiliaryResidual_sub_smul_le_of_norms_of_le_pairingSum` from an inequality
  between numbers, with the eigenvalues as exact rationals.
* An `example`: level 8's `Ball.abs_sum_mul_sub_sum_mul_le` is a case of the staged
  `PDE.Analysis.abs_sum_mul_sub_sum_mul_le_sum_abs_mul`.

## Relations

The fields of the block and the algebra of the pairs are not stated again: `solveColumns`,
`solveEntry`, `columnZero` with `columnZero_zero`, `columnZero_of_ne`, `solveColumns_zero`,
`solveColumns_of_ne`, and `setIntegral_inner_Q_oddPsiFun_eq_sub`, which has the integrability
on the ball (`ExactCert/AuxSolve/BallBlockPairs.lean`). Further
`November.integral_inner_qOdd_eq_setIntegral` (`Exact/AuxSolve/BallPairing.lean`),
`November.oddEigenTable_eigenvalue_pos` (`Exact/Ball/MatrixProblem.lean`),
`November.oddEigenTable_eigenvalue_eq` (`ExactCert/Forcing/OddValues.lean`),
`OddBall.hasFrequencyBudget_eval_zero` (`Exact/OddBall/RadialBound.lean`), the staged
`isTableField_zero` and `PDE.Analysis.abs_sum_mul_sub_sum_mul_le_sum_abs_mul`. At the values
`V = panelGramValue c 64 30 out` the enclosures of the pairs have the form of the conclusion of
`BallRule.abs_integral_ball_sub_panelGramValue_le` (`Exact/BallRule/PanelRule.lean`, not
imported here) for the pairing of two entries of a block. `BallEnclosure.lean` uses the
results: `isTableField_solveColumns` and `hasFrequencyBudget_columnZero` give the radial inputs
of the rule over the nodes, and
`le_sum_centerC_mul_integral_inner_auxiliaryTablePart_qOdd_of_solveBallNodeChecks` applies the
last statement to the values and the errors of that rule. The conclusion of the last statement
is the hypothesis `hP` of
`integral_norm_sq_auxiliaryResidual_sub_smul_le_of_norms_of_le_pairingSum`
(`ExactCert/AuxSolve/ResidualClosing.lean`).

## What stays open

The enclosures of the pairs are hypotheses: no rule over the ball is applied here, and no
number is evaluated. The two sums of the bound of the pairing sum are over values and errors
that the node family and the rule give.
-/

@[expose] public noncomputable section

open MeasureTheory Metric
open PDE.Analysis (TrigPoly2 HasFrequencyBudget abs_sum_mul_sub_sum_mul_le_sum_abs_mul)
open PDE.CoordinateSystems.Spherical (IsTableField isTableField_zero)
open NavierStokes.Nonuniqueness.Exact.OddBall (blockField hasFrequencyBudget_eval_zero)
open NavierStokes.Nonuniqueness.Exact.OddMatrix (centerC)
open NavierStokes.Nonuniqueness.Exact.November (Q oddPsiFun qOdd oddEigenTable oddK6Lam
  auxiliaryTablePart isTableField_auxiliaryTablePart integral_inner_qOdd_eq_setIntegral
  oddEigenTable_eigenvalue_pos oddEigenTable_eigenvalue_eq)
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

/-! ### The tables of the columns of the block of the solve -/

/-- **The columns of the block of the solve are known through tables.** If the field `G` is
known through the tables `p`, at any scale and with any parities, then for every column `a` the
field `solveColumns G a` is known through the tables `columnZero p a`: the tables `p` at the
column `0` and the zero tables at the others, where the field is zero. -/
theorem isTableField_solveColumns {κ : ℝ} {e₀ eπ : Fin 3 → Bool} {G : ℝ^3 → ℝ^3} {Dβ Dθ : ℕ}
    {p : Fin 3 → TrigPoly2 Dβ Dθ ℝ} (hG : IsTableField κ e₀ eπ G p) (a : Fin 25) :
    IsTableField κ e₀ eπ (solveColumns G a) (columnZero p a) := by
  by_cases ha : (a : ℕ) = 0
  · rw [ha, columnZero_zero, Fin.val_eq_zero_iff.mp ha, solveColumns_zero]
    exact hG
  · rw [solveColumns_of_ne G ha, columnZero_of_ne p ha]
    exact isTableField_zero κ e₀ eπ Dβ Dθ

/-- **The budgets of the tables of the columns of the block of the solve.** If the tables `p`
have the frequency budgets `S` at every angle, then at every column `a` the tables
`columnZero p a` have the budgets `columnZero S a`: the budgets `S` at the column `0` and the
zero budget of the zero tables at the others. -/
theorem hasFrequencyBudget_columnZero {Dβ Dθ : ℕ} {p : Fin 3 → TrigPoly2 Dβ Dθ ℝ}
    {S : Fin 3 → Polynomial ℝ}
    (hS : ∀ i θ, HasFrequencyBudget (fun β ↦ (p i).eval β θ) (S i)) (a : ℕ) (i : Fin 3)
    (θ : ℝ) :
    HasFrequencyBudget (fun β ↦ (columnZero p a i).eval β θ) (columnZero S a i) := by
  cases a with
  | zero =>
    rw [columnZero_zero, columnZero_zero]
    exact hS i θ
  | succ n =>
    rw [columnZero_of_ne p (Nat.add_one_ne_zero n), columnZero_of_ne S (Nat.add_one_ne_zero n)]
    exact hasFrequencyBudget_eval_zero i θ

/-! ### One pairing from the enclosures of two pairs -/

/-- **The integral over the ball of `⟨Q ψ̄_j, G⟩` from enclosures of two pairs of the block.**
Let `G` be square integrable, `j < 25`, and let `X_k = blockField (solveColumns G) 0 k` be the
entries of the block of the solve, with `e = solveEntry j`. If the integral over the ball of
radius `32` of `⟨X_0, X_e⟩` is within `E₁` of `V₁` and that of `⟨X_e, X_25⟩` within `E₂` of
`V₂`, then the integral of `⟨Q ψ̄_j, G⟩` is within `E₁ + E₂` of `V₁ - V₂`. The integral is the
difference of the two (`setIntegral_inner_Q_oddPsiFun_eq_sub`). -/
theorem abs_setIntegral_inner_Q_oddPsiFun_sub_le {G : ℝ^3 → ℝ^3} (hG : MemLp G 2 volume)
    (j : Fin 25) {V₁ V₂ E₁ E₂ : ℝ}
    (h₁ : |(∫ y in ball (0 : ℝ^3) 32, ⟪blockField (solveColumns G) 0 0 y,
        blockField (solveColumns G) 0 (solveEntry j) y⟫) - V₁| ≤ E₁)
    (h₂ : |(∫ y in ball (0 : ℝ^3) 32, ⟪blockField (solveColumns G) 0 (solveEntry j) y,
        blockField (solveColumns G) 0 25 y⟫) - V₂| ≤ E₂) :
    |(∫ y in ball (0 : ℝ^3) 32, ⟪Q y (oddPsiFun j y), G y⟫) - (V₁ - V₂)| ≤ E₁ + E₂ := by
  obtain ⟨l₁, u₁⟩ := abs_le.mp h₁
  obtain ⟨l₂, u₂⟩ := abs_le.mp h₂
  rw [setIntegral_inner_Q_oddPsiFun_eq_sub j hG, abs_le]
  constructor <;> linarith

/-- **The pairing of a field with `q_j` from an enclosure of the integral over the ball.** For
every field `G` and every `j < 25`: if the integral over the ball of radius `32` of
`⟨Q ψ̄_j, G⟩` is within `δ` of `x`, then the pairing `∫ ⟨G, q_j⟩` over `ℝ³` is within
`(λ̄_j)⁻¹ δ` of `(λ̄_j)⁻¹ x`. The pairing is `(λ̄_j)⁻¹` times the integral over the ball
(`November.integral_inner_qOdd_eq_setIntegral`), and the stored eigenvalue `λ̄_j` is positive.
Nothing is asked of `G`. With `abs_setIntegral_inner_Q_oddPsiFun_sub_le` this encloses a
pairing of the sum in the hypothesis `hP` of
`November.integral_norm_sq_auxiliaryResidual_sub_smul_le` from the enclosures of two pairs of
the block. -/
theorem abs_integral_inner_qOdd_sub_le {G : ℝ^3 → ℝ^3} (j : Fin 25) {x δ : ℝ}
    (h : |(∫ y in ball (0 : ℝ^3) 32, ⟪Q y (oddPsiFun j y), G y⟫) - x| ≤ δ) :
    |(∫ y, ⟪G y, qOdd j y⟫) - (oddEigenTable.eigenvalue j)⁻¹ * x| ≤
      (oddEigenTable.eigenvalue j)⁻¹ * δ := by
  have hν : 0 < (oddEigenTable.eigenvalue j)⁻¹ := inv_pos.mpr (oddEigenTable_eigenvalue_pos j)
  rw [integral_inner_qOdd_eq_setIntegral j G, ← mul_sub, abs_mul, abs_of_pos hν]
  exact mul_le_mul_of_nonneg_left h hν.le

/-! ### The weighted sum of the pairings from below -/

/-- **A weighted sum of the 25 pairings of a field with the fields `q_j`, from below.** Let `G`
be square integrable and `X_k = blockField (solveColumns G) 0 k` the entries of the block of
the solve. For every `j < 25`, with `e_j = solveEntry j`, let the integrals over the ball of
radius `32` of `⟨X_0, X_{e_j}⟩` and of `⟨X_{e_j}, X_25⟩` be within `E 0 e_j` and `E e_j 25` of
`V 0 e_j` and `V e_j 25`. Then for all real weights `w`,

`∑_j w_j (λ̄_j)⁻¹ (V 0 e_j - V e_j 25) - ∑_j |w_j| (λ̄_j)⁻¹ (E 0 e_j + E e_j 25)
  ≤ ∑_j w_j ∫ ⟨G, q_j⟩`.

With `V = panelGramValue c 64 30 out` the hypotheses are conclusions of the rule over the
ball. -/
theorem le_sum_mul_integral_inner_qOdd {G : ℝ^3 → ℝ^3} (hG : MemLp G 2 volume)
    (w : Fin 25 → ℝ) (V E : ℕ → ℕ → ℝ)
    (h₁ : ∀ j : Fin 25, |(∫ y in ball (0 : ℝ^3) 32, ⟪blockField (solveColumns G) 0 0 y,
        blockField (solveColumns G) 0 (solveEntry j) y⟫) - V 0 (solveEntry j)| ≤
      E 0 (solveEntry j))
    (h₂ : ∀ j : Fin 25, |(∫ y in ball (0 : ℝ^3) 32,
        ⟪blockField (solveColumns G) 0 (solveEntry j) y, blockField (solveColumns G) 0 25 y⟫) -
        V (solveEntry j) 25| ≤ E (solveEntry j) 25) :
    ∑ j, w j * ((oddEigenTable.eigenvalue j)⁻¹ * (V 0 (solveEntry j) - V (solveEntry j) 25)) -
        ∑ j, |w j| * ((oddEigenTable.eigenvalue j)⁻¹ *
          (E 0 (solveEntry j) + E (solveEntry j) 25)) ≤
      ∑ j, w j * ∫ y, ⟪G y, qOdd j y⟫ := by
  have h : |(∑ j, w j * ∫ y, ⟪G y, qOdd j y⟫) -
      ∑ j, w j * ((oddEigenTable.eigenvalue j)⁻¹ *
        (V 0 (solveEntry j) - V (solveEntry j) 25))| ≤
      ∑ j, |w j| * ((oddEigenTable.eigenvalue j)⁻¹ *
        (E 0 (solveEntry j) + E (solveEntry j) 25)) :=
    abs_sum_mul_sub_sum_mul_le_sum_abs_mul Finset.univ fun j _ ↦
      abs_integral_inner_qOdd_sub_le j
        (abs_setIntegral_inner_Q_oddPsiFun_sub_le hG j (h₁ j) (h₂ j))
  linarith [(abs_le.mp h).1]

/-- **The pairing sum of the solve from below**, in the form that
`integral_norm_sq_auxiliaryResidual_sub_smul_le_of_norms_of_le_pairingSum` takes. Let `T⁰` be
the table part of the residual of the solve at a mass weight `η` and `X_k` the entries of the
block of the solve for `T⁰`. For every `j < 25`, with `e_j = solveEntry j`, let the integrals
over the ball of radius `32` of `⟨X_0, X_{e_j}⟩` and of `⟨X_{e_j}, X_25⟩` be within `E 0 e_j`
and `E e_j 25` of `V 0 e_j` and `V e_j 25`. If, with the stored centres `c⁰_j` and the
eigenvalues `λ̄_j = oddK6Lam j / 2^54`,

`P ≤ ∑_j c⁰_j (2^54 / oddK6Lam j) (V 0 e_j - V e_j 25) -
  ∑_j |c⁰_j| (2^54 / oddK6Lam j) (E 0 e_j + E e_j 25)`,

then `P ≤ ∑_j c⁰_j ∫ ⟨T⁰, q_j⟩`. It is `le_sum_mul_integral_inner_qOdd` for `T⁰`, which is
square integrable, at the stored centres, with the eigenvalues written as the exact rationals
of `oddEigenTable_eigenvalue_eq`. The hypothesis `hP` is then an inequality between numbers.
With `V = panelGramValue c 64 30 out`, the values of the pairs read from a node family, the
hypotheses `h₁` and `h₂` are conclusions of the rule over the ball. -/
theorem le_sum_centerC_mul_integral_inner_auxiliaryTablePart_qOdd (η : ℝ) (V E : ℕ → ℕ → ℝ)
    (h₁ : ∀ j : Fin 25, |(∫ y in ball (0 : ℝ^3) 32,
        ⟪blockField (solveColumns (auxiliaryTablePart η)) 0 0 y,
          blockField (solveColumns (auxiliaryTablePart η)) 0 (solveEntry j) y⟫) -
        V 0 (solveEntry j)| ≤ E 0 (solveEntry j))
    (h₂ : ∀ j : Fin 25, |(∫ y in ball (0 : ℝ^3) 32,
        ⟪blockField (solveColumns (auxiliaryTablePart η)) 0 (solveEntry j) y,
          blockField (solveColumns (auxiliaryTablePart η)) 0 25 y⟫) -
        V (solveEntry j) 25| ≤ E (solveEntry j) 25)
    {P : ℝ}
    (hP : P ≤ ∑ j, ((centerC j : ℚ) : ℝ) * (2 ^ 54 / (oddK6Lam j : ℝ) *
          (V 0 (solveEntry j) - V (solveEntry j) 25)) -
        ∑ j, |((centerC j : ℚ) : ℝ)| * (2 ^ 54 / (oddK6Lam j : ℝ) *
          (E 0 (solveEntry j) + E (solveEntry j) 25))) :
    P ≤ ∑ j, ((centerC j : ℚ) : ℝ) * ∫ y, ⟪auxiliaryTablePart η y, qOdd j y⟫ := by
  have hν : ∀ j : Fin 25, (oddEigenTable.eigenvalue j)⁻¹ = 2 ^ 54 / (oddK6Lam j : ℝ) :=
    fun j ↦ by rw [oddEigenTable_eigenvalue_eq, inv_div]
  have h := le_sum_mul_integral_inner_qOdd (isTableField_auxiliaryTablePart η).memLp
    (fun j ↦ ((centerC j : ℚ) : ℝ)) V E h₁ h₂
  simp only [hν] at h
  exact hP.trans h

/-! ### Level 8's weighted sum with one error as a case of the staged lemma -/

/-- Level 8's `Ball.abs_sum_mul_sub_sum_mul_le`, a weighted sum over an initial segment of the
natural numbers with one error for all indices, is the case of
`PDE.Analysis.abs_sum_mul_sub_sum_mul_le_sum_abs_mul` for the set `range L` and the constant
error. -/
example : type_of% @NavierStokes.Nonuniqueness.Ball.abs_sum_mul_sub_sum_mul_le := by
  intro L f g h e hgh
  have h1 := abs_sum_mul_sub_sum_mul_le_sum_abs_mul (Finset.range L) (c := f)
    (δ := fun _ ↦ e) fun x hx ↦ hgh x (Finset.mem_range.mp hx)
  rw [Finset.sum_mul]
  exact h1

end NavierStokes.Nonuniqueness.Exact.AuxSolve
