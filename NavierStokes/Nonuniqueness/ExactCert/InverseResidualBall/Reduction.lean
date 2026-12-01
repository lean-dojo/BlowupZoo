/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.Bound
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.Bound
public import NavierStokes.Nonuniqueness.Exact.Candidates.ResidualSplit

/-!
# (4.77) of the November data from three hypotheses

## Motivation

(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is `Θ_r^U ≤ 4.54 · 10⁻⁴`.
`even_residual_le_of_tables` reduces it to four kinds of numbers. Two of them are theorems when this
module is stated: the Gram matrix of the fields `q_j^U` and the Gram matrix on the ball of the
fields `P_j + Q ψ̄_j`. Which hypotheses are left, in the exact form in which a certificate has
to give them?

## The idea

`even_residual_le_of_tables` is applied to the stored table `inverseTable`, with the rational
matrices `evenQGramQ evenQTotalLit` and `inverseBallGramQ inverseBallTotalLit` read from the totals
of the two node families and their errors `1.3 · 10⁻⁷` and `3.1 · 10⁻¹⁰`. What is left as
hypotheses of `even_residual_le_of_outside` are the norms of the operator parts less the
tables, the norms of the table fields outside the ball, and one inequality between numbers.
None of the three is proved in this module; later modules prove all of them.

## Main results

* `abs_integral_inner_qEven_sub_evenQGramQ_le_all` (one example, all `i`, `j`): the enclosure of
  the Gram matrix of the fields `q_j^U` for all pairs, from the pairs `a ≤ b` and the symmetry.
* `even_residual_le_of_outside` (one example, conditional): `EvenResidualLe` from bounds `x j` of
  the operator parts less the tables (`hX`), bounds `p j` of the table fields outside the ball
  (`hout`) and the final inequality (`hfinal`).

## Relations

`even_residual_le_of_tables` (`Exact/Candidates/ResidualSplit.lean`),
`abs_integral_inner_qEven_sub_evenQGramQ_le` (`ExactCert/EvenQGram/Bound.lean`),
`evenQGramQ_comm`, `integral_inner_qEven_comm` (`Exact/Forcing/EvenQBound.lean`),
`inverseBall_hG` (`ExactCert/InverseResidualBall/Bound.lean`), `velocityParity_inverseTable`
(`Exact/InverseResidual/BallNode.lean`).

## What stays open

(4.77) is not proved in this module: `even_residual_le_of_outside` has three hypotheses. They
are proved in later modules:

* `hX`: `integral_sq_fieldOperator_operatorEven_sub_eq`
  (`Exact/InverseResidual/OperatorRule.lean`) gives the integral as a split form of node values
  with no remainder; the row program of `ExactCert/OperatorRows/` evaluates the form for the
  November operator data and the stored table at the 1411 rows of the mesh `1410`, and
  `November.even_residual_le` (`ExactCert/OperatorRows/EvenResidualBound.lean`) is (4.77) with no
  hypothesis.
* `hout`: `FiniteRank.integral_compl_ball_tableField_intermediateTable`
  (`Exact/InverseResidual/TableOutside.lean`) gives the integral as a quadratic form of the
  coefficients with moments (`OutsideForm.lean` for the stored table). It is proved in
  `ExactCert/InverseResidualOutside/Bound.lean` (`inverseTable_hout`), and
  `even_residual_le_of_operator` there (`Reduction.lean`) has only the two other hypotheses.
* `hfinal`: an inequality between rational numbers once `x`, `p` and `t` are chosen; the kernel
  evaluates it in `ExactCert/InverseResidualOutside/FinalSum.lean` and `FinalUniform.lean`.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE
open scoped ENNReal RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank PDE.Analysis

/-- **The Gram matrix of the fields `q_j^U`, for all pairs.** For all `i`, `j` the entry
`∫ ⟨q_i, q_j⟩` is within `1.3 · 10⁻⁷` of the rational number read from the total of the node
family of the even sector: the hypothesis `hC` of `even_residual_le_of_tables`. -/
theorem abs_integral_inner_qEven_sub_evenQGramQ_le_all (i j : Fin 18) :
    |(∫ y, ⟪qEven i y, qEven j y⟫) - (evenQGramQ evenQTotalLit i j : ℝ)| ≤ 13 / 10 ^ 8 := by
  rcases le_total i j with hij | hij
  · exact abs_integral_inner_qEven_sub_evenQGramQ_le hij
  · have h := abs_integral_inner_qEven_sub_evenQGramQ_le hij
    rw [evenQGramQ_comm evenQTotalLit i j, integral_inner_qEven_comm i j]
    exact h

/-- **(4.77) from three hypotheses (conditional).** Of the three, `hout` is proved
(`inverseTable_hout`, `ExactCert/InverseResidualOutside/Bound.lean`); `hX` and `hfinal` are
proved in later modules too. Let `x j` bound the
norm over `ℝ³` of the operator part of the residual `j` less the field of the stored table,
let `p j` bound the norm of the field of the stored table outside the ball of radius `32`, and
let the final inequality hold for some `t > 0`, with the rational matrices
`C = evenQGramQ evenQTotalLit` (error `1.3 · 10⁻⁷`) and `G = inverseBallGramQ inverseBallTotalLit`
(error `3.1 · 10⁻¹⁰`) read from the totals of the two node families. Then `Θ_r^U ≤ 4.54 · 10⁻⁴`. -/
theorem even_residual_le_of_outside {x p : Fin 18 → ℝ} {t : ℝ} (ht : 0 < t)
    (hx0 : ∀ j, 0 ≤ x j) (hp0 : ∀ j, 0 ≤ p j)
    (hX : ∀ j, ∫ y, ‖DecayingCoefficients.fieldOperator profile (operatorEven j) y -
      tableField 22 (inverseTable j) y‖ ^ 2 ≤ x j ^ 2)
    (hout : ∀ j : Fin 18, ∫ y in (Metric.ball (0 : ℝ^3) 32)ᶜ,
      ‖tableField 22 (inverseTable j) y‖ ^ 2 ≤ p j ^ 2)
    (hfinal : (1 + t) * ∑ i, ∑ j,
          (|(evenQGramQ evenQTotalLit i j : ℝ)| + 13 / 10 ^ 8) * (x i * x j) +
        (1 + 1 / t) * ∑ i, ∑ j,
          ((evenQGramQ evenQTotalLit i j : ℝ) * (inverseBallGramQ inverseBallTotalLit i j : ℝ) +
            |(evenQGramQ evenQTotalLit i j : ℝ)| * (31 / 10 ^ 11) +
            13 / 10 ^ 8 * (|(inverseBallGramQ inverseBallTotalLit i j : ℝ)| + 31 / 10 ^ 11) +
            (|(evenQGramQ evenQTotalLit i j : ℝ)| + 13 / 10 ^ 8) * (p i * p j)) ≤
        (454 / 10 ^ 6) ^ 2) : EvenResidualLe :=
  even_residual_le_of_tables (fun j : Fin 18 ↦ inverseTable j)
    (fun j ↦ velocityParity_inverseTable j)
    (C := fun i j ↦ (evenQGramQ evenQTotalLit i j : ℝ)) (ε := fun _ _ ↦ 13 / 10 ^ 8)
    (G := fun i j ↦ (inverseBallGramQ inverseBallTotalLit i j : ℝ))
    (η := fun _ _ ↦ 31 / 10 ^ 11) ht hx0 hp0 abs_integral_inner_qEven_sub_evenQGramQ_le_all hX
    inverseBall_hG hout hfinal

end NavierStokes.Nonuniqueness.Exact.November
