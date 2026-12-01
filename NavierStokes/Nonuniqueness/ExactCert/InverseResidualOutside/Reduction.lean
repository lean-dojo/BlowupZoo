/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.Bound
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.Reduction

/-!
# (4.77) for the November data from the operator part alone

## Motivation

(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) is
`Θ_r^U ≤ 4.54 · 10⁻⁴`. `even_residual_le_of_outside` reduces it to three hypotheses. The Gram
matrix on the ball and the energy of the stored table outside the ball are certified. What is
left?

## The idea

The bounds `inverseOutsideBound j` of the stored table fields outside the ball
(`inverseTable_hout`) are put into `even_residual_le_of_outside`. Two hypotheses stay: the
bounds `x j` of the operator part of the residuals less the stored table over `ℝ³`, and one
inequality between numbers, in which everything but `x` and the free parameter `t` is a
rational read from kernel-checked totals.

## Main results

* `even_residual_le_of_operator` (one example, the November data; conditional): (4.77) from the
  bounds `x j` of the operator part and the final inequality with `p j = inverseOutsideBound j`.

## Relations

`even_residual_le_of_outside` (`ExactCert/InverseResidualBall/Reduction.lean`);
`inverseTable_hout`, `inverseOutsideBound`, `inverseOutsideBound_nonneg` (`Bound.lean`). The
exact rule for the operator part is `integral_sq_fieldOperator_operatorEven_sub_eq`
(`Exact/InverseResidual/OperatorRule.lean`).

## What stays open

(4.77) is not proved in this module: `even_residual_le_of_operator` has two hypotheses. The final
inequality is evaluated in `FinalSum.lean` and `FinalUniform.lean`, and the operator part is
bounded with the row program of `ExactCert/OperatorRows/` (`November.even_residual_le`,
`EvenResidualBound.lean`).
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE
open scoped ENNReal RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank PDE.Analysis

/-- **(4.77) from the operator part (conditional).** Let `x j` bound the norm over `ℝ³` of the
operator part of the residual `j` less the field of the stored table, and let the final
inequality hold for some `t > 0`, with the rational matrices `C = evenQGramQ evenQTotalLit`
(error `1.3 · 10⁻⁷`) and `G = inverseBallGramQ inverseBallTotalLit` (error `3.1 · 10⁻¹⁰`) read from
the totals of the two node families and the bounds `inverseOutsideBound` of the stored table
fields outside the ball. Then `Θ_r^U ≤ 4.54 · 10⁻⁴`. -/
theorem even_residual_le_of_operator {x : Fin 18 → ℝ} {t : ℝ} (ht : 0 < t) (hx0 : ∀ j, 0 ≤ x j)
    (hX : ∀ j, ∫ y, ‖DecayingCoefficients.fieldOperator profile (operatorEven j) y -
      tableField 22 (inverseTable j) y‖ ^ 2 ≤ x j ^ 2)
    (hfinal : (1 + t) * ∑ i, ∑ j,
          (|(evenQGramQ evenQTotalLit i j : ℝ)| + 13 / 10 ^ 8) * (x i * x j) +
        (1 + 1 / t) * ∑ i, ∑ j,
          ((evenQGramQ evenQTotalLit i j : ℝ) * (inverseBallGramQ inverseBallTotalLit i j : ℝ) +
            |(evenQGramQ evenQTotalLit i j : ℝ)| * (31 / 10 ^ 11) +
            13 / 10 ^ 8 * (|(inverseBallGramQ inverseBallTotalLit i j : ℝ)| + 31 / 10 ^ 11) +
            (|(evenQGramQ evenQTotalLit i j : ℝ)| + 13 / 10 ^ 8) *
              (inverseOutsideBound i * inverseOutsideBound j)) ≤
        (454 / 10 ^ 6) ^ 2) : EvenResidualLe :=
  even_residual_le_of_outside ht hx0 inverseOutsideBound_nonneg hX inverseTable_hout hfinal

end NavierStokes.Nonuniqueness.Exact.November
