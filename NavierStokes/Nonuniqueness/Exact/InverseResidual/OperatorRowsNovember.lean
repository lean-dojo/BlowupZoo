/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRule
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.BallNode
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowForms

/-!
# The operator part of the November residuals less the stored table as a sum over the rows

## Motivation

`November.even_residual_le_of_budget` proves (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) from bounds of the energies over `ℝ³` of
`fieldOperator profile (operatorEven j) - tableField 22 (inverseTable j)`. Which finite sum of
coefficient rows is this energy for the November data?

## The idea

The stored table `inverseTable j` is a table of level 8's intermediate class read at the degrees
of the operator, with `300` radial and `150` angular modes, the angular length of the fields
`operatorEven j`. So its rows at a fixed `β` are `tableLaurentRow` of its coefficients
(`OperatorRows.lean`), and the general identity of `OperatorRowForms.lean` applies: the energy
is `4π 22³` times the sum over the rows `β_i = iπ/(2 Nn)` of the three moment forms with the
weights of the split form, for every `Nn ≥ 1304` and every `P ≥ 1001`.

## Main results

* `tableRows_inverseTable` (one example, the stored table of the 18 November fields; all
  indices): the rows of `inverseTable a` are `tableLaurentRow` of its coefficients.
* `integral_sq_fieldOperator_operatorEven_sub_inverseTable_eq` (one example, the 18 November
  fields; all `Nn ≥ 1304`, `P ≥ 1001`): the energy as `4π 22³` times the sum over the rows.

## Relations

`tableRows_of_eval_intermediateTable` (`OperatorRows.lean`), `evSplitForm_eq_sum_rows`,
`velRowForm`, `pressRowForm`, `mixRowForm` (`OperatorRowForms.lean`),
`integral_sq_fieldOperator_operatorEven_sub_eq` (`OperatorRule.lean`), `inverseTable`,
`velocityParity_inverseTable` (`BallNode.lean`), `tableCoeffs` (`TableRowSound.lean`). The left
side is the left side of the hypothesis `hX` of `even_residual_le_of_budget` and of
`even_residual_le_of_operator_le` (`ExactCert/InverseResidualOutside/FinalSum.lean`,
`FinalUniform.lean`).

## What stays open

The sum is a real number, and no kernel program encloses it in this module. The row program
of `ExactCert/OperatorRows/` does, and `November.even_residual_le`
(`ExactCert/OperatorRows/EvenResidualBound.lean`) proves (4.77) with it.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open MeasureTheory PDE.Analysis CAS.Analysis
open NavierStokes.Nonuniqueness.FiniteRank (tableField)
open NavierStokes.Nonuniqueness.FiniteRank.DecayingCoefficients (fieldOperator)
open NavierStokes.Nonuniqueness.Determinant (betaNode splitTau splitPress splitMix)
open NavierStokes.Nonuniqueness.EvenResidual (TableRows)
open NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- **The rows of the stored table of the inverse residuals.** For every index `a`, the table
`inverseTable a` at the degrees of the operator has the rows `tableLaurentRow` of its stored
coefficients, in the sense of level 8: series on the window `300` with the symmetries and the
parities of the velocity tables. -/
theorem tableRows_inverseTable (a : ℕ) :
    TableRows (N := 700) (M := 300) (K := 350) (L := 150) (inverseTable a)
      (tableLaurentRow (tableCoeffs inverseTableLayout inverseTableRow a)) :=
  tableRows_of_eval_intermediateTable (tableCoeffs inverseTableLayout inverseTableRow a)
    fun _ β θ ↦ TrigPoly2.eval_resize (by norm_num) (by norm_num) _ β θ

/-- **The operator part of a November residual less the stored table as a sum over the rows.**
For every field `j`, every `Nn ≥ 1304` and every `P ≥ 1001`, the energy over `ℝ³` of
`fieldOperator profile (operatorEven j) - tableField 22 (inverseTable j)` is `4π 22³` times the
sum over the rows `β_i = iπ/(2 Nn)` of `τ_i V_i + press_i G_i + 2 mix_i C_i`, with the three
moment forms of the coefficient rows of the operator less the stored table and of the pressure
at `β_i`. -/
theorem integral_sq_fieldOperator_operatorEven_sub_inverseTable_eq (j : Fin 18) {Nn P : ℕ}
    (hN : 1304 ≤ Nn) (hP : 1001 ≤ P) :
    ∫ y, ‖fieldOperator profile (operatorEven j) y - tableField 22 (inverseTable j) y‖ ^ 2 =
      4 * Real.pi * 22 ^ 3 * ∑ i : Fin (Nn + 1),
        (splitTau Nn i * velRowForm (operatorEven j) profile
            (tableLaurentRow (tableCoeffs inverseTableLayout inverseTableRow j))
            (betaNode Nn i) +
          splitPress 1 Nn i * pressRowForm (operatorEven j) (betaNode Nn i) +
          2 * splitMix 1 Nn i * mixRowForm (operatorEven j) profile
            (tableLaurentRow (tableCoeffs inverseTableLayout inverseTableRow j))
            (betaNode Nn i)) := by
  have hLP : 2 * 350 + 2 * 150 + 1 ≤ P := by omega
  rw [integral_sq_fieldOperator_operatorEven_sub_eq j (velocityParity_inverseTable j) hN hP,
    evSplitForm_eq_sum_rows (operatorEven j) profile (operatorEven_scale_pos j).ne'
      (tableRows_inverseTable j) hLP Nn]

end NavierStokes.Nonuniqueness.Exact.November
