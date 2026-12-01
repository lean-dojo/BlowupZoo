/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodBound
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.ResidualClosing

/-!
# The residual of the solve of the trial from one lower bound of a pairing

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43),
`‖Z - η w̄‖² ≤ 4.6·10⁻³` at `η = 0.23187`, follows from three norms and a lower bound of one
pairing (`integral_norm_sq_auxiliaryResidual_sub_smul_le_of_norms_of_le_pairingSum`). The
three norms are proved from the nodes of the mesh 2008. What is left?

## The idea

With `‖T⁰‖² ≤ 148.37784`, `‖A⁰‖² ≤ 44.0745` and `‖Δv‖² ≤ 2.66691` (`PeriodBound.lean`), the
inequality of the closing statement holds for the lower bound `P = 148.3638` of
`∑_j c⁰_j ⟨T⁰, q_j⟩`: its left side is then `4.58847·10⁻³`. So the residual of the solve follows
from `148.3638 ≤ ∑_j c⁰_j ⟨T⁰, q_j⟩` alone. The float value of the sum is `148.365371`.

## Main results

* `integral_norm_sq_auxiliaryResidual_sub_smul_le_of_le_pairingSum` (one example, the November
  data; conditional on one inequality): if `148.3638 ≤ ∑_j c⁰_j ⟨T⁰, q_j⟩`, then the field
  `solveResidual` of `OddMatrix.AuxiliaryEnclosures` holds.

## Relations

`integral_norm_sq_auxiliaryTablePart_le`, `integral_norm_sq_auxiliaryAdjointPart_le`,
`integral_norm_sq_laplacian_rawEigenfunction_le` (`PeriodBound.lean`: the 8032 nodes of the
period family); `integral_norm_sq_auxiliaryResidual_sub_smul_le_of_norms_of_le_pairingSum`
(`ResidualClosing.lean`). The pairings are integrals over the ball of radius `32`
(`November.integral_inner_qOdd_eq_setIntegral` of `Exact/AuxSolve/BallPairing.lean`, for the
field `T⁰`).

## What stays open

The lower bound of the pairing: the 25 integrals over the ball, from the ball family of the
solve. `OddMatrix.AuxiliaryEnclosures.solveResidual` is not proved here.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open MeasureTheory
open NavierStokes.Nonuniqueness.Exact.November NavierStokes.Nonuniqueness.Exact.OddMatrix
open scoped RealInnerProductSpace

/-- **The residual of the solve of the trial from one inequality.** If
`148.3638 ≤ ∑_j c⁰_j ⟨T⁰, q_j⟩` for the table part `T⁰` of the residual at `η = 23187/100000`,
the stored centres `c⁰` and the fields `q_j` of the range, then `‖Z - η w̄‖² ≤ 46/10⁴`: the
field `solveResidual` of `OddMatrix.AuxiliaryEnclosures`. The three norms of the period family
(`148.37784`, `44.0745`, `2.66691`) make the left side of the closing inequality
`4.58847·10⁻³`. -/
theorem integral_norm_sq_auxiliaryResidual_sub_smul_le_of_le_pairingSum
    (hP : (1483638 / 10 ^ 4 : ℝ) ≤ ∑ j, ((centerC j : ℚ) : ℝ) *
      ∫ y, ⟪auxiliaryTablePart (23187 / 100000) y, qOdd j y⟫) :
    ∫ x, ‖auxiliaryResidual (fun j ↦ ((centerC j : ℚ) : ℝ)) x -
      (23187 / 100000 : ℝ) • rawAuxiliary.cartesianVelocity x‖ ^ 2 ≤ 46 / 10 ^ 4 :=
  integral_norm_sq_auxiliaryResidual_sub_smul_le_of_norms_of_le_pairingSum
    integral_norm_sq_auxiliaryTablePart_le integral_norm_sq_auxiliaryAdjointPart_le
    integral_norm_sq_laplacian_rawEigenfunction_le hP (by norm_num)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
