/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.PairingChecks
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.ExteriorChecks
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.Bound
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.SolveResidual
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Bound

/-!
# The bounds (4.78) and (4.87) of the odd family for the November data

## Motivation

The bounds (4.78), `Θ_r^v ≤ 0.027`, and (4.87), `M₅^v ≤ 15`, of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, p. 43) are two of the numbers of the odd family that their
computer-assisted proof takes from integrals of the stored fields. Do both hold for the stored
data, with no hypothesis left?

## The idea

Both were reduced to statements about integrals that three families of kernel checks prove.

For (4.78) the 25 raw residual columns are paired over the ball of radius `32` with the fields
`q_i` and with each other. The ball family encloses these integrals within `2·10⁻⁶` and
`1.4·10⁻⁶` of the stored centres, once the norm of the stored eigenfunction is known to nine
digits. The node family of the mesh `2008` gives that norm, and it bounds the squared norms of
the 25 table parts of the columns off the ball by `5.3·10⁻⁷`. With the bound of the raw residual
of the eigenpair and the weight `q = 24/5` the two conditions of `residual_le_of_ballEnclosures`
are two comparisons of rational numbers.

For (4.87) the structure `AuxiliaryEnclosures` asks for the residual of the solve of the trial
and for the 25 pairings of the raw residual columns with the normalized eigenfunction. The
solve family proves the first, the node family of the mesh `2008` the second.

## Main results

Both for one example, the November data, with no hypothesis.

* `residual_le`: (4.78).
* `eigenvalue_functional_le`: (4.87).

## Relations

`residual_le_of_ballEnclosures` (`BallEnclosures.lean`),
`AuxiliaryEnclosures.eigenvalue_functional_le` (`Enclosures.lean`);
`OddBall.ballEnclosures_of_abs_inv_rawNorm_sub_one_le` (`ExactCert/OddBall/Bound.lean`);
`AuxSolve.auxiliaryEnclosures_of_pairings` (`ExactCert/AuxSolve/SolveResidual.lean`);
`OddPairing.abs_integral_inner_rawResidualOddAt_vbar_le`,
`OddPairing.abs_inv_rawNorm_sub_one_le_d9` (`ExactCert/OddPairing/PairingChecks.lean`),
`OddPairing.setIntegral_compl_ball_norm_sq_residualTableOdd_le`
(`ExactCert/OddPairing/ExteriorChecks.lean`); `EigenResidual.rawResidualBound`
(`ExactCert/EigenResidual/Bound.lean`), the bound `ε_v` of the raw residual of the eigenpair at
the stored eigenvalue, from which (4.66) follows.

## What stays open

Nothing for these two bounds.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddMatrix

open NavierStokes.Nonuniqueness.Exact.November

/-- **(4.78) of Hou, Wang and Yang** (arXiv:2509.25116v3, p. 43): `Θ_r^v ≤ 0.027` for the
November data, with no hypothesis. The ball integrals of the raw residual columns are within
`2·10⁻⁶` and `1.4·10⁻⁶` of the stored centres, the squared norms of their 25 table parts off
the ball are at most `5.3·10⁻⁷`, and the two conditions of `residual_le_of_ballEnclosures`
hold at the weight `q = 24/5`: `25 (1/102400 + 2·10⁻⁶ q) ≤ 2⁻¹¹` and
`25 (2·10⁻⁶ + (1.4·10⁻⁶ + 5.3·10⁻⁷) q) ≤ q · 2⁻¹⁴`. -/
theorem residual_le : OddResidualLe :=
  residual_le_of_ballEnclosures EigenResidual.rawResidualBound (q := 24 / 5) (by norm_num)
    (OddBall.ballEnclosures_of_abs_inv_rawNorm_sub_one_le OddPairing.abs_inv_rawNorm_sub_one_le_d9)
    OddPairing.setIntegral_compl_ball_norm_sq_residualTableOdd_le (by norm_num) (by norm_num)

/-- **(4.87) of Hou, Wang and Yang** (arXiv:2509.25116v3, p. 43): `M₅^v ≤ 15` at the weight
`0.23187`, for the November data, with no hypothesis. The two fields of `AuxiliaryEnclosures`
are the residual of the solve of the trial, `∫ ‖Z - 0.23187 w̄‖² ≤ 4.6·10⁻³`, and the 25
pairings `|⟨E_j, v̄⟩| ≤ 9.9·10⁻⁵` of the raw residual columns with the normalized
eigenfunction. -/
theorem eigenvalue_functional_le : EigenvalueFunctionalLe :=
  AuxiliaryEnclosures.eigenvalue_functional_le
    (AuxSolve.auxiliaryEnclosures_of_pairings
      OddPairing.abs_integral_inner_rawResidualOddAt_vbar_le)
    EigenResidual.rawResidualBound

end NavierStokes.Nonuniqueness.Exact.OddMatrix
