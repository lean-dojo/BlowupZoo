/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallTotals
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallTotalClosing
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.Enclosures

/-!
# The residual of the solve of the trial of (4.87)

## Motivation

Step 7 of the computation of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) solves for the trial
`w̄` of (4.87), and the bound (4.87) needs the residual of that solve:
`‖Z - η w̄‖² ≤ 4.6·10⁻³` at `η = 0.23187`, the field `solveResidual` of
`OddMatrix.AuxiliaryEnclosures`. Is it true for the stored data?

## The idea

The residual is `(T⁰ - ∑_j c⁰_j q_j) + ((ρ - 1) A⁰ - γ ρ Δv)` with a field `T⁰` known through
tables, the stored centres `c⁰` and the fields `q_j` of the range. The three norms `‖T⁰‖²`,
`‖A⁰‖²`, `‖Δv‖²` come from the 8032 nodes of the mesh 2008 (the period family), `c⁰ᵀ GQ c⁰` from
the Gram family of the odd sector, and the pairing `∑_j c⁰_j ⟨T⁰, q_j⟩` from the rule on the ball
of radius `32` at the 2048 nodes of 64 panels (the ball family): the node kernel of the odd
residual columns with the table of `T⁰` in the place of the column `0`. Every node passed its
two checks, and the total of the family passes three kernel tests: the parts that multiply `π/2`
vanish, the diagonal values are below their caps, and the rational pairing sum is at least
`148.3639`.

## Main results

* `integral_norm_sq_auxiliaryResidual_centerC_sub_smul_le` (one example, the November data; no
  hypothesis): `∫ ‖Z - (23187/100000) w̄‖² ≤ 46/10⁴`.
* `auxiliaryEnclosures_of_pairings` (the same example; conditional on the 25 pairings of the
  residual columns with the eigenfunction): `OddMatrix.AuxiliaryEnclosures`. Lean checks with it
  that the first statement is the field `solveResidual` of that structure.

## Relations

`integral_norm_sq_auxiliaryResidual_sub_smul_le_of_total` (`BallTotalClosing.lean`),
`solveBallNodeChecks_of_lt`, `solveBallTotalSlot` (`BallTotals.lean`: the 2048 nodes and the total),
`OddMatrix.AuxiliaryEnclosures` (`ExactCert/OddMatrix/Enclosures.lean`), whose
`AuxiliaryEnclosures.eigenvalue_functional_le` gives (4.87) from the structure and the bound of the
raw residual of the eigenpair.

## What stays open

Nothing of the residual of the solve. The second field of `OddMatrix.AuxiliaryEnclosures`, the
pairings of the residual columns with the eigenfunction, is a hypothesis of the second
statement and is not proved here.
-/

@[expose] public noncomputable section

-- The kernel checks of this module run one after the other, so that the kernel releases the
-- numbers of one check before the next.
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open MeasureTheory
open NavierStokes.Nonuniqueness.Exact.OddMatrix (centerC)
open NavierStokes.Nonuniqueness.Exact.November (auxiliaryResidual rawAuxiliary rawResidualOddAt
  rawEigenvalue vbar)
open scoped RealInnerProductSpace

/-- **The residual of the solve of the trial of (4.87)**: `∫ ‖Z - η w̄‖² ≤ 46/10⁴` at
`η = 23187/100000`, for the residual `Z` of Step 7 at the stored centres and the stored trial
`w̄`, with no hypothesis. It is `integral_norm_sq_auxiliaryResidual_sub_smul_le_of_total` at the
total of the ball family: every one of the 2048 nodes passed its checks, and the total passes
the three kernel tests. This is the field `solveResidual` of `OddMatrix.AuxiliaryEnclosures`. -/
theorem integral_norm_sq_auxiliaryResidual_centerC_sub_smul_le :
    ∫ x, ‖auxiliaryResidual (fun j ↦ ((centerC j : ℚ) : ℝ)) x -
      (23187 / 100000 : ℝ) • rawAuxiliary.cartesianVelocity x‖ ^ 2 ≤ 46 / 10 ^ 4 :=
  integral_norm_sq_auxiliaryResidual_sub_smul_le_of_total solveBallNodeChecks_of_lt
    solveBallTotalSlot (by cega) (by cega) (by cega)

/-- **The enclosures of Step 7 from the 25 pairings alone.** If `|⟨E_j(λ_raw), v̄⟩| ≤ 9.9·10⁻⁵`
for the 25 raw residual columns at the stored eigenvalue, then `OddMatrix.AuxiliaryEnclosures`
holds: its first field, the residual of the solve of the trial, is
`integral_norm_sq_auxiliaryResidual_centerC_sub_smul_le`, and its second field is the
hypothesis. The term is checked against the structure, so the statement of the residual of the
solve is the field `solveResidual`. -/
theorem auxiliaryEnclosures_of_pairings
    (h : ∀ j, |∫ x, ⟪rawResidualOddAt rawEigenvalue j x, vbar x⟫| ≤ 99 / 10 ^ 6) :
    OddMatrix.AuxiliaryEnclosures :=
  ⟨integral_norm_sq_auxiliaryResidual_centerC_sub_smul_le, h⟩

end NavierStokes.Nonuniqueness.Exact.AuxSolve
