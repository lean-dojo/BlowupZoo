/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodTotals

/-!
# The three norms of the residual of the solve of the trial, from the 8032 nodes

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is bounded
through `‖T⁰‖²`, `‖A⁰‖²` and `‖Δv‖²` (`November.integral_norm_sq_auxiliaryResidual_sub_smul_le`).
Every node of the mesh 2008 has passed its test (`periodNodeOk_of_lt`). Which three numbers
do the tests give?

## The idea

A passing test gives the rows of the three fields `T⁰`, `A⁰`, `Δv` near the rows of their
tables (distances `11/10^13 + 4/10^13`, `11/10^13`, `4/10^13`) and the bounds of the forms, so
the three norms are at most
`4π · 22³` times sums of upper terms (`integral_norm_sq_le_of_periodNodeOk`). The radius of a
node is at most its value at `s = 2^10 / 22²` (`nodeRadius_le_of_cap_le`), and that value is at
most `m / (22⁴ · 2^80)` for a natural number `m`: an inequality between rational numbers, which
`norm_num` checks in each of the three proofs. Each sum of upper terms is an integer sum that
the kernel adds up over the 8032 nodes and compares with `c · 2^650`, and the comparison gives
`π c 2^23 / (10^20 · 4016 · 22)` (`mul_sum_nodeUpper_le_of_zSum_le`), which is evaluated with
`π < 3.14159265358979323847`. These steps are one statement,
`le_of_le_mul_sum_nodeUpper_of_zSum_le`, and each norm is one application of it.

## Main results

One example each, the November data, with no hypothesis.

* `tableSum_le`, `adjointSum_le`, `laplaceSum_le`: the three integer sums over the nodes
  (kernel).
* `integral_norm_sq_auxiliaryTablePart_le`: `∫ |T⁰|² ≤ 148.37784` at `η = 23187/100000`.
* `integral_norm_sq_auxiliaryAdjointPart_le`: `∫ |A⁰|² ≤ 44.0745`.
* `integral_norm_sq_laplacian_rawEigenfunction_le`: `∫ |Δv|² ≤ 2.66691`.

## Relations

`periodNodeOk_of_lt` (`PeriodNodes.lean`, the 251 modules of nodes),
`integral_norm_sq_le_of_periodNodeOk` (`PeriodNodeBound.lean`),
`le_of_le_mul_sum_nodeUpper_of_zSum_le`, which chains `nodeRadius_le_of_cap_le` and
`mul_sum_nodeUpper_le_of_zSum_le` (`PeriodTotals.lean`). The float values of the three norms
are `148.3778325`, `44.0694709`, `2.6666438`, and the kernel sums give the numbers
`148.3778365`, `44.0744369`, `2.6669047`. The first bound, `148.37784`, is `7.5·10⁻⁶` above the
float value: `4.0·10⁻⁶` is the excess of the kernel number (the radius of the nodes, the
tolerance of the words, `π` rounded up), and `3.5·10⁻⁶` is the rounding of that number to
`148.37784`. The other two are crude on purpose (their words carry a relative margin, and the
nodes with negative weights are given away). The three bounds are `n`, `a`, `d` of
`November.integral_norm_sq_auxiliaryResidual_sub_smul_le`.

## What stays open

The 25 pairings of `T⁰` with the fields of the ball, the other half of the residual of the
solve, are not here.
-/

@[expose] public noncomputable section

-- the three kernel sums are checked one after the other, so that the kernel releases the
-- numbers of one sum before the next
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (betaNode)
open NavierStokes.Nonuniqueness.Exact.OddPrograms
open NavierStokes.Nonuniqueness.Exact.November
open NavierStokes.Nonuniqueness.Exact.EigenResidual

set_option maxRecDepth 1000000 in
-- one sum of 8032 integers, added by a recursion of that depth
/-- **The integer sum of the table part** over the 8032 nodes, at the radius
`5392466811132512517 / (22⁴ · 2^80)` of a node, is at most `49744566019314990011 · 2^650`
(kernel). -/
theorem tableSum_le :
    zSum 8032 (fun a ↦ nodeUpperInt (periodWeight a) (Nat.shiftLeft 5392466811132512517 444)
      (periodBound (periodBlock (a / 32)) a 0) (periodBound (periodBlock (a / 32)) a 1)) ≤
      Int.ofNat (Nat.shiftLeft 49744566019314990011 650) := by
  cega

set_option maxRecDepth 1000000 in
-- one sum of 8032 integers, added by a recursion of that depth
/-- **The integer sum of the adjoint part** over the 8032 nodes, with the positive parts of
the integers of the weights, at the radius `3954475661496847633 / (22⁴ · 2^80)`, is at most
`14776221227851047573 · 2^650` (kernel). -/
theorem adjointSum_le :
    zSum 8032 (fun a ↦ nodeUpperInt (Int.ofNat (Int.toNat (periodWeight a)))
      (Nat.shiftLeft 3954475661496847633 444) 0 (periodBound (periodBlock (a / 32)) a 2)) ≤
      Int.ofNat (Nat.shiftLeft 14776221227851047573 650) := by
  cega

set_option maxRecDepth 1000000 in
-- one sum of 8032 integers, added by a recursion of that depth
/-- **The integer sum of the Laplacian** over the 8032 nodes, with the positive parts of the
integers of the weights, at the radius `1437991149635742462 / (22⁴ · 2^80)`, is at most
`894095900386339226 · 2^650` (kernel). -/
theorem laplaceSum_le :
    zSum 8032 (fun a ↦ nodeUpperInt (Int.ofNat (Int.toNat (periodWeight a)))
      (Nat.shiftLeft 1437991149635742462 444) 0 (periodBound (periodBlock (a / 32)) a 3)) ≤
      Int.ofNat (Nat.shiftLeft 894095900386339226 650) := by
  cega

/-- **`∫ |T⁰|² ≤ 148.37784`** for the table part `T⁰ = A⁰ + B` of the residual of the solve at
`η = 23187/100000`, with no hypothesis: the 8032 tests of the nodes, the rows of the two
records, and the kernel sum `tableSum_le`. The float value is `148.377832`. -/
theorem integral_norm_sq_auxiliaryTablePart_le :
    ∫ y, ‖auxiliaryTablePart (23187 / 100000) y‖ ^ 2 ≤ 14837784 / 10 ^ 5 :=
  le_of_le_mul_sum_nodeUpper_of_zSum_le (by norm_num) (by simp only [Nat.pow_eq]; norm_num)
    (integral_norm_sq_le_of_periodNodeOk periodNodeOk_of_lt).1 (by norm_num) tableSum_le
    (by norm_num)

/-- **`∫ |A⁰|² ≤ 44.0745`** for the adjoint part `A⁰ = L_Ū^* v - (λ_w + 1/2) v` of the stored
eigenfunction, with no hypothesis. A crude bound on purpose; the float value is `44.069471`. -/
theorem integral_norm_sq_auxiliaryAdjointPart_le :
    ∫ y, ‖auxiliaryAdjointPart y‖ ^ 2 ≤ 440745 / 10 ^ 4 :=
  le_of_le_mul_sum_nodeUpper_of_zSum_le (by norm_num) (by simp only [Nat.pow_eq]; norm_num)
    (integral_norm_sq_le_of_periodNodeOk periodNodeOk_of_lt).2.1 (by norm_num) adjointSum_le
    (by norm_num)

/-- **`∫ |Δv|² ≤ 2.66691`** for the Laplacian of the stored eigenfunction, with no hypothesis.
A crude bound on purpose; the float value is `2.666644`. -/
theorem integral_norm_sq_laplacian_rawEigenfunction_le :
    ∫ y, ‖PDE.laplacian rawEigenfunction.cartesianVelocity y‖ ^ 2 ≤ 266691 / 10 ^ 5 :=
  le_of_le_mul_sum_nodeUpper_of_zSum_le (by norm_num) (by simp only [Nat.pow_eq]; norm_num)
    (integral_norm_sq_le_of_periodNodeOk periodNodeOk_of_lt).2.2 (by norm_num) laplaceSum_le
    (by norm_num)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
