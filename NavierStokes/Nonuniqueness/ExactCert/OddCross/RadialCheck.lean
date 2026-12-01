/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.CrossRadialTable
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.GramBudget
public import CAS.Numerics.Tactic

/-!
# The sums of the rates of the November `Q` for the radial rule of the cross matrix

## Motivation

The remainder of the radial rule for the cross matrix `X` of the pairings of `Q ψ̄_a` with the
odd inverse fields `Φ_b` (Hou, Wang and Yang, arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46,
for `Θ_s^v ≤ 33.6`) needs the sums `∑_m q_m (ρ + (2m+2) π / 64)^e` of the row budgets `q_m` of
the November `Q` at the orders `e = 64` and `e = 1`, for the base rate
`ρ = 1/32 + 25/4 + 1/32 + 729/22` of a retained odd eigenfunction and a stored odd field with
`300` radial modes. How large are they?

## The idea

With the table `gramTable` of the budgets in units of `2^-40` and `π < 3927 / 1250`, the sum of
order `e` is at most the natural number `tableShiftNat gramTable 1577955 e` over
`2^40 · 40000^e`: the numerator `1577955` is the base rate times `40000`, rounded up. The
two natural numbers are evaluated by one loop over the table each, by `cega [fast]`: in the
kernel in the default profile of `lakefile.lean`, by compiled code with `-Kcertificates=fast`.

## Main results

All for one example, the November `Q`.

* `oddCrossShiftWeight_64_le`: the sum of order `64` is at most `1.34 · 10^113`.
* `oddCrossShiftWeight_one_le`: the sum of order `1` is at most `522`.

## Relations

`tableShiftNat` is of `Exact/Forcing/ShiftBudget.lean`, `gramTable` of
`ExactCert/Forcing/GramBudget.lean`. `Exact/Forcing/CrossRadialConstants.lean` uses the two
statements for the constants of the rule. The same natural sums at the base `1573069`, for
the table pairs of the ball rule of (4.77), are in `ExactCert/Forcing/CrossBudget.lean`
(`gramTableShift_one_le`, `gramTableShift_64_le`).
The twins for the Gram matrix of the fields `Q ψ̄`
are `gramTableWeight_64_le`, `gramTableWeight_one_le` (`ExactCert/Forcing/GramBudget.lean`),
and level 8's for its table are `velShiftWeightNat_64_le`, `velShiftWeightNat_one_le`
(`Determinant/VelBallRule.lean`).

## What stays open

Nothing here. Computed outside Lean with exact integers, not a proof: the two natural sums
over `2^40 · 40000^e` are `1.330695 · 10^113` and `521.4278`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Exact.Forcing

/-- The kernel evaluation of the sum of order `64` at the base `1577955 / 40000`, as a test. -/
theorem oddCrossShiftWeight_64_check :
    Nat.ble (tableShiftNat gramTable 1577955 64)
      (134 * 10 ^ 111 * 2 ^ 40 * 40000 ^ 64) = true := by
  cega [fast]

/-- The kernel evaluation of the sum of order `1` at the base `1577955 / 40000`, as a test. -/
theorem oddCrossShiftWeight_one_check :
    Nat.ble (tableShiftNat gramTable 1577955 1) (522 * 2 ^ 40 * 40000 ^ 1) = true := by
  cega [fast]

/-- **The sum of order `64` of the rates of the November `Q`** for the radial function of a
cross pair: `tableShiftNat gramTable 1577955 64 ≤ 134 · 10^111 · 2^40 · 40000^64`. -/
theorem oddCrossShiftWeight_64_le :
    tableShiftNat gramTable 1577955 64 ≤ 134 * 10 ^ 111 * 2 ^ 40 * 40000 ^ 64 :=
  Nat.le_of_ble_eq_true oddCrossShiftWeight_64_check

/-- **The sum of order `1` of the rates of the November `Q`** for the radial function of a
cross pair: `tableShiftNat gramTable 1577955 1 ≤ 522 · 2^40 · 40000`. -/
theorem oddCrossShiftWeight_one_le :
    tableShiftNat gramTable 1577955 1 ≤ 522 * 2 ^ 40 * 40000 ^ 1 :=
  Nat.le_of_ble_eq_true oddCrossShiftWeight_one_check

end NavierStokes.Nonuniqueness.Exact.November
