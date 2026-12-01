/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.RemainderNumbers

/-!
# The weights of the modes for the remainder of the rule of the ball: the natural-number checks

## Motivation

The remainder of the rule over the ball for the columns of the bound (4.78) of Hou, Wang and
Yang (arXiv:2509.25116v3, p. 43) needs bounds of the derivatives of the orders `1` and `64` of
the radial functions. `RemainderNumbers.lean` reduces them to tests on numbers. Which of these
tests does the kernel pass, and with which numbers?

## The idea

The part "modes times table" of the bound weighs the band `b` of a table (the frequencies up to
`64 b` in `β`) with a sum over the 300 radial modes of `Q` at the base rate
`1/32 + 25/4 + (64 b + 127) / 22`. The test `weightsOk n` asks, band by band, that a natural
number `r` over `40000` is at least this rate and that the natural sum
`tableShiftNat gramTable r n` is at most `B · 2^40 · 40000^n`. For the `34` bands of the lists
`columnBandSum i` the numbers `r` are the rates rounded up, and the bounds `B` are the sums
rounded up at the order `1` and powers of ten above the sums at the order `64`. The three
checks are evaluations of natural numbers by the kernel.

## Main results

All for one example, the 34 bands of the November data.

* `bandRateNumerators`, `weightBoundsOne`, `weightBoundsHigh` (definitions): the numerators of
  the rates over `40000` and the bounds of the weights at the orders `1` and `64`.
* `weightsOk_one`, `weightsOk_high`: the lists pass `weightsOk 1 0` and `weightsOk 64 0`.
* `length_columnBandSum_le`: every list `columnBandSum i` has at most `34` bands, the length of
  the three lists.

## Relations

`weightsOk`, `bandWeightedSum_le_bandBoundSum`, `columnRadialBound_one_le`,
`columnRadialBound_64_le` (`RemainderNumbers.lean`) take these lists as `rs` and `Bs`;
`columnBandSum` (`ColumnBudgets.lean`); `Forcing.tableShiftNat`, `November.gramTable`.

## What stays open

The tests on rational numbers of `RemainderNumbers.lean` (`tableTableOk`, `mixedSumOk`, the
nonnegativity of the lists) are not checked here: decided on the rational lists as they are
defined, they do not end in the kernel. `ExactCert/OddPrograms/ColumnRemainderChecks.lean`
checks them on the lists read as stored rows of natural numbers, with `T = 144251 · 10^5`,
`K = 11868865` at the order `1` and `T = 328749 · 10^122`, `K = 7 · 10^122` at the order `64`,
and `RemainderBound.lean` has the remainder, below `4 · 10^(-15)`.
-/

@[expose] public section

open PDE.Analysis

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-- The numerators over `40000` of the base rates of the `34` bands: the band `b` has
`⌈40000 (4422 + 32 (64 b + 127)) / 704⌉`. -/
def bandRateNumerators : List ℕ :=
  [482160, 598523, 714887, 831250, 947614, 1063978, 1180341, 1296705, 1413069, 1529432, 1645796,
    1762160, 1878523, 1994887, 2111250, 2227614, 2343978, 2460341, 2576705, 2693069, 2809432,
    2925796, 3042160, 3158523, 3274887, 3391250, 3507614, 3623978, 3740341, 3856705, 3973069,
    4089432, 4205796, 4322160]

/-- Bounds of the weights of the modes of the `34` bands at the order `1`: the natural sums
`tableShiftNat gramTable r 1` over `2^40 · 40000`, rounded up. -/
def weightBoundsOne : List ℕ :=
  [165, 203, 241, 279, 317, 355, 393, 430, 468, 506, 544, 582, 620, 658, 695, 733, 771, 809, 847,
    885, 923, 961, 998, 1036, 1074, 1112, 1150, 1188, 1226, 1264, 1301, 1339, 1377, 1415]

/-- Bounds of the weights of the modes of the `34` bands at the order `64`: for each band the
power of ten above the natural sum `tableShiftNat gramTable r 64` over `2^40 · 40000^64`. -/
def weightBoundsHigh : List ℕ :=
  [99, 101, 103, 105, 106, 108, 109, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 122,
    123, 124, 125, 126, 127, 127, 128, 129, 129, 130, 131, 131, 132, 133, 133].map fun d ↦ 10 ^ d

/-- **The weights of the modes at the order `1` pass their test**: for each of the `34` bands
the rate is at most its numerator over `40000`, and the natural sum of the table of the row
budgets at this rate is at most the bound, a kernel evaluation of natural numbers. -/
theorem weightsOk_one : weightsOk 1 0 bandRateNumerators weightBoundsOne = true := by
  cega

/-- **The weights of the modes at the order `64` pass their test**, with the powers of ten as
bounds, a kernel evaluation of natural numbers. -/
theorem weightsOk_high : weightsOk 64 0 bandRateNumerators weightBoundsHigh = true := by
  cega

/-- **Every band list `columnBandSum i` of the one budget of the columns has at most `34`
bands**, a kernel evaluation of the lengths of the three lists. -/
theorem length_columnBandSum_le : ∀ i, (columnBandSum i).length ≤ 34 := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddBall
