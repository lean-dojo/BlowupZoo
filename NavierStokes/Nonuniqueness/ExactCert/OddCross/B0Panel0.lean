/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0P0A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0P0B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0P0A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0P0B

/-!
# The kernel of the cross pairs of the block `0` on panel `0`

## Motivation

What do the `32` nodes of panel `0` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `0` to `4`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB0P0`, `oddCrossAbsB0P0` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB0P0`, `oddCrossPanelB0P0` (one example): the literal is `oddCrossPanelSum 0 0`
  plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B0P0A.lean` and `B0P0B.lean`. `B0Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `0` the output of `oddCrossOut 0` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB0P0 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 0 0 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB0P0N0, oddCrossFlagB0P0N1, oddCrossFlagB0P0N2,
    oddCrossFlagB0P0N3, oddCrossFlagB0P0N4, oddCrossFlagB0P0N5,
    oddCrossFlagB0P0N6, oddCrossFlagB0P0N7, oddCrossFlagB0P0N8,
    oddCrossFlagB0P0N9, oddCrossFlagB0P0N10, oddCrossFlagB0P0N11,
    oddCrossFlagB0P0N12, oddCrossFlagB0P0N13, oddCrossFlagB0P0N14,
    oddCrossFlagB0P0N15, oddCrossFlagB0P0N16, oddCrossFlagB0P0N17,
    oddCrossFlagB0P0N18, oddCrossFlagB0P0N19, oddCrossFlagB0P0N20,
    oddCrossFlagB0P0N21, oddCrossFlagB0P0N22, oddCrossFlagB0P0N23,
    oddCrossFlagB0P0N24, oddCrossFlagB0P0N25, oddCrossFlagB0P0N26,
    oddCrossFlagB0P0N27, oddCrossFlagB0P0N28, oddCrossFlagB0P0N29,
    oddCrossFlagB0P0N30, oddCrossFlagB0P0N31]

/-- At all `32` nodes of panel `0` the sums of the coefficients of the table rows of the five
stored fields of the block `0` pass their test. -/
theorem oddCrossAbsB0P0 : ∀ i < 32, oddCrossAbsOk 0 0 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB0P0N0.2, oddCrossB0P0N1.2, oddCrossB0P0N2.2,
    oddCrossB0P0N3.2, oddCrossB0P0N4.2, oddCrossB0P0N5.2,
    oddCrossB0P0N6.2, oddCrossB0P0N7.2, oddCrossB0P0N8.2,
    oddCrossB0P0N9.2, oddCrossB0P0N10.2, oddCrossB0P0N11.2,
    oddCrossB0P0N12.2, oddCrossB0P0N13.2, oddCrossB0P0N14.2,
    oddCrossB0P0N15.2, oddCrossB0P0N16.2, oddCrossB0P0N17.2,
    oddCrossB0P0N18.2, oddCrossB0P0N19.2, oddCrossB0P0N20.2,
    oddCrossB0P0N21.2, oddCrossB0P0N22.2, oddCrossB0P0N23.2,
    oddCrossB0P0N24.2, oddCrossB0P0N25.2, oddCrossB0P0N26.2,
    oddCrossB0P0N27.2, oddCrossB0P0N28.2, oddCrossB0P0N29.2,
    oddCrossB0P0N30.2, oddCrossB0P0N31.2]

/-- The pair rows of the `32` nodes of panel `0` of the block `0` with the node weights, plus the
bias. -/
def oddCrossPanelLitB0P0 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 0 0 : ℤ) * pairsWide 930 oddCrossLitB0P0N0 +
      (gramNodeWeight 0 1 : ℤ) * pairsWide 930 oddCrossLitB0P0N1 +
      (gramNodeWeight 0 2 : ℤ) * pairsWide 930 oddCrossLitB0P0N2 +
      (gramNodeWeight 0 3 : ℤ) * pairsWide 930 oddCrossLitB0P0N3 +
      (gramNodeWeight 0 4 : ℤ) * pairsWide 930 oddCrossLitB0P0N4 +
      (gramNodeWeight 0 5 : ℤ) * pairsWide 930 oddCrossLitB0P0N5 +
      (gramNodeWeight 0 6 : ℤ) * pairsWide 930 oddCrossLitB0P0N6 +
      (gramNodeWeight 0 7 : ℤ) * pairsWide 930 oddCrossLitB0P0N7 +
      (gramNodeWeight 0 8 : ℤ) * pairsWide 930 oddCrossLitB0P0N8 +
      (gramNodeWeight 0 9 : ℤ) * pairsWide 930 oddCrossLitB0P0N9 +
      (gramNodeWeight 0 10 : ℤ) * pairsWide 930 oddCrossLitB0P0N10 +
      (gramNodeWeight 0 11 : ℤ) * pairsWide 930 oddCrossLitB0P0N11 +
      (gramNodeWeight 0 12 : ℤ) * pairsWide 930 oddCrossLitB0P0N12 +
      (gramNodeWeight 0 13 : ℤ) * pairsWide 930 oddCrossLitB0P0N13 +
      (gramNodeWeight 0 14 : ℤ) * pairsWide 930 oddCrossLitB0P0N14 +
      (gramNodeWeight 0 15 : ℤ) * pairsWide 930 oddCrossLitB0P0N15 +
      (gramNodeWeight 0 16 : ℤ) * pairsWide 930 oddCrossLitB0P0N16 +
      (gramNodeWeight 0 17 : ℤ) * pairsWide 930 oddCrossLitB0P0N17 +
      (gramNodeWeight 0 18 : ℤ) * pairsWide 930 oddCrossLitB0P0N18 +
      (gramNodeWeight 0 19 : ℤ) * pairsWide 930 oddCrossLitB0P0N19 +
      (gramNodeWeight 0 20 : ℤ) * pairsWide 930 oddCrossLitB0P0N20 +
      (gramNodeWeight 0 21 : ℤ) * pairsWide 930 oddCrossLitB0P0N21 +
      (gramNodeWeight 0 22 : ℤ) * pairsWide 930 oddCrossLitB0P0N22 +
      (gramNodeWeight 0 23 : ℤ) * pairsWide 930 oddCrossLitB0P0N23 +
      (gramNodeWeight 0 24 : ℤ) * pairsWide 930 oddCrossLitB0P0N24 +
      (gramNodeWeight 0 25 : ℤ) * pairsWide 930 oddCrossLitB0P0N25 +
      (gramNodeWeight 0 26 : ℤ) * pairsWide 930 oddCrossLitB0P0N26 +
      (gramNodeWeight 0 27 : ℤ) * pairsWide 930 oddCrossLitB0P0N27 +
      (gramNodeWeight 0 28 : ℤ) * pairsWide 930 oddCrossLitB0P0N28 +
      (gramNodeWeight 0 29 : ℤ) * pairsWide 930 oddCrossLitB0P0N29 +
      (gramNodeWeight 0 30 : ℤ) * pairsWide 930 oddCrossLitB0P0N30 +
      (gramNodeWeight 0 31 : ℤ) * pairsWide 930 oddCrossLitB0P0N31 +
      zBias 256 930))

/-- The literal of panel `0` of the block `0` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB0P0 :
    (oddCrossPanelLitB0P0 : ℤ) = oddCrossPanelSum 0 0 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB0P0 : ℤ) =
      (gramNodeWeight 0 0 : ℤ) * pairsWide 930 oddCrossLitB0P0N0 +
      (gramNodeWeight 0 1 : ℤ) * pairsWide 930 oddCrossLitB0P0N1 +
      (gramNodeWeight 0 2 : ℤ) * pairsWide 930 oddCrossLitB0P0N2 +
      (gramNodeWeight 0 3 : ℤ) * pairsWide 930 oddCrossLitB0P0N3 +
      (gramNodeWeight 0 4 : ℤ) * pairsWide 930 oddCrossLitB0P0N4 +
      (gramNodeWeight 0 5 : ℤ) * pairsWide 930 oddCrossLitB0P0N5 +
      (gramNodeWeight 0 6 : ℤ) * pairsWide 930 oddCrossLitB0P0N6 +
      (gramNodeWeight 0 7 : ℤ) * pairsWide 930 oddCrossLitB0P0N7 +
      (gramNodeWeight 0 8 : ℤ) * pairsWide 930 oddCrossLitB0P0N8 +
      (gramNodeWeight 0 9 : ℤ) * pairsWide 930 oddCrossLitB0P0N9 +
      (gramNodeWeight 0 10 : ℤ) * pairsWide 930 oddCrossLitB0P0N10 +
      (gramNodeWeight 0 11 : ℤ) * pairsWide 930 oddCrossLitB0P0N11 +
      (gramNodeWeight 0 12 : ℤ) * pairsWide 930 oddCrossLitB0P0N12 +
      (gramNodeWeight 0 13 : ℤ) * pairsWide 930 oddCrossLitB0P0N13 +
      (gramNodeWeight 0 14 : ℤ) * pairsWide 930 oddCrossLitB0P0N14 +
      (gramNodeWeight 0 15 : ℤ) * pairsWide 930 oddCrossLitB0P0N15 +
      (gramNodeWeight 0 16 : ℤ) * pairsWide 930 oddCrossLitB0P0N16 +
      (gramNodeWeight 0 17 : ℤ) * pairsWide 930 oddCrossLitB0P0N17 +
      (gramNodeWeight 0 18 : ℤ) * pairsWide 930 oddCrossLitB0P0N18 +
      (gramNodeWeight 0 19 : ℤ) * pairsWide 930 oddCrossLitB0P0N19 +
      (gramNodeWeight 0 20 : ℤ) * pairsWide 930 oddCrossLitB0P0N20 +
      (gramNodeWeight 0 21 : ℤ) * pairsWide 930 oddCrossLitB0P0N21 +
      (gramNodeWeight 0 22 : ℤ) * pairsWide 930 oddCrossLitB0P0N22 +
      (gramNodeWeight 0 23 : ℤ) * pairsWide 930 oddCrossLitB0P0N23 +
      (gramNodeWeight 0 24 : ℤ) * pairsWide 930 oddCrossLitB0P0N24 +
      (gramNodeWeight 0 25 : ℤ) * pairsWide 930 oddCrossLitB0P0N25 +
      (gramNodeWeight 0 26 : ℤ) * pairsWide 930 oddCrossLitB0P0N26 +
      (gramNodeWeight 0 27 : ℤ) * pairsWide 930 oddCrossLitB0P0N27 +
      (gramNodeWeight 0 28 : ℤ) * pairsWide 930 oddCrossLitB0P0N28 +
      (gramNodeWeight 0 29 : ℤ) * pairsWide 930 oddCrossLitB0P0N29 +
      (gramNodeWeight 0 30 : ℤ) * pairsWide 930 oddCrossLitB0P0N30 +
      (gramNodeWeight 0 31 : ℤ) * pairsWide 930 oddCrossLitB0P0N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB0P0 : ℤ) =
          (gramNodeWeight 0 0 : ℤ) * pairsWide 930 oddCrossLitB0P0N0 +
          (gramNodeWeight 0 1 : ℤ) * pairsWide 930 oddCrossLitB0P0N1 +
          (gramNodeWeight 0 2 : ℤ) * pairsWide 930 oddCrossLitB0P0N2 +
          (gramNodeWeight 0 3 : ℤ) * pairsWide 930 oddCrossLitB0P0N3 +
          (gramNodeWeight 0 4 : ℤ) * pairsWide 930 oddCrossLitB0P0N4 +
          (gramNodeWeight 0 5 : ℤ) * pairsWide 930 oddCrossLitB0P0N5 +
          (gramNodeWeight 0 6 : ℤ) * pairsWide 930 oddCrossLitB0P0N6 +
          (gramNodeWeight 0 7 : ℤ) * pairsWide 930 oddCrossLitB0P0N7 +
          (gramNodeWeight 0 8 : ℤ) * pairsWide 930 oddCrossLitB0P0N8 +
          (gramNodeWeight 0 9 : ℤ) * pairsWide 930 oddCrossLitB0P0N9 +
          (gramNodeWeight 0 10 : ℤ) * pairsWide 930 oddCrossLitB0P0N10 +
          (gramNodeWeight 0 11 : ℤ) * pairsWide 930 oddCrossLitB0P0N11 +
          (gramNodeWeight 0 12 : ℤ) * pairsWide 930 oddCrossLitB0P0N12 +
          (gramNodeWeight 0 13 : ℤ) * pairsWide 930 oddCrossLitB0P0N13 +
          (gramNodeWeight 0 14 : ℤ) * pairsWide 930 oddCrossLitB0P0N14 +
          (gramNodeWeight 0 15 : ℤ) * pairsWide 930 oddCrossLitB0P0N15 +
          (gramNodeWeight 0 16 : ℤ) * pairsWide 930 oddCrossLitB0P0N16 +
          (gramNodeWeight 0 17 : ℤ) * pairsWide 930 oddCrossLitB0P0N17 +
          (gramNodeWeight 0 18 : ℤ) * pairsWide 930 oddCrossLitB0P0N18 +
          (gramNodeWeight 0 19 : ℤ) * pairsWide 930 oddCrossLitB0P0N19 +
          (gramNodeWeight 0 20 : ℤ) * pairsWide 930 oddCrossLitB0P0N20 +
          (gramNodeWeight 0 21 : ℤ) * pairsWide 930 oddCrossLitB0P0N21 +
          (gramNodeWeight 0 22 : ℤ) * pairsWide 930 oddCrossLitB0P0N22 +
          (gramNodeWeight 0 23 : ℤ) * pairsWide 930 oddCrossLitB0P0N23 +
          (gramNodeWeight 0 24 : ℤ) * pairsWide 930 oddCrossLitB0P0N24 +
          (gramNodeWeight 0 25 : ℤ) * pairsWide 930 oddCrossLitB0P0N25 +
          (gramNodeWeight 0 26 : ℤ) * pairsWide 930 oddCrossLitB0P0N26 +
          (gramNodeWeight 0 27 : ℤ) * pairsWide 930 oddCrossLitB0P0N27 +
          (gramNodeWeight 0 28 : ℤ) * pairsWide 930 oddCrossLitB0P0N28 +
          (gramNodeWeight 0 29 : ℤ) * pairsWide 930 oddCrossLitB0P0N29 +
          (gramNodeWeight 0 30 : ℤ) * pairsWide 930 oddCrossLitB0P0N30 +
          (gramNodeWeight 0 31 : ℤ) * pairsWide 930 oddCrossLitB0P0N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB0P0N0.1, oddCrossB0P0N1.1, oddCrossB0P0N2.1,
    oddCrossB0P0N3.1, oddCrossB0P0N4.1, oddCrossB0P0N5.1,
    oddCrossB0P0N6.1, oddCrossB0P0N7.1, oddCrossB0P0N8.1,
    oddCrossB0P0N9.1, oddCrossB0P0N10.1, oddCrossB0P0N11.1,
    oddCrossB0P0N12.1, oddCrossB0P0N13.1, oddCrossB0P0N14.1,
    oddCrossB0P0N15.1, oddCrossB0P0N16.1, oddCrossB0P0N17.1,
    oddCrossB0P0N18.1, oddCrossB0P0N19.1, oddCrossB0P0N20.1,
    oddCrossB0P0N21.1, oddCrossB0P0N22.1, oddCrossB0P0N23.1,
    oddCrossB0P0N24.1, oddCrossB0P0N25.1, oddCrossB0P0N26.1,
    oddCrossB0P0N27.1, oddCrossB0P0N28.1, oddCrossB0P0N29.1,
    oddCrossB0P0N30.1, oddCrossB0P0N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
