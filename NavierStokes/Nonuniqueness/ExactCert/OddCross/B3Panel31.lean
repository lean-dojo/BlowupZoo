/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P31A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P31B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P31A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P31B

/-!
# The kernel of the cross pairs of the block `3` on panel `31`

## Motivation

What do the `32` nodes of panel `31` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `15` to `19`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB3P31`, `oddCrossAbsB3P31` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB3P31`, `oddCrossPanelB3P31` (one example): the literal is
  `oddCrossPanelSum 3 31` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B3P31A.lean` and `B3P31B.lean`. `B3Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `31` the output of `oddCrossOut 3` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB3P31 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 3 31 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB3P31N0, oddCrossFlagB3P31N1, oddCrossFlagB3P31N2,
    oddCrossFlagB3P31N3, oddCrossFlagB3P31N4, oddCrossFlagB3P31N5,
    oddCrossFlagB3P31N6, oddCrossFlagB3P31N7, oddCrossFlagB3P31N8,
    oddCrossFlagB3P31N9, oddCrossFlagB3P31N10, oddCrossFlagB3P31N11,
    oddCrossFlagB3P31N12, oddCrossFlagB3P31N13, oddCrossFlagB3P31N14,
    oddCrossFlagB3P31N15, oddCrossFlagB3P31N16, oddCrossFlagB3P31N17,
    oddCrossFlagB3P31N18, oddCrossFlagB3P31N19, oddCrossFlagB3P31N20,
    oddCrossFlagB3P31N21, oddCrossFlagB3P31N22, oddCrossFlagB3P31N23,
    oddCrossFlagB3P31N24, oddCrossFlagB3P31N25, oddCrossFlagB3P31N26,
    oddCrossFlagB3P31N27, oddCrossFlagB3P31N28, oddCrossFlagB3P31N29,
    oddCrossFlagB3P31N30, oddCrossFlagB3P31N31]

/-- At all `32` nodes of panel `31` the sums of the coefficients of the table rows of the five
stored fields of the block `3` pass their test. -/
theorem oddCrossAbsB3P31 : ∀ i < 32, oddCrossAbsOk 3 31 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB3P31N0.2, oddCrossB3P31N1.2, oddCrossB3P31N2.2,
    oddCrossB3P31N3.2, oddCrossB3P31N4.2, oddCrossB3P31N5.2,
    oddCrossB3P31N6.2, oddCrossB3P31N7.2, oddCrossB3P31N8.2,
    oddCrossB3P31N9.2, oddCrossB3P31N10.2, oddCrossB3P31N11.2,
    oddCrossB3P31N12.2, oddCrossB3P31N13.2, oddCrossB3P31N14.2,
    oddCrossB3P31N15.2, oddCrossB3P31N16.2, oddCrossB3P31N17.2,
    oddCrossB3P31N18.2, oddCrossB3P31N19.2, oddCrossB3P31N20.2,
    oddCrossB3P31N21.2, oddCrossB3P31N22.2, oddCrossB3P31N23.2,
    oddCrossB3P31N24.2, oddCrossB3P31N25.2, oddCrossB3P31N26.2,
    oddCrossB3P31N27.2, oddCrossB3P31N28.2, oddCrossB3P31N29.2,
    oddCrossB3P31N30.2, oddCrossB3P31N31.2]

/-- The pair rows of the `32` nodes of panel `31` of the block `3` with the node weights, plus
the bias. -/
def oddCrossPanelLitB3P31 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 31 0 : ℤ) * pairsWide 930 oddCrossLitB3P31N0 +
      (gramNodeWeight 31 1 : ℤ) * pairsWide 930 oddCrossLitB3P31N1 +
      (gramNodeWeight 31 2 : ℤ) * pairsWide 930 oddCrossLitB3P31N2 +
      (gramNodeWeight 31 3 : ℤ) * pairsWide 930 oddCrossLitB3P31N3 +
      (gramNodeWeight 31 4 : ℤ) * pairsWide 930 oddCrossLitB3P31N4 +
      (gramNodeWeight 31 5 : ℤ) * pairsWide 930 oddCrossLitB3P31N5 +
      (gramNodeWeight 31 6 : ℤ) * pairsWide 930 oddCrossLitB3P31N6 +
      (gramNodeWeight 31 7 : ℤ) * pairsWide 930 oddCrossLitB3P31N7 +
      (gramNodeWeight 31 8 : ℤ) * pairsWide 930 oddCrossLitB3P31N8 +
      (gramNodeWeight 31 9 : ℤ) * pairsWide 930 oddCrossLitB3P31N9 +
      (gramNodeWeight 31 10 : ℤ) * pairsWide 930 oddCrossLitB3P31N10 +
      (gramNodeWeight 31 11 : ℤ) * pairsWide 930 oddCrossLitB3P31N11 +
      (gramNodeWeight 31 12 : ℤ) * pairsWide 930 oddCrossLitB3P31N12 +
      (gramNodeWeight 31 13 : ℤ) * pairsWide 930 oddCrossLitB3P31N13 +
      (gramNodeWeight 31 14 : ℤ) * pairsWide 930 oddCrossLitB3P31N14 +
      (gramNodeWeight 31 15 : ℤ) * pairsWide 930 oddCrossLitB3P31N15 +
      (gramNodeWeight 31 16 : ℤ) * pairsWide 930 oddCrossLitB3P31N16 +
      (gramNodeWeight 31 17 : ℤ) * pairsWide 930 oddCrossLitB3P31N17 +
      (gramNodeWeight 31 18 : ℤ) * pairsWide 930 oddCrossLitB3P31N18 +
      (gramNodeWeight 31 19 : ℤ) * pairsWide 930 oddCrossLitB3P31N19 +
      (gramNodeWeight 31 20 : ℤ) * pairsWide 930 oddCrossLitB3P31N20 +
      (gramNodeWeight 31 21 : ℤ) * pairsWide 930 oddCrossLitB3P31N21 +
      (gramNodeWeight 31 22 : ℤ) * pairsWide 930 oddCrossLitB3P31N22 +
      (gramNodeWeight 31 23 : ℤ) * pairsWide 930 oddCrossLitB3P31N23 +
      (gramNodeWeight 31 24 : ℤ) * pairsWide 930 oddCrossLitB3P31N24 +
      (gramNodeWeight 31 25 : ℤ) * pairsWide 930 oddCrossLitB3P31N25 +
      (gramNodeWeight 31 26 : ℤ) * pairsWide 930 oddCrossLitB3P31N26 +
      (gramNodeWeight 31 27 : ℤ) * pairsWide 930 oddCrossLitB3P31N27 +
      (gramNodeWeight 31 28 : ℤ) * pairsWide 930 oddCrossLitB3P31N28 +
      (gramNodeWeight 31 29 : ℤ) * pairsWide 930 oddCrossLitB3P31N29 +
      (gramNodeWeight 31 30 : ℤ) * pairsWide 930 oddCrossLitB3P31N30 +
      (gramNodeWeight 31 31 : ℤ) * pairsWide 930 oddCrossLitB3P31N31 +
      zBias 256 930))

/-- The literal of panel `31` of the block `3` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB3P31 :
    (oddCrossPanelLitB3P31 : ℤ) = oddCrossPanelSum 3 31 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB3P31 : ℤ) =
      (gramNodeWeight 31 0 : ℤ) * pairsWide 930 oddCrossLitB3P31N0 +
      (gramNodeWeight 31 1 : ℤ) * pairsWide 930 oddCrossLitB3P31N1 +
      (gramNodeWeight 31 2 : ℤ) * pairsWide 930 oddCrossLitB3P31N2 +
      (gramNodeWeight 31 3 : ℤ) * pairsWide 930 oddCrossLitB3P31N3 +
      (gramNodeWeight 31 4 : ℤ) * pairsWide 930 oddCrossLitB3P31N4 +
      (gramNodeWeight 31 5 : ℤ) * pairsWide 930 oddCrossLitB3P31N5 +
      (gramNodeWeight 31 6 : ℤ) * pairsWide 930 oddCrossLitB3P31N6 +
      (gramNodeWeight 31 7 : ℤ) * pairsWide 930 oddCrossLitB3P31N7 +
      (gramNodeWeight 31 8 : ℤ) * pairsWide 930 oddCrossLitB3P31N8 +
      (gramNodeWeight 31 9 : ℤ) * pairsWide 930 oddCrossLitB3P31N9 +
      (gramNodeWeight 31 10 : ℤ) * pairsWide 930 oddCrossLitB3P31N10 +
      (gramNodeWeight 31 11 : ℤ) * pairsWide 930 oddCrossLitB3P31N11 +
      (gramNodeWeight 31 12 : ℤ) * pairsWide 930 oddCrossLitB3P31N12 +
      (gramNodeWeight 31 13 : ℤ) * pairsWide 930 oddCrossLitB3P31N13 +
      (gramNodeWeight 31 14 : ℤ) * pairsWide 930 oddCrossLitB3P31N14 +
      (gramNodeWeight 31 15 : ℤ) * pairsWide 930 oddCrossLitB3P31N15 +
      (gramNodeWeight 31 16 : ℤ) * pairsWide 930 oddCrossLitB3P31N16 +
      (gramNodeWeight 31 17 : ℤ) * pairsWide 930 oddCrossLitB3P31N17 +
      (gramNodeWeight 31 18 : ℤ) * pairsWide 930 oddCrossLitB3P31N18 +
      (gramNodeWeight 31 19 : ℤ) * pairsWide 930 oddCrossLitB3P31N19 +
      (gramNodeWeight 31 20 : ℤ) * pairsWide 930 oddCrossLitB3P31N20 +
      (gramNodeWeight 31 21 : ℤ) * pairsWide 930 oddCrossLitB3P31N21 +
      (gramNodeWeight 31 22 : ℤ) * pairsWide 930 oddCrossLitB3P31N22 +
      (gramNodeWeight 31 23 : ℤ) * pairsWide 930 oddCrossLitB3P31N23 +
      (gramNodeWeight 31 24 : ℤ) * pairsWide 930 oddCrossLitB3P31N24 +
      (gramNodeWeight 31 25 : ℤ) * pairsWide 930 oddCrossLitB3P31N25 +
      (gramNodeWeight 31 26 : ℤ) * pairsWide 930 oddCrossLitB3P31N26 +
      (gramNodeWeight 31 27 : ℤ) * pairsWide 930 oddCrossLitB3P31N27 +
      (gramNodeWeight 31 28 : ℤ) * pairsWide 930 oddCrossLitB3P31N28 +
      (gramNodeWeight 31 29 : ℤ) * pairsWide 930 oddCrossLitB3P31N29 +
      (gramNodeWeight 31 30 : ℤ) * pairsWide 930 oddCrossLitB3P31N30 +
      (gramNodeWeight 31 31 : ℤ) * pairsWide 930 oddCrossLitB3P31N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB3P31 : ℤ) =
          (gramNodeWeight 31 0 : ℤ) * pairsWide 930 oddCrossLitB3P31N0 +
          (gramNodeWeight 31 1 : ℤ) * pairsWide 930 oddCrossLitB3P31N1 +
          (gramNodeWeight 31 2 : ℤ) * pairsWide 930 oddCrossLitB3P31N2 +
          (gramNodeWeight 31 3 : ℤ) * pairsWide 930 oddCrossLitB3P31N3 +
          (gramNodeWeight 31 4 : ℤ) * pairsWide 930 oddCrossLitB3P31N4 +
          (gramNodeWeight 31 5 : ℤ) * pairsWide 930 oddCrossLitB3P31N5 +
          (gramNodeWeight 31 6 : ℤ) * pairsWide 930 oddCrossLitB3P31N6 +
          (gramNodeWeight 31 7 : ℤ) * pairsWide 930 oddCrossLitB3P31N7 +
          (gramNodeWeight 31 8 : ℤ) * pairsWide 930 oddCrossLitB3P31N8 +
          (gramNodeWeight 31 9 : ℤ) * pairsWide 930 oddCrossLitB3P31N9 +
          (gramNodeWeight 31 10 : ℤ) * pairsWide 930 oddCrossLitB3P31N10 +
          (gramNodeWeight 31 11 : ℤ) * pairsWide 930 oddCrossLitB3P31N11 +
          (gramNodeWeight 31 12 : ℤ) * pairsWide 930 oddCrossLitB3P31N12 +
          (gramNodeWeight 31 13 : ℤ) * pairsWide 930 oddCrossLitB3P31N13 +
          (gramNodeWeight 31 14 : ℤ) * pairsWide 930 oddCrossLitB3P31N14 +
          (gramNodeWeight 31 15 : ℤ) * pairsWide 930 oddCrossLitB3P31N15 +
          (gramNodeWeight 31 16 : ℤ) * pairsWide 930 oddCrossLitB3P31N16 +
          (gramNodeWeight 31 17 : ℤ) * pairsWide 930 oddCrossLitB3P31N17 +
          (gramNodeWeight 31 18 : ℤ) * pairsWide 930 oddCrossLitB3P31N18 +
          (gramNodeWeight 31 19 : ℤ) * pairsWide 930 oddCrossLitB3P31N19 +
          (gramNodeWeight 31 20 : ℤ) * pairsWide 930 oddCrossLitB3P31N20 +
          (gramNodeWeight 31 21 : ℤ) * pairsWide 930 oddCrossLitB3P31N21 +
          (gramNodeWeight 31 22 : ℤ) * pairsWide 930 oddCrossLitB3P31N22 +
          (gramNodeWeight 31 23 : ℤ) * pairsWide 930 oddCrossLitB3P31N23 +
          (gramNodeWeight 31 24 : ℤ) * pairsWide 930 oddCrossLitB3P31N24 +
          (gramNodeWeight 31 25 : ℤ) * pairsWide 930 oddCrossLitB3P31N25 +
          (gramNodeWeight 31 26 : ℤ) * pairsWide 930 oddCrossLitB3P31N26 +
          (gramNodeWeight 31 27 : ℤ) * pairsWide 930 oddCrossLitB3P31N27 +
          (gramNodeWeight 31 28 : ℤ) * pairsWide 930 oddCrossLitB3P31N28 +
          (gramNodeWeight 31 29 : ℤ) * pairsWide 930 oddCrossLitB3P31N29 +
          (gramNodeWeight 31 30 : ℤ) * pairsWide 930 oddCrossLitB3P31N30 +
          (gramNodeWeight 31 31 : ℤ) * pairsWide 930 oddCrossLitB3P31N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB3P31N0.1, oddCrossB3P31N1.1, oddCrossB3P31N2.1,
    oddCrossB3P31N3.1, oddCrossB3P31N4.1, oddCrossB3P31N5.1,
    oddCrossB3P31N6.1, oddCrossB3P31N7.1, oddCrossB3P31N8.1,
    oddCrossB3P31N9.1, oddCrossB3P31N10.1, oddCrossB3P31N11.1,
    oddCrossB3P31N12.1, oddCrossB3P31N13.1, oddCrossB3P31N14.1,
    oddCrossB3P31N15.1, oddCrossB3P31N16.1, oddCrossB3P31N17.1,
    oddCrossB3P31N18.1, oddCrossB3P31N19.1, oddCrossB3P31N20.1,
    oddCrossB3P31N21.1, oddCrossB3P31N22.1, oddCrossB3P31N23.1,
    oddCrossB3P31N24.1, oddCrossB3P31N25.1, oddCrossB3P31N26.1,
    oddCrossB3P31N27.1, oddCrossB3P31N28.1, oddCrossB3P31N29.1,
    oddCrossB3P31N30.1, oddCrossB3P31N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
