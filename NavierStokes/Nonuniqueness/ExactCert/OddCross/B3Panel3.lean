/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P3A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P3B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P3A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P3B

/-!
# The kernel of the cross pairs of the block `3` on panel `3`

## Motivation

What do the `32` nodes of panel `3` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `15` to `19`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB3P3`, `oddCrossAbsB3P3` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB3P3`, `oddCrossPanelB3P3` (one example): the literal is `oddCrossPanelSum 3 3`
  plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B3P3A.lean` and `B3P3B.lean`. `B3Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `3` the output of `oddCrossOut 3` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB3P3 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 3 3 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB3P3N0, oddCrossFlagB3P3N1, oddCrossFlagB3P3N2,
    oddCrossFlagB3P3N3, oddCrossFlagB3P3N4, oddCrossFlagB3P3N5,
    oddCrossFlagB3P3N6, oddCrossFlagB3P3N7, oddCrossFlagB3P3N8,
    oddCrossFlagB3P3N9, oddCrossFlagB3P3N10, oddCrossFlagB3P3N11,
    oddCrossFlagB3P3N12, oddCrossFlagB3P3N13, oddCrossFlagB3P3N14,
    oddCrossFlagB3P3N15, oddCrossFlagB3P3N16, oddCrossFlagB3P3N17,
    oddCrossFlagB3P3N18, oddCrossFlagB3P3N19, oddCrossFlagB3P3N20,
    oddCrossFlagB3P3N21, oddCrossFlagB3P3N22, oddCrossFlagB3P3N23,
    oddCrossFlagB3P3N24, oddCrossFlagB3P3N25, oddCrossFlagB3P3N26,
    oddCrossFlagB3P3N27, oddCrossFlagB3P3N28, oddCrossFlagB3P3N29,
    oddCrossFlagB3P3N30, oddCrossFlagB3P3N31]

/-- At all `32` nodes of panel `3` the sums of the coefficients of the table rows of the five
stored fields of the block `3` pass their test. -/
theorem oddCrossAbsB3P3 : ∀ i < 32, oddCrossAbsOk 3 3 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB3P3N0.2, oddCrossB3P3N1.2, oddCrossB3P3N2.2,
    oddCrossB3P3N3.2, oddCrossB3P3N4.2, oddCrossB3P3N5.2,
    oddCrossB3P3N6.2, oddCrossB3P3N7.2, oddCrossB3P3N8.2,
    oddCrossB3P3N9.2, oddCrossB3P3N10.2, oddCrossB3P3N11.2,
    oddCrossB3P3N12.2, oddCrossB3P3N13.2, oddCrossB3P3N14.2,
    oddCrossB3P3N15.2, oddCrossB3P3N16.2, oddCrossB3P3N17.2,
    oddCrossB3P3N18.2, oddCrossB3P3N19.2, oddCrossB3P3N20.2,
    oddCrossB3P3N21.2, oddCrossB3P3N22.2, oddCrossB3P3N23.2,
    oddCrossB3P3N24.2, oddCrossB3P3N25.2, oddCrossB3P3N26.2,
    oddCrossB3P3N27.2, oddCrossB3P3N28.2, oddCrossB3P3N29.2,
    oddCrossB3P3N30.2, oddCrossB3P3N31.2]

/-- The pair rows of the `32` nodes of panel `3` of the block `3` with the node weights, plus the
bias. -/
def oddCrossPanelLitB3P3 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 3 0 : ℤ) * pairsWide 930 oddCrossLitB3P3N0 +
      (gramNodeWeight 3 1 : ℤ) * pairsWide 930 oddCrossLitB3P3N1 +
      (gramNodeWeight 3 2 : ℤ) * pairsWide 930 oddCrossLitB3P3N2 +
      (gramNodeWeight 3 3 : ℤ) * pairsWide 930 oddCrossLitB3P3N3 +
      (gramNodeWeight 3 4 : ℤ) * pairsWide 930 oddCrossLitB3P3N4 +
      (gramNodeWeight 3 5 : ℤ) * pairsWide 930 oddCrossLitB3P3N5 +
      (gramNodeWeight 3 6 : ℤ) * pairsWide 930 oddCrossLitB3P3N6 +
      (gramNodeWeight 3 7 : ℤ) * pairsWide 930 oddCrossLitB3P3N7 +
      (gramNodeWeight 3 8 : ℤ) * pairsWide 930 oddCrossLitB3P3N8 +
      (gramNodeWeight 3 9 : ℤ) * pairsWide 930 oddCrossLitB3P3N9 +
      (gramNodeWeight 3 10 : ℤ) * pairsWide 930 oddCrossLitB3P3N10 +
      (gramNodeWeight 3 11 : ℤ) * pairsWide 930 oddCrossLitB3P3N11 +
      (gramNodeWeight 3 12 : ℤ) * pairsWide 930 oddCrossLitB3P3N12 +
      (gramNodeWeight 3 13 : ℤ) * pairsWide 930 oddCrossLitB3P3N13 +
      (gramNodeWeight 3 14 : ℤ) * pairsWide 930 oddCrossLitB3P3N14 +
      (gramNodeWeight 3 15 : ℤ) * pairsWide 930 oddCrossLitB3P3N15 +
      (gramNodeWeight 3 16 : ℤ) * pairsWide 930 oddCrossLitB3P3N16 +
      (gramNodeWeight 3 17 : ℤ) * pairsWide 930 oddCrossLitB3P3N17 +
      (gramNodeWeight 3 18 : ℤ) * pairsWide 930 oddCrossLitB3P3N18 +
      (gramNodeWeight 3 19 : ℤ) * pairsWide 930 oddCrossLitB3P3N19 +
      (gramNodeWeight 3 20 : ℤ) * pairsWide 930 oddCrossLitB3P3N20 +
      (gramNodeWeight 3 21 : ℤ) * pairsWide 930 oddCrossLitB3P3N21 +
      (gramNodeWeight 3 22 : ℤ) * pairsWide 930 oddCrossLitB3P3N22 +
      (gramNodeWeight 3 23 : ℤ) * pairsWide 930 oddCrossLitB3P3N23 +
      (gramNodeWeight 3 24 : ℤ) * pairsWide 930 oddCrossLitB3P3N24 +
      (gramNodeWeight 3 25 : ℤ) * pairsWide 930 oddCrossLitB3P3N25 +
      (gramNodeWeight 3 26 : ℤ) * pairsWide 930 oddCrossLitB3P3N26 +
      (gramNodeWeight 3 27 : ℤ) * pairsWide 930 oddCrossLitB3P3N27 +
      (gramNodeWeight 3 28 : ℤ) * pairsWide 930 oddCrossLitB3P3N28 +
      (gramNodeWeight 3 29 : ℤ) * pairsWide 930 oddCrossLitB3P3N29 +
      (gramNodeWeight 3 30 : ℤ) * pairsWide 930 oddCrossLitB3P3N30 +
      (gramNodeWeight 3 31 : ℤ) * pairsWide 930 oddCrossLitB3P3N31 +
      zBias 256 930))

/-- The literal of panel `3` of the block `3` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB3P3 :
    (oddCrossPanelLitB3P3 : ℤ) = oddCrossPanelSum 3 3 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB3P3 : ℤ) =
      (gramNodeWeight 3 0 : ℤ) * pairsWide 930 oddCrossLitB3P3N0 +
      (gramNodeWeight 3 1 : ℤ) * pairsWide 930 oddCrossLitB3P3N1 +
      (gramNodeWeight 3 2 : ℤ) * pairsWide 930 oddCrossLitB3P3N2 +
      (gramNodeWeight 3 3 : ℤ) * pairsWide 930 oddCrossLitB3P3N3 +
      (gramNodeWeight 3 4 : ℤ) * pairsWide 930 oddCrossLitB3P3N4 +
      (gramNodeWeight 3 5 : ℤ) * pairsWide 930 oddCrossLitB3P3N5 +
      (gramNodeWeight 3 6 : ℤ) * pairsWide 930 oddCrossLitB3P3N6 +
      (gramNodeWeight 3 7 : ℤ) * pairsWide 930 oddCrossLitB3P3N7 +
      (gramNodeWeight 3 8 : ℤ) * pairsWide 930 oddCrossLitB3P3N8 +
      (gramNodeWeight 3 9 : ℤ) * pairsWide 930 oddCrossLitB3P3N9 +
      (gramNodeWeight 3 10 : ℤ) * pairsWide 930 oddCrossLitB3P3N10 +
      (gramNodeWeight 3 11 : ℤ) * pairsWide 930 oddCrossLitB3P3N11 +
      (gramNodeWeight 3 12 : ℤ) * pairsWide 930 oddCrossLitB3P3N12 +
      (gramNodeWeight 3 13 : ℤ) * pairsWide 930 oddCrossLitB3P3N13 +
      (gramNodeWeight 3 14 : ℤ) * pairsWide 930 oddCrossLitB3P3N14 +
      (gramNodeWeight 3 15 : ℤ) * pairsWide 930 oddCrossLitB3P3N15 +
      (gramNodeWeight 3 16 : ℤ) * pairsWide 930 oddCrossLitB3P3N16 +
      (gramNodeWeight 3 17 : ℤ) * pairsWide 930 oddCrossLitB3P3N17 +
      (gramNodeWeight 3 18 : ℤ) * pairsWide 930 oddCrossLitB3P3N18 +
      (gramNodeWeight 3 19 : ℤ) * pairsWide 930 oddCrossLitB3P3N19 +
      (gramNodeWeight 3 20 : ℤ) * pairsWide 930 oddCrossLitB3P3N20 +
      (gramNodeWeight 3 21 : ℤ) * pairsWide 930 oddCrossLitB3P3N21 +
      (gramNodeWeight 3 22 : ℤ) * pairsWide 930 oddCrossLitB3P3N22 +
      (gramNodeWeight 3 23 : ℤ) * pairsWide 930 oddCrossLitB3P3N23 +
      (gramNodeWeight 3 24 : ℤ) * pairsWide 930 oddCrossLitB3P3N24 +
      (gramNodeWeight 3 25 : ℤ) * pairsWide 930 oddCrossLitB3P3N25 +
      (gramNodeWeight 3 26 : ℤ) * pairsWide 930 oddCrossLitB3P3N26 +
      (gramNodeWeight 3 27 : ℤ) * pairsWide 930 oddCrossLitB3P3N27 +
      (gramNodeWeight 3 28 : ℤ) * pairsWide 930 oddCrossLitB3P3N28 +
      (gramNodeWeight 3 29 : ℤ) * pairsWide 930 oddCrossLitB3P3N29 +
      (gramNodeWeight 3 30 : ℤ) * pairsWide 930 oddCrossLitB3P3N30 +
      (gramNodeWeight 3 31 : ℤ) * pairsWide 930 oddCrossLitB3P3N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB3P3 : ℤ) =
          (gramNodeWeight 3 0 : ℤ) * pairsWide 930 oddCrossLitB3P3N0 +
          (gramNodeWeight 3 1 : ℤ) * pairsWide 930 oddCrossLitB3P3N1 +
          (gramNodeWeight 3 2 : ℤ) * pairsWide 930 oddCrossLitB3P3N2 +
          (gramNodeWeight 3 3 : ℤ) * pairsWide 930 oddCrossLitB3P3N3 +
          (gramNodeWeight 3 4 : ℤ) * pairsWide 930 oddCrossLitB3P3N4 +
          (gramNodeWeight 3 5 : ℤ) * pairsWide 930 oddCrossLitB3P3N5 +
          (gramNodeWeight 3 6 : ℤ) * pairsWide 930 oddCrossLitB3P3N6 +
          (gramNodeWeight 3 7 : ℤ) * pairsWide 930 oddCrossLitB3P3N7 +
          (gramNodeWeight 3 8 : ℤ) * pairsWide 930 oddCrossLitB3P3N8 +
          (gramNodeWeight 3 9 : ℤ) * pairsWide 930 oddCrossLitB3P3N9 +
          (gramNodeWeight 3 10 : ℤ) * pairsWide 930 oddCrossLitB3P3N10 +
          (gramNodeWeight 3 11 : ℤ) * pairsWide 930 oddCrossLitB3P3N11 +
          (gramNodeWeight 3 12 : ℤ) * pairsWide 930 oddCrossLitB3P3N12 +
          (gramNodeWeight 3 13 : ℤ) * pairsWide 930 oddCrossLitB3P3N13 +
          (gramNodeWeight 3 14 : ℤ) * pairsWide 930 oddCrossLitB3P3N14 +
          (gramNodeWeight 3 15 : ℤ) * pairsWide 930 oddCrossLitB3P3N15 +
          (gramNodeWeight 3 16 : ℤ) * pairsWide 930 oddCrossLitB3P3N16 +
          (gramNodeWeight 3 17 : ℤ) * pairsWide 930 oddCrossLitB3P3N17 +
          (gramNodeWeight 3 18 : ℤ) * pairsWide 930 oddCrossLitB3P3N18 +
          (gramNodeWeight 3 19 : ℤ) * pairsWide 930 oddCrossLitB3P3N19 +
          (gramNodeWeight 3 20 : ℤ) * pairsWide 930 oddCrossLitB3P3N20 +
          (gramNodeWeight 3 21 : ℤ) * pairsWide 930 oddCrossLitB3P3N21 +
          (gramNodeWeight 3 22 : ℤ) * pairsWide 930 oddCrossLitB3P3N22 +
          (gramNodeWeight 3 23 : ℤ) * pairsWide 930 oddCrossLitB3P3N23 +
          (gramNodeWeight 3 24 : ℤ) * pairsWide 930 oddCrossLitB3P3N24 +
          (gramNodeWeight 3 25 : ℤ) * pairsWide 930 oddCrossLitB3P3N25 +
          (gramNodeWeight 3 26 : ℤ) * pairsWide 930 oddCrossLitB3P3N26 +
          (gramNodeWeight 3 27 : ℤ) * pairsWide 930 oddCrossLitB3P3N27 +
          (gramNodeWeight 3 28 : ℤ) * pairsWide 930 oddCrossLitB3P3N28 +
          (gramNodeWeight 3 29 : ℤ) * pairsWide 930 oddCrossLitB3P3N29 +
          (gramNodeWeight 3 30 : ℤ) * pairsWide 930 oddCrossLitB3P3N30 +
          (gramNodeWeight 3 31 : ℤ) * pairsWide 930 oddCrossLitB3P3N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB3P3N0.1, oddCrossB3P3N1.1, oddCrossB3P3N2.1,
    oddCrossB3P3N3.1, oddCrossB3P3N4.1, oddCrossB3P3N5.1,
    oddCrossB3P3N6.1, oddCrossB3P3N7.1, oddCrossB3P3N8.1,
    oddCrossB3P3N9.1, oddCrossB3P3N10.1, oddCrossB3P3N11.1,
    oddCrossB3P3N12.1, oddCrossB3P3N13.1, oddCrossB3P3N14.1,
    oddCrossB3P3N15.1, oddCrossB3P3N16.1, oddCrossB3P3N17.1,
    oddCrossB3P3N18.1, oddCrossB3P3N19.1, oddCrossB3P3N20.1,
    oddCrossB3P3N21.1, oddCrossB3P3N22.1, oddCrossB3P3N23.1,
    oddCrossB3P3N24.1, oddCrossB3P3N25.1, oddCrossB3P3N26.1,
    oddCrossB3P3N27.1, oddCrossB3P3N28.1, oddCrossB3P3N29.1,
    oddCrossB3P3N30.1, oddCrossB3P3N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
