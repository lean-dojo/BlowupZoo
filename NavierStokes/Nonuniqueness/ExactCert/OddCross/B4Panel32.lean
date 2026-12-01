/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P32A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P32B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P32A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P32B

/-!
# The kernel of the cross pairs of the block `4` on panel `32`

## Motivation

What do the `32` nodes of panel `32` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `20` to `24`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB4P32`, `oddCrossAbsB4P32` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB4P32`, `oddCrossPanelB4P32` (one example): the literal is
  `oddCrossPanelSum 4 32` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B4P32A.lean` and `B4P32B.lean`. `B4Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `32` the output of `oddCrossOut 4` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB4P32 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 4 32 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB4P32N0, oddCrossFlagB4P32N1, oddCrossFlagB4P32N2,
    oddCrossFlagB4P32N3, oddCrossFlagB4P32N4, oddCrossFlagB4P32N5,
    oddCrossFlagB4P32N6, oddCrossFlagB4P32N7, oddCrossFlagB4P32N8,
    oddCrossFlagB4P32N9, oddCrossFlagB4P32N10, oddCrossFlagB4P32N11,
    oddCrossFlagB4P32N12, oddCrossFlagB4P32N13, oddCrossFlagB4P32N14,
    oddCrossFlagB4P32N15, oddCrossFlagB4P32N16, oddCrossFlagB4P32N17,
    oddCrossFlagB4P32N18, oddCrossFlagB4P32N19, oddCrossFlagB4P32N20,
    oddCrossFlagB4P32N21, oddCrossFlagB4P32N22, oddCrossFlagB4P32N23,
    oddCrossFlagB4P32N24, oddCrossFlagB4P32N25, oddCrossFlagB4P32N26,
    oddCrossFlagB4P32N27, oddCrossFlagB4P32N28, oddCrossFlagB4P32N29,
    oddCrossFlagB4P32N30, oddCrossFlagB4P32N31]

/-- At all `32` nodes of panel `32` the sums of the coefficients of the table rows of the five
stored fields of the block `4` pass their test. -/
theorem oddCrossAbsB4P32 : ∀ i < 32, oddCrossAbsOk 4 32 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB4P32N0.2, oddCrossB4P32N1.2, oddCrossB4P32N2.2,
    oddCrossB4P32N3.2, oddCrossB4P32N4.2, oddCrossB4P32N5.2,
    oddCrossB4P32N6.2, oddCrossB4P32N7.2, oddCrossB4P32N8.2,
    oddCrossB4P32N9.2, oddCrossB4P32N10.2, oddCrossB4P32N11.2,
    oddCrossB4P32N12.2, oddCrossB4P32N13.2, oddCrossB4P32N14.2,
    oddCrossB4P32N15.2, oddCrossB4P32N16.2, oddCrossB4P32N17.2,
    oddCrossB4P32N18.2, oddCrossB4P32N19.2, oddCrossB4P32N20.2,
    oddCrossB4P32N21.2, oddCrossB4P32N22.2, oddCrossB4P32N23.2,
    oddCrossB4P32N24.2, oddCrossB4P32N25.2, oddCrossB4P32N26.2,
    oddCrossB4P32N27.2, oddCrossB4P32N28.2, oddCrossB4P32N29.2,
    oddCrossB4P32N30.2, oddCrossB4P32N31.2]

/-- The pair rows of the `32` nodes of panel `32` of the block `4` with the node weights, plus
the bias. -/
def oddCrossPanelLitB4P32 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 32 0 : ℤ) * pairsWide 930 oddCrossLitB4P32N0 +
      (gramNodeWeight 32 1 : ℤ) * pairsWide 930 oddCrossLitB4P32N1 +
      (gramNodeWeight 32 2 : ℤ) * pairsWide 930 oddCrossLitB4P32N2 +
      (gramNodeWeight 32 3 : ℤ) * pairsWide 930 oddCrossLitB4P32N3 +
      (gramNodeWeight 32 4 : ℤ) * pairsWide 930 oddCrossLitB4P32N4 +
      (gramNodeWeight 32 5 : ℤ) * pairsWide 930 oddCrossLitB4P32N5 +
      (gramNodeWeight 32 6 : ℤ) * pairsWide 930 oddCrossLitB4P32N6 +
      (gramNodeWeight 32 7 : ℤ) * pairsWide 930 oddCrossLitB4P32N7 +
      (gramNodeWeight 32 8 : ℤ) * pairsWide 930 oddCrossLitB4P32N8 +
      (gramNodeWeight 32 9 : ℤ) * pairsWide 930 oddCrossLitB4P32N9 +
      (gramNodeWeight 32 10 : ℤ) * pairsWide 930 oddCrossLitB4P32N10 +
      (gramNodeWeight 32 11 : ℤ) * pairsWide 930 oddCrossLitB4P32N11 +
      (gramNodeWeight 32 12 : ℤ) * pairsWide 930 oddCrossLitB4P32N12 +
      (gramNodeWeight 32 13 : ℤ) * pairsWide 930 oddCrossLitB4P32N13 +
      (gramNodeWeight 32 14 : ℤ) * pairsWide 930 oddCrossLitB4P32N14 +
      (gramNodeWeight 32 15 : ℤ) * pairsWide 930 oddCrossLitB4P32N15 +
      (gramNodeWeight 32 16 : ℤ) * pairsWide 930 oddCrossLitB4P32N16 +
      (gramNodeWeight 32 17 : ℤ) * pairsWide 930 oddCrossLitB4P32N17 +
      (gramNodeWeight 32 18 : ℤ) * pairsWide 930 oddCrossLitB4P32N18 +
      (gramNodeWeight 32 19 : ℤ) * pairsWide 930 oddCrossLitB4P32N19 +
      (gramNodeWeight 32 20 : ℤ) * pairsWide 930 oddCrossLitB4P32N20 +
      (gramNodeWeight 32 21 : ℤ) * pairsWide 930 oddCrossLitB4P32N21 +
      (gramNodeWeight 32 22 : ℤ) * pairsWide 930 oddCrossLitB4P32N22 +
      (gramNodeWeight 32 23 : ℤ) * pairsWide 930 oddCrossLitB4P32N23 +
      (gramNodeWeight 32 24 : ℤ) * pairsWide 930 oddCrossLitB4P32N24 +
      (gramNodeWeight 32 25 : ℤ) * pairsWide 930 oddCrossLitB4P32N25 +
      (gramNodeWeight 32 26 : ℤ) * pairsWide 930 oddCrossLitB4P32N26 +
      (gramNodeWeight 32 27 : ℤ) * pairsWide 930 oddCrossLitB4P32N27 +
      (gramNodeWeight 32 28 : ℤ) * pairsWide 930 oddCrossLitB4P32N28 +
      (gramNodeWeight 32 29 : ℤ) * pairsWide 930 oddCrossLitB4P32N29 +
      (gramNodeWeight 32 30 : ℤ) * pairsWide 930 oddCrossLitB4P32N30 +
      (gramNodeWeight 32 31 : ℤ) * pairsWide 930 oddCrossLitB4P32N31 +
      zBias 256 930))

/-- The literal of panel `32` of the block `4` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB4P32 :
    (oddCrossPanelLitB4P32 : ℤ) = oddCrossPanelSum 4 32 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB4P32 : ℤ) =
      (gramNodeWeight 32 0 : ℤ) * pairsWide 930 oddCrossLitB4P32N0 +
      (gramNodeWeight 32 1 : ℤ) * pairsWide 930 oddCrossLitB4P32N1 +
      (gramNodeWeight 32 2 : ℤ) * pairsWide 930 oddCrossLitB4P32N2 +
      (gramNodeWeight 32 3 : ℤ) * pairsWide 930 oddCrossLitB4P32N3 +
      (gramNodeWeight 32 4 : ℤ) * pairsWide 930 oddCrossLitB4P32N4 +
      (gramNodeWeight 32 5 : ℤ) * pairsWide 930 oddCrossLitB4P32N5 +
      (gramNodeWeight 32 6 : ℤ) * pairsWide 930 oddCrossLitB4P32N6 +
      (gramNodeWeight 32 7 : ℤ) * pairsWide 930 oddCrossLitB4P32N7 +
      (gramNodeWeight 32 8 : ℤ) * pairsWide 930 oddCrossLitB4P32N8 +
      (gramNodeWeight 32 9 : ℤ) * pairsWide 930 oddCrossLitB4P32N9 +
      (gramNodeWeight 32 10 : ℤ) * pairsWide 930 oddCrossLitB4P32N10 +
      (gramNodeWeight 32 11 : ℤ) * pairsWide 930 oddCrossLitB4P32N11 +
      (gramNodeWeight 32 12 : ℤ) * pairsWide 930 oddCrossLitB4P32N12 +
      (gramNodeWeight 32 13 : ℤ) * pairsWide 930 oddCrossLitB4P32N13 +
      (gramNodeWeight 32 14 : ℤ) * pairsWide 930 oddCrossLitB4P32N14 +
      (gramNodeWeight 32 15 : ℤ) * pairsWide 930 oddCrossLitB4P32N15 +
      (gramNodeWeight 32 16 : ℤ) * pairsWide 930 oddCrossLitB4P32N16 +
      (gramNodeWeight 32 17 : ℤ) * pairsWide 930 oddCrossLitB4P32N17 +
      (gramNodeWeight 32 18 : ℤ) * pairsWide 930 oddCrossLitB4P32N18 +
      (gramNodeWeight 32 19 : ℤ) * pairsWide 930 oddCrossLitB4P32N19 +
      (gramNodeWeight 32 20 : ℤ) * pairsWide 930 oddCrossLitB4P32N20 +
      (gramNodeWeight 32 21 : ℤ) * pairsWide 930 oddCrossLitB4P32N21 +
      (gramNodeWeight 32 22 : ℤ) * pairsWide 930 oddCrossLitB4P32N22 +
      (gramNodeWeight 32 23 : ℤ) * pairsWide 930 oddCrossLitB4P32N23 +
      (gramNodeWeight 32 24 : ℤ) * pairsWide 930 oddCrossLitB4P32N24 +
      (gramNodeWeight 32 25 : ℤ) * pairsWide 930 oddCrossLitB4P32N25 +
      (gramNodeWeight 32 26 : ℤ) * pairsWide 930 oddCrossLitB4P32N26 +
      (gramNodeWeight 32 27 : ℤ) * pairsWide 930 oddCrossLitB4P32N27 +
      (gramNodeWeight 32 28 : ℤ) * pairsWide 930 oddCrossLitB4P32N28 +
      (gramNodeWeight 32 29 : ℤ) * pairsWide 930 oddCrossLitB4P32N29 +
      (gramNodeWeight 32 30 : ℤ) * pairsWide 930 oddCrossLitB4P32N30 +
      (gramNodeWeight 32 31 : ℤ) * pairsWide 930 oddCrossLitB4P32N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB4P32 : ℤ) =
          (gramNodeWeight 32 0 : ℤ) * pairsWide 930 oddCrossLitB4P32N0 +
          (gramNodeWeight 32 1 : ℤ) * pairsWide 930 oddCrossLitB4P32N1 +
          (gramNodeWeight 32 2 : ℤ) * pairsWide 930 oddCrossLitB4P32N2 +
          (gramNodeWeight 32 3 : ℤ) * pairsWide 930 oddCrossLitB4P32N3 +
          (gramNodeWeight 32 4 : ℤ) * pairsWide 930 oddCrossLitB4P32N4 +
          (gramNodeWeight 32 5 : ℤ) * pairsWide 930 oddCrossLitB4P32N5 +
          (gramNodeWeight 32 6 : ℤ) * pairsWide 930 oddCrossLitB4P32N6 +
          (gramNodeWeight 32 7 : ℤ) * pairsWide 930 oddCrossLitB4P32N7 +
          (gramNodeWeight 32 8 : ℤ) * pairsWide 930 oddCrossLitB4P32N8 +
          (gramNodeWeight 32 9 : ℤ) * pairsWide 930 oddCrossLitB4P32N9 +
          (gramNodeWeight 32 10 : ℤ) * pairsWide 930 oddCrossLitB4P32N10 +
          (gramNodeWeight 32 11 : ℤ) * pairsWide 930 oddCrossLitB4P32N11 +
          (gramNodeWeight 32 12 : ℤ) * pairsWide 930 oddCrossLitB4P32N12 +
          (gramNodeWeight 32 13 : ℤ) * pairsWide 930 oddCrossLitB4P32N13 +
          (gramNodeWeight 32 14 : ℤ) * pairsWide 930 oddCrossLitB4P32N14 +
          (gramNodeWeight 32 15 : ℤ) * pairsWide 930 oddCrossLitB4P32N15 +
          (gramNodeWeight 32 16 : ℤ) * pairsWide 930 oddCrossLitB4P32N16 +
          (gramNodeWeight 32 17 : ℤ) * pairsWide 930 oddCrossLitB4P32N17 +
          (gramNodeWeight 32 18 : ℤ) * pairsWide 930 oddCrossLitB4P32N18 +
          (gramNodeWeight 32 19 : ℤ) * pairsWide 930 oddCrossLitB4P32N19 +
          (gramNodeWeight 32 20 : ℤ) * pairsWide 930 oddCrossLitB4P32N20 +
          (gramNodeWeight 32 21 : ℤ) * pairsWide 930 oddCrossLitB4P32N21 +
          (gramNodeWeight 32 22 : ℤ) * pairsWide 930 oddCrossLitB4P32N22 +
          (gramNodeWeight 32 23 : ℤ) * pairsWide 930 oddCrossLitB4P32N23 +
          (gramNodeWeight 32 24 : ℤ) * pairsWide 930 oddCrossLitB4P32N24 +
          (gramNodeWeight 32 25 : ℤ) * pairsWide 930 oddCrossLitB4P32N25 +
          (gramNodeWeight 32 26 : ℤ) * pairsWide 930 oddCrossLitB4P32N26 +
          (gramNodeWeight 32 27 : ℤ) * pairsWide 930 oddCrossLitB4P32N27 +
          (gramNodeWeight 32 28 : ℤ) * pairsWide 930 oddCrossLitB4P32N28 +
          (gramNodeWeight 32 29 : ℤ) * pairsWide 930 oddCrossLitB4P32N29 +
          (gramNodeWeight 32 30 : ℤ) * pairsWide 930 oddCrossLitB4P32N30 +
          (gramNodeWeight 32 31 : ℤ) * pairsWide 930 oddCrossLitB4P32N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB4P32N0.1, oddCrossB4P32N1.1, oddCrossB4P32N2.1,
    oddCrossB4P32N3.1, oddCrossB4P32N4.1, oddCrossB4P32N5.1,
    oddCrossB4P32N6.1, oddCrossB4P32N7.1, oddCrossB4P32N8.1,
    oddCrossB4P32N9.1, oddCrossB4P32N10.1, oddCrossB4P32N11.1,
    oddCrossB4P32N12.1, oddCrossB4P32N13.1, oddCrossB4P32N14.1,
    oddCrossB4P32N15.1, oddCrossB4P32N16.1, oddCrossB4P32N17.1,
    oddCrossB4P32N18.1, oddCrossB4P32N19.1, oddCrossB4P32N20.1,
    oddCrossB4P32N21.1, oddCrossB4P32N22.1, oddCrossB4P32N23.1,
    oddCrossB4P32N24.1, oddCrossB4P32N25.1, oddCrossB4P32N26.1,
    oddCrossB4P32N27.1, oddCrossB4P32N28.1, oddCrossB4P32N29.1,
    oddCrossB4P32N30.1, oddCrossB4P32N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
