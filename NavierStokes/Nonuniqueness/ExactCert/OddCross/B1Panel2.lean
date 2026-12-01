/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1P2A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1P2B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1P2A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1P2B

/-!
# The kernel of the cross pairs of the block `1` on panel `2`

## Motivation

What do the `32` nodes of panel `2` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `5` to `9`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB1P2`, `oddCrossAbsB1P2` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB1P2`, `oddCrossPanelB1P2` (one example): the literal is `oddCrossPanelSum 1 2`
  plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B1P2A.lean` and `B1P2B.lean`. `B1Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `2` the output of `oddCrossOut 1` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB1P2 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 1 2 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB1P2N0, oddCrossFlagB1P2N1, oddCrossFlagB1P2N2,
    oddCrossFlagB1P2N3, oddCrossFlagB1P2N4, oddCrossFlagB1P2N5,
    oddCrossFlagB1P2N6, oddCrossFlagB1P2N7, oddCrossFlagB1P2N8,
    oddCrossFlagB1P2N9, oddCrossFlagB1P2N10, oddCrossFlagB1P2N11,
    oddCrossFlagB1P2N12, oddCrossFlagB1P2N13, oddCrossFlagB1P2N14,
    oddCrossFlagB1P2N15, oddCrossFlagB1P2N16, oddCrossFlagB1P2N17,
    oddCrossFlagB1P2N18, oddCrossFlagB1P2N19, oddCrossFlagB1P2N20,
    oddCrossFlagB1P2N21, oddCrossFlagB1P2N22, oddCrossFlagB1P2N23,
    oddCrossFlagB1P2N24, oddCrossFlagB1P2N25, oddCrossFlagB1P2N26,
    oddCrossFlagB1P2N27, oddCrossFlagB1P2N28, oddCrossFlagB1P2N29,
    oddCrossFlagB1P2N30, oddCrossFlagB1P2N31]

/-- At all `32` nodes of panel `2` the sums of the coefficients of the table rows of the five
stored fields of the block `1` pass their test. -/
theorem oddCrossAbsB1P2 : ∀ i < 32, oddCrossAbsOk 1 2 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB1P2N0.2, oddCrossB1P2N1.2, oddCrossB1P2N2.2,
    oddCrossB1P2N3.2, oddCrossB1P2N4.2, oddCrossB1P2N5.2,
    oddCrossB1P2N6.2, oddCrossB1P2N7.2, oddCrossB1P2N8.2,
    oddCrossB1P2N9.2, oddCrossB1P2N10.2, oddCrossB1P2N11.2,
    oddCrossB1P2N12.2, oddCrossB1P2N13.2, oddCrossB1P2N14.2,
    oddCrossB1P2N15.2, oddCrossB1P2N16.2, oddCrossB1P2N17.2,
    oddCrossB1P2N18.2, oddCrossB1P2N19.2, oddCrossB1P2N20.2,
    oddCrossB1P2N21.2, oddCrossB1P2N22.2, oddCrossB1P2N23.2,
    oddCrossB1P2N24.2, oddCrossB1P2N25.2, oddCrossB1P2N26.2,
    oddCrossB1P2N27.2, oddCrossB1P2N28.2, oddCrossB1P2N29.2,
    oddCrossB1P2N30.2, oddCrossB1P2N31.2]

/-- The pair rows of the `32` nodes of panel `2` of the block `1` with the node weights, plus the
bias. -/
def oddCrossPanelLitB1P2 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 2 0 : ℤ) * pairsWide 930 oddCrossLitB1P2N0 +
      (gramNodeWeight 2 1 : ℤ) * pairsWide 930 oddCrossLitB1P2N1 +
      (gramNodeWeight 2 2 : ℤ) * pairsWide 930 oddCrossLitB1P2N2 +
      (gramNodeWeight 2 3 : ℤ) * pairsWide 930 oddCrossLitB1P2N3 +
      (gramNodeWeight 2 4 : ℤ) * pairsWide 930 oddCrossLitB1P2N4 +
      (gramNodeWeight 2 5 : ℤ) * pairsWide 930 oddCrossLitB1P2N5 +
      (gramNodeWeight 2 6 : ℤ) * pairsWide 930 oddCrossLitB1P2N6 +
      (gramNodeWeight 2 7 : ℤ) * pairsWide 930 oddCrossLitB1P2N7 +
      (gramNodeWeight 2 8 : ℤ) * pairsWide 930 oddCrossLitB1P2N8 +
      (gramNodeWeight 2 9 : ℤ) * pairsWide 930 oddCrossLitB1P2N9 +
      (gramNodeWeight 2 10 : ℤ) * pairsWide 930 oddCrossLitB1P2N10 +
      (gramNodeWeight 2 11 : ℤ) * pairsWide 930 oddCrossLitB1P2N11 +
      (gramNodeWeight 2 12 : ℤ) * pairsWide 930 oddCrossLitB1P2N12 +
      (gramNodeWeight 2 13 : ℤ) * pairsWide 930 oddCrossLitB1P2N13 +
      (gramNodeWeight 2 14 : ℤ) * pairsWide 930 oddCrossLitB1P2N14 +
      (gramNodeWeight 2 15 : ℤ) * pairsWide 930 oddCrossLitB1P2N15 +
      (gramNodeWeight 2 16 : ℤ) * pairsWide 930 oddCrossLitB1P2N16 +
      (gramNodeWeight 2 17 : ℤ) * pairsWide 930 oddCrossLitB1P2N17 +
      (gramNodeWeight 2 18 : ℤ) * pairsWide 930 oddCrossLitB1P2N18 +
      (gramNodeWeight 2 19 : ℤ) * pairsWide 930 oddCrossLitB1P2N19 +
      (gramNodeWeight 2 20 : ℤ) * pairsWide 930 oddCrossLitB1P2N20 +
      (gramNodeWeight 2 21 : ℤ) * pairsWide 930 oddCrossLitB1P2N21 +
      (gramNodeWeight 2 22 : ℤ) * pairsWide 930 oddCrossLitB1P2N22 +
      (gramNodeWeight 2 23 : ℤ) * pairsWide 930 oddCrossLitB1P2N23 +
      (gramNodeWeight 2 24 : ℤ) * pairsWide 930 oddCrossLitB1P2N24 +
      (gramNodeWeight 2 25 : ℤ) * pairsWide 930 oddCrossLitB1P2N25 +
      (gramNodeWeight 2 26 : ℤ) * pairsWide 930 oddCrossLitB1P2N26 +
      (gramNodeWeight 2 27 : ℤ) * pairsWide 930 oddCrossLitB1P2N27 +
      (gramNodeWeight 2 28 : ℤ) * pairsWide 930 oddCrossLitB1P2N28 +
      (gramNodeWeight 2 29 : ℤ) * pairsWide 930 oddCrossLitB1P2N29 +
      (gramNodeWeight 2 30 : ℤ) * pairsWide 930 oddCrossLitB1P2N30 +
      (gramNodeWeight 2 31 : ℤ) * pairsWide 930 oddCrossLitB1P2N31 +
      zBias 256 930))

/-- The literal of panel `2` of the block `1` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB1P2 :
    (oddCrossPanelLitB1P2 : ℤ) = oddCrossPanelSum 1 2 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB1P2 : ℤ) =
      (gramNodeWeight 2 0 : ℤ) * pairsWide 930 oddCrossLitB1P2N0 +
      (gramNodeWeight 2 1 : ℤ) * pairsWide 930 oddCrossLitB1P2N1 +
      (gramNodeWeight 2 2 : ℤ) * pairsWide 930 oddCrossLitB1P2N2 +
      (gramNodeWeight 2 3 : ℤ) * pairsWide 930 oddCrossLitB1P2N3 +
      (gramNodeWeight 2 4 : ℤ) * pairsWide 930 oddCrossLitB1P2N4 +
      (gramNodeWeight 2 5 : ℤ) * pairsWide 930 oddCrossLitB1P2N5 +
      (gramNodeWeight 2 6 : ℤ) * pairsWide 930 oddCrossLitB1P2N6 +
      (gramNodeWeight 2 7 : ℤ) * pairsWide 930 oddCrossLitB1P2N7 +
      (gramNodeWeight 2 8 : ℤ) * pairsWide 930 oddCrossLitB1P2N8 +
      (gramNodeWeight 2 9 : ℤ) * pairsWide 930 oddCrossLitB1P2N9 +
      (gramNodeWeight 2 10 : ℤ) * pairsWide 930 oddCrossLitB1P2N10 +
      (gramNodeWeight 2 11 : ℤ) * pairsWide 930 oddCrossLitB1P2N11 +
      (gramNodeWeight 2 12 : ℤ) * pairsWide 930 oddCrossLitB1P2N12 +
      (gramNodeWeight 2 13 : ℤ) * pairsWide 930 oddCrossLitB1P2N13 +
      (gramNodeWeight 2 14 : ℤ) * pairsWide 930 oddCrossLitB1P2N14 +
      (gramNodeWeight 2 15 : ℤ) * pairsWide 930 oddCrossLitB1P2N15 +
      (gramNodeWeight 2 16 : ℤ) * pairsWide 930 oddCrossLitB1P2N16 +
      (gramNodeWeight 2 17 : ℤ) * pairsWide 930 oddCrossLitB1P2N17 +
      (gramNodeWeight 2 18 : ℤ) * pairsWide 930 oddCrossLitB1P2N18 +
      (gramNodeWeight 2 19 : ℤ) * pairsWide 930 oddCrossLitB1P2N19 +
      (gramNodeWeight 2 20 : ℤ) * pairsWide 930 oddCrossLitB1P2N20 +
      (gramNodeWeight 2 21 : ℤ) * pairsWide 930 oddCrossLitB1P2N21 +
      (gramNodeWeight 2 22 : ℤ) * pairsWide 930 oddCrossLitB1P2N22 +
      (gramNodeWeight 2 23 : ℤ) * pairsWide 930 oddCrossLitB1P2N23 +
      (gramNodeWeight 2 24 : ℤ) * pairsWide 930 oddCrossLitB1P2N24 +
      (gramNodeWeight 2 25 : ℤ) * pairsWide 930 oddCrossLitB1P2N25 +
      (gramNodeWeight 2 26 : ℤ) * pairsWide 930 oddCrossLitB1P2N26 +
      (gramNodeWeight 2 27 : ℤ) * pairsWide 930 oddCrossLitB1P2N27 +
      (gramNodeWeight 2 28 : ℤ) * pairsWide 930 oddCrossLitB1P2N28 +
      (gramNodeWeight 2 29 : ℤ) * pairsWide 930 oddCrossLitB1P2N29 +
      (gramNodeWeight 2 30 : ℤ) * pairsWide 930 oddCrossLitB1P2N30 +
      (gramNodeWeight 2 31 : ℤ) * pairsWide 930 oddCrossLitB1P2N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB1P2 : ℤ) =
          (gramNodeWeight 2 0 : ℤ) * pairsWide 930 oddCrossLitB1P2N0 +
          (gramNodeWeight 2 1 : ℤ) * pairsWide 930 oddCrossLitB1P2N1 +
          (gramNodeWeight 2 2 : ℤ) * pairsWide 930 oddCrossLitB1P2N2 +
          (gramNodeWeight 2 3 : ℤ) * pairsWide 930 oddCrossLitB1P2N3 +
          (gramNodeWeight 2 4 : ℤ) * pairsWide 930 oddCrossLitB1P2N4 +
          (gramNodeWeight 2 5 : ℤ) * pairsWide 930 oddCrossLitB1P2N5 +
          (gramNodeWeight 2 6 : ℤ) * pairsWide 930 oddCrossLitB1P2N6 +
          (gramNodeWeight 2 7 : ℤ) * pairsWide 930 oddCrossLitB1P2N7 +
          (gramNodeWeight 2 8 : ℤ) * pairsWide 930 oddCrossLitB1P2N8 +
          (gramNodeWeight 2 9 : ℤ) * pairsWide 930 oddCrossLitB1P2N9 +
          (gramNodeWeight 2 10 : ℤ) * pairsWide 930 oddCrossLitB1P2N10 +
          (gramNodeWeight 2 11 : ℤ) * pairsWide 930 oddCrossLitB1P2N11 +
          (gramNodeWeight 2 12 : ℤ) * pairsWide 930 oddCrossLitB1P2N12 +
          (gramNodeWeight 2 13 : ℤ) * pairsWide 930 oddCrossLitB1P2N13 +
          (gramNodeWeight 2 14 : ℤ) * pairsWide 930 oddCrossLitB1P2N14 +
          (gramNodeWeight 2 15 : ℤ) * pairsWide 930 oddCrossLitB1P2N15 +
          (gramNodeWeight 2 16 : ℤ) * pairsWide 930 oddCrossLitB1P2N16 +
          (gramNodeWeight 2 17 : ℤ) * pairsWide 930 oddCrossLitB1P2N17 +
          (gramNodeWeight 2 18 : ℤ) * pairsWide 930 oddCrossLitB1P2N18 +
          (gramNodeWeight 2 19 : ℤ) * pairsWide 930 oddCrossLitB1P2N19 +
          (gramNodeWeight 2 20 : ℤ) * pairsWide 930 oddCrossLitB1P2N20 +
          (gramNodeWeight 2 21 : ℤ) * pairsWide 930 oddCrossLitB1P2N21 +
          (gramNodeWeight 2 22 : ℤ) * pairsWide 930 oddCrossLitB1P2N22 +
          (gramNodeWeight 2 23 : ℤ) * pairsWide 930 oddCrossLitB1P2N23 +
          (gramNodeWeight 2 24 : ℤ) * pairsWide 930 oddCrossLitB1P2N24 +
          (gramNodeWeight 2 25 : ℤ) * pairsWide 930 oddCrossLitB1P2N25 +
          (gramNodeWeight 2 26 : ℤ) * pairsWide 930 oddCrossLitB1P2N26 +
          (gramNodeWeight 2 27 : ℤ) * pairsWide 930 oddCrossLitB1P2N27 +
          (gramNodeWeight 2 28 : ℤ) * pairsWide 930 oddCrossLitB1P2N28 +
          (gramNodeWeight 2 29 : ℤ) * pairsWide 930 oddCrossLitB1P2N29 +
          (gramNodeWeight 2 30 : ℤ) * pairsWide 930 oddCrossLitB1P2N30 +
          (gramNodeWeight 2 31 : ℤ) * pairsWide 930 oddCrossLitB1P2N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB1P2N0.1, oddCrossB1P2N1.1, oddCrossB1P2N2.1,
    oddCrossB1P2N3.1, oddCrossB1P2N4.1, oddCrossB1P2N5.1,
    oddCrossB1P2N6.1, oddCrossB1P2N7.1, oddCrossB1P2N8.1,
    oddCrossB1P2N9.1, oddCrossB1P2N10.1, oddCrossB1P2N11.1,
    oddCrossB1P2N12.1, oddCrossB1P2N13.1, oddCrossB1P2N14.1,
    oddCrossB1P2N15.1, oddCrossB1P2N16.1, oddCrossB1P2N17.1,
    oddCrossB1P2N18.1, oddCrossB1P2N19.1, oddCrossB1P2N20.1,
    oddCrossB1P2N21.1, oddCrossB1P2N22.1, oddCrossB1P2N23.1,
    oddCrossB1P2N24.1, oddCrossB1P2N25.1, oddCrossB1P2N26.1,
    oddCrossB1P2N27.1, oddCrossB1P2N28.1, oddCrossB1P2N29.1,
    oddCrossB1P2N30.1, oddCrossB1P2N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
