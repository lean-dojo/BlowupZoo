/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P17A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P17B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P17A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P17B

/-!
# The kernel of the cross pairs of the block `3` on panel `17`

## Motivation

What do the `32` nodes of panel `17` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `15` to `19`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB3P17`, `oddCrossAbsB3P17` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB3P17`, `oddCrossPanelB3P17` (one example): the literal is
  `oddCrossPanelSum 3 17` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B3P17A.lean` and `B3P17B.lean`. `B3Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `17` the output of `oddCrossOut 3` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB3P17 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 3 17 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB3P17N0, oddCrossFlagB3P17N1, oddCrossFlagB3P17N2,
    oddCrossFlagB3P17N3, oddCrossFlagB3P17N4, oddCrossFlagB3P17N5,
    oddCrossFlagB3P17N6, oddCrossFlagB3P17N7, oddCrossFlagB3P17N8,
    oddCrossFlagB3P17N9, oddCrossFlagB3P17N10, oddCrossFlagB3P17N11,
    oddCrossFlagB3P17N12, oddCrossFlagB3P17N13, oddCrossFlagB3P17N14,
    oddCrossFlagB3P17N15, oddCrossFlagB3P17N16, oddCrossFlagB3P17N17,
    oddCrossFlagB3P17N18, oddCrossFlagB3P17N19, oddCrossFlagB3P17N20,
    oddCrossFlagB3P17N21, oddCrossFlagB3P17N22, oddCrossFlagB3P17N23,
    oddCrossFlagB3P17N24, oddCrossFlagB3P17N25, oddCrossFlagB3P17N26,
    oddCrossFlagB3P17N27, oddCrossFlagB3P17N28, oddCrossFlagB3P17N29,
    oddCrossFlagB3P17N30, oddCrossFlagB3P17N31]

/-- At all `32` nodes of panel `17` the sums of the coefficients of the table rows of the five
stored fields of the block `3` pass their test. -/
theorem oddCrossAbsB3P17 : ∀ i < 32, oddCrossAbsOk 3 17 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB3P17N0.2, oddCrossB3P17N1.2, oddCrossB3P17N2.2,
    oddCrossB3P17N3.2, oddCrossB3P17N4.2, oddCrossB3P17N5.2,
    oddCrossB3P17N6.2, oddCrossB3P17N7.2, oddCrossB3P17N8.2,
    oddCrossB3P17N9.2, oddCrossB3P17N10.2, oddCrossB3P17N11.2,
    oddCrossB3P17N12.2, oddCrossB3P17N13.2, oddCrossB3P17N14.2,
    oddCrossB3P17N15.2, oddCrossB3P17N16.2, oddCrossB3P17N17.2,
    oddCrossB3P17N18.2, oddCrossB3P17N19.2, oddCrossB3P17N20.2,
    oddCrossB3P17N21.2, oddCrossB3P17N22.2, oddCrossB3P17N23.2,
    oddCrossB3P17N24.2, oddCrossB3P17N25.2, oddCrossB3P17N26.2,
    oddCrossB3P17N27.2, oddCrossB3P17N28.2, oddCrossB3P17N29.2,
    oddCrossB3P17N30.2, oddCrossB3P17N31.2]

/-- The pair rows of the `32` nodes of panel `17` of the block `3` with the node weights, plus
the bias. -/
def oddCrossPanelLitB3P17 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 17 0 : ℤ) * pairsWide 930 oddCrossLitB3P17N0 +
      (gramNodeWeight 17 1 : ℤ) * pairsWide 930 oddCrossLitB3P17N1 +
      (gramNodeWeight 17 2 : ℤ) * pairsWide 930 oddCrossLitB3P17N2 +
      (gramNodeWeight 17 3 : ℤ) * pairsWide 930 oddCrossLitB3P17N3 +
      (gramNodeWeight 17 4 : ℤ) * pairsWide 930 oddCrossLitB3P17N4 +
      (gramNodeWeight 17 5 : ℤ) * pairsWide 930 oddCrossLitB3P17N5 +
      (gramNodeWeight 17 6 : ℤ) * pairsWide 930 oddCrossLitB3P17N6 +
      (gramNodeWeight 17 7 : ℤ) * pairsWide 930 oddCrossLitB3P17N7 +
      (gramNodeWeight 17 8 : ℤ) * pairsWide 930 oddCrossLitB3P17N8 +
      (gramNodeWeight 17 9 : ℤ) * pairsWide 930 oddCrossLitB3P17N9 +
      (gramNodeWeight 17 10 : ℤ) * pairsWide 930 oddCrossLitB3P17N10 +
      (gramNodeWeight 17 11 : ℤ) * pairsWide 930 oddCrossLitB3P17N11 +
      (gramNodeWeight 17 12 : ℤ) * pairsWide 930 oddCrossLitB3P17N12 +
      (gramNodeWeight 17 13 : ℤ) * pairsWide 930 oddCrossLitB3P17N13 +
      (gramNodeWeight 17 14 : ℤ) * pairsWide 930 oddCrossLitB3P17N14 +
      (gramNodeWeight 17 15 : ℤ) * pairsWide 930 oddCrossLitB3P17N15 +
      (gramNodeWeight 17 16 : ℤ) * pairsWide 930 oddCrossLitB3P17N16 +
      (gramNodeWeight 17 17 : ℤ) * pairsWide 930 oddCrossLitB3P17N17 +
      (gramNodeWeight 17 18 : ℤ) * pairsWide 930 oddCrossLitB3P17N18 +
      (gramNodeWeight 17 19 : ℤ) * pairsWide 930 oddCrossLitB3P17N19 +
      (gramNodeWeight 17 20 : ℤ) * pairsWide 930 oddCrossLitB3P17N20 +
      (gramNodeWeight 17 21 : ℤ) * pairsWide 930 oddCrossLitB3P17N21 +
      (gramNodeWeight 17 22 : ℤ) * pairsWide 930 oddCrossLitB3P17N22 +
      (gramNodeWeight 17 23 : ℤ) * pairsWide 930 oddCrossLitB3P17N23 +
      (gramNodeWeight 17 24 : ℤ) * pairsWide 930 oddCrossLitB3P17N24 +
      (gramNodeWeight 17 25 : ℤ) * pairsWide 930 oddCrossLitB3P17N25 +
      (gramNodeWeight 17 26 : ℤ) * pairsWide 930 oddCrossLitB3P17N26 +
      (gramNodeWeight 17 27 : ℤ) * pairsWide 930 oddCrossLitB3P17N27 +
      (gramNodeWeight 17 28 : ℤ) * pairsWide 930 oddCrossLitB3P17N28 +
      (gramNodeWeight 17 29 : ℤ) * pairsWide 930 oddCrossLitB3P17N29 +
      (gramNodeWeight 17 30 : ℤ) * pairsWide 930 oddCrossLitB3P17N30 +
      (gramNodeWeight 17 31 : ℤ) * pairsWide 930 oddCrossLitB3P17N31 +
      zBias 256 930))

/-- The literal of panel `17` of the block `3` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB3P17 :
    (oddCrossPanelLitB3P17 : ℤ) = oddCrossPanelSum 3 17 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB3P17 : ℤ) =
      (gramNodeWeight 17 0 : ℤ) * pairsWide 930 oddCrossLitB3P17N0 +
      (gramNodeWeight 17 1 : ℤ) * pairsWide 930 oddCrossLitB3P17N1 +
      (gramNodeWeight 17 2 : ℤ) * pairsWide 930 oddCrossLitB3P17N2 +
      (gramNodeWeight 17 3 : ℤ) * pairsWide 930 oddCrossLitB3P17N3 +
      (gramNodeWeight 17 4 : ℤ) * pairsWide 930 oddCrossLitB3P17N4 +
      (gramNodeWeight 17 5 : ℤ) * pairsWide 930 oddCrossLitB3P17N5 +
      (gramNodeWeight 17 6 : ℤ) * pairsWide 930 oddCrossLitB3P17N6 +
      (gramNodeWeight 17 7 : ℤ) * pairsWide 930 oddCrossLitB3P17N7 +
      (gramNodeWeight 17 8 : ℤ) * pairsWide 930 oddCrossLitB3P17N8 +
      (gramNodeWeight 17 9 : ℤ) * pairsWide 930 oddCrossLitB3P17N9 +
      (gramNodeWeight 17 10 : ℤ) * pairsWide 930 oddCrossLitB3P17N10 +
      (gramNodeWeight 17 11 : ℤ) * pairsWide 930 oddCrossLitB3P17N11 +
      (gramNodeWeight 17 12 : ℤ) * pairsWide 930 oddCrossLitB3P17N12 +
      (gramNodeWeight 17 13 : ℤ) * pairsWide 930 oddCrossLitB3P17N13 +
      (gramNodeWeight 17 14 : ℤ) * pairsWide 930 oddCrossLitB3P17N14 +
      (gramNodeWeight 17 15 : ℤ) * pairsWide 930 oddCrossLitB3P17N15 +
      (gramNodeWeight 17 16 : ℤ) * pairsWide 930 oddCrossLitB3P17N16 +
      (gramNodeWeight 17 17 : ℤ) * pairsWide 930 oddCrossLitB3P17N17 +
      (gramNodeWeight 17 18 : ℤ) * pairsWide 930 oddCrossLitB3P17N18 +
      (gramNodeWeight 17 19 : ℤ) * pairsWide 930 oddCrossLitB3P17N19 +
      (gramNodeWeight 17 20 : ℤ) * pairsWide 930 oddCrossLitB3P17N20 +
      (gramNodeWeight 17 21 : ℤ) * pairsWide 930 oddCrossLitB3P17N21 +
      (gramNodeWeight 17 22 : ℤ) * pairsWide 930 oddCrossLitB3P17N22 +
      (gramNodeWeight 17 23 : ℤ) * pairsWide 930 oddCrossLitB3P17N23 +
      (gramNodeWeight 17 24 : ℤ) * pairsWide 930 oddCrossLitB3P17N24 +
      (gramNodeWeight 17 25 : ℤ) * pairsWide 930 oddCrossLitB3P17N25 +
      (gramNodeWeight 17 26 : ℤ) * pairsWide 930 oddCrossLitB3P17N26 +
      (gramNodeWeight 17 27 : ℤ) * pairsWide 930 oddCrossLitB3P17N27 +
      (gramNodeWeight 17 28 : ℤ) * pairsWide 930 oddCrossLitB3P17N28 +
      (gramNodeWeight 17 29 : ℤ) * pairsWide 930 oddCrossLitB3P17N29 +
      (gramNodeWeight 17 30 : ℤ) * pairsWide 930 oddCrossLitB3P17N30 +
      (gramNodeWeight 17 31 : ℤ) * pairsWide 930 oddCrossLitB3P17N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB3P17 : ℤ) =
          (gramNodeWeight 17 0 : ℤ) * pairsWide 930 oddCrossLitB3P17N0 +
          (gramNodeWeight 17 1 : ℤ) * pairsWide 930 oddCrossLitB3P17N1 +
          (gramNodeWeight 17 2 : ℤ) * pairsWide 930 oddCrossLitB3P17N2 +
          (gramNodeWeight 17 3 : ℤ) * pairsWide 930 oddCrossLitB3P17N3 +
          (gramNodeWeight 17 4 : ℤ) * pairsWide 930 oddCrossLitB3P17N4 +
          (gramNodeWeight 17 5 : ℤ) * pairsWide 930 oddCrossLitB3P17N5 +
          (gramNodeWeight 17 6 : ℤ) * pairsWide 930 oddCrossLitB3P17N6 +
          (gramNodeWeight 17 7 : ℤ) * pairsWide 930 oddCrossLitB3P17N7 +
          (gramNodeWeight 17 8 : ℤ) * pairsWide 930 oddCrossLitB3P17N8 +
          (gramNodeWeight 17 9 : ℤ) * pairsWide 930 oddCrossLitB3P17N9 +
          (gramNodeWeight 17 10 : ℤ) * pairsWide 930 oddCrossLitB3P17N10 +
          (gramNodeWeight 17 11 : ℤ) * pairsWide 930 oddCrossLitB3P17N11 +
          (gramNodeWeight 17 12 : ℤ) * pairsWide 930 oddCrossLitB3P17N12 +
          (gramNodeWeight 17 13 : ℤ) * pairsWide 930 oddCrossLitB3P17N13 +
          (gramNodeWeight 17 14 : ℤ) * pairsWide 930 oddCrossLitB3P17N14 +
          (gramNodeWeight 17 15 : ℤ) * pairsWide 930 oddCrossLitB3P17N15 +
          (gramNodeWeight 17 16 : ℤ) * pairsWide 930 oddCrossLitB3P17N16 +
          (gramNodeWeight 17 17 : ℤ) * pairsWide 930 oddCrossLitB3P17N17 +
          (gramNodeWeight 17 18 : ℤ) * pairsWide 930 oddCrossLitB3P17N18 +
          (gramNodeWeight 17 19 : ℤ) * pairsWide 930 oddCrossLitB3P17N19 +
          (gramNodeWeight 17 20 : ℤ) * pairsWide 930 oddCrossLitB3P17N20 +
          (gramNodeWeight 17 21 : ℤ) * pairsWide 930 oddCrossLitB3P17N21 +
          (gramNodeWeight 17 22 : ℤ) * pairsWide 930 oddCrossLitB3P17N22 +
          (gramNodeWeight 17 23 : ℤ) * pairsWide 930 oddCrossLitB3P17N23 +
          (gramNodeWeight 17 24 : ℤ) * pairsWide 930 oddCrossLitB3P17N24 +
          (gramNodeWeight 17 25 : ℤ) * pairsWide 930 oddCrossLitB3P17N25 +
          (gramNodeWeight 17 26 : ℤ) * pairsWide 930 oddCrossLitB3P17N26 +
          (gramNodeWeight 17 27 : ℤ) * pairsWide 930 oddCrossLitB3P17N27 +
          (gramNodeWeight 17 28 : ℤ) * pairsWide 930 oddCrossLitB3P17N28 +
          (gramNodeWeight 17 29 : ℤ) * pairsWide 930 oddCrossLitB3P17N29 +
          (gramNodeWeight 17 30 : ℤ) * pairsWide 930 oddCrossLitB3P17N30 +
          (gramNodeWeight 17 31 : ℤ) * pairsWide 930 oddCrossLitB3P17N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB3P17N0.1, oddCrossB3P17N1.1, oddCrossB3P17N2.1,
    oddCrossB3P17N3.1, oddCrossB3P17N4.1, oddCrossB3P17N5.1,
    oddCrossB3P17N6.1, oddCrossB3P17N7.1, oddCrossB3P17N8.1,
    oddCrossB3P17N9.1, oddCrossB3P17N10.1, oddCrossB3P17N11.1,
    oddCrossB3P17N12.1, oddCrossB3P17N13.1, oddCrossB3P17N14.1,
    oddCrossB3P17N15.1, oddCrossB3P17N16.1, oddCrossB3P17N17.1,
    oddCrossB3P17N18.1, oddCrossB3P17N19.1, oddCrossB3P17N20.1,
    oddCrossB3P17N21.1, oddCrossB3P17N22.1, oddCrossB3P17N23.1,
    oddCrossB3P17N24.1, oddCrossB3P17N25.1, oddCrossB3P17N26.1,
    oddCrossB3P17N27.1, oddCrossB3P17N28.1, oddCrossB3P17N29.1,
    oddCrossB3P17N30.1, oddCrossB3P17N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
