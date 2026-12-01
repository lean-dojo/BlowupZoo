/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1P17A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1P17B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1P17A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1P17B

/-!
# The kernel of the cross pairs of the block `1` on panel `17`

## Motivation

What do the `32` nodes of panel `17` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `5` to `9`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB1P17`, `oddCrossAbsB1P17` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB1P17`, `oddCrossPanelB1P17` (one example): the literal is
  `oddCrossPanelSum 1 17` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B1P17A.lean` and `B1P17B.lean`. `B1Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `17` the output of `oddCrossOut 1` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB1P17 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 1 17 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB1P17N0, oddCrossFlagB1P17N1, oddCrossFlagB1P17N2,
    oddCrossFlagB1P17N3, oddCrossFlagB1P17N4, oddCrossFlagB1P17N5,
    oddCrossFlagB1P17N6, oddCrossFlagB1P17N7, oddCrossFlagB1P17N8,
    oddCrossFlagB1P17N9, oddCrossFlagB1P17N10, oddCrossFlagB1P17N11,
    oddCrossFlagB1P17N12, oddCrossFlagB1P17N13, oddCrossFlagB1P17N14,
    oddCrossFlagB1P17N15, oddCrossFlagB1P17N16, oddCrossFlagB1P17N17,
    oddCrossFlagB1P17N18, oddCrossFlagB1P17N19, oddCrossFlagB1P17N20,
    oddCrossFlagB1P17N21, oddCrossFlagB1P17N22, oddCrossFlagB1P17N23,
    oddCrossFlagB1P17N24, oddCrossFlagB1P17N25, oddCrossFlagB1P17N26,
    oddCrossFlagB1P17N27, oddCrossFlagB1P17N28, oddCrossFlagB1P17N29,
    oddCrossFlagB1P17N30, oddCrossFlagB1P17N31]

/-- At all `32` nodes of panel `17` the sums of the coefficients of the table rows of the five
stored fields of the block `1` pass their test. -/
theorem oddCrossAbsB1P17 : ∀ i < 32, oddCrossAbsOk 1 17 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB1P17N0.2, oddCrossB1P17N1.2, oddCrossB1P17N2.2,
    oddCrossB1P17N3.2, oddCrossB1P17N4.2, oddCrossB1P17N5.2,
    oddCrossB1P17N6.2, oddCrossB1P17N7.2, oddCrossB1P17N8.2,
    oddCrossB1P17N9.2, oddCrossB1P17N10.2, oddCrossB1P17N11.2,
    oddCrossB1P17N12.2, oddCrossB1P17N13.2, oddCrossB1P17N14.2,
    oddCrossB1P17N15.2, oddCrossB1P17N16.2, oddCrossB1P17N17.2,
    oddCrossB1P17N18.2, oddCrossB1P17N19.2, oddCrossB1P17N20.2,
    oddCrossB1P17N21.2, oddCrossB1P17N22.2, oddCrossB1P17N23.2,
    oddCrossB1P17N24.2, oddCrossB1P17N25.2, oddCrossB1P17N26.2,
    oddCrossB1P17N27.2, oddCrossB1P17N28.2, oddCrossB1P17N29.2,
    oddCrossB1P17N30.2, oddCrossB1P17N31.2]

/-- The pair rows of the `32` nodes of panel `17` of the block `1` with the node weights, plus
the bias. -/
def oddCrossPanelLitB1P17 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 17 0 : ℤ) * pairsWide 930 oddCrossLitB1P17N0 +
      (gramNodeWeight 17 1 : ℤ) * pairsWide 930 oddCrossLitB1P17N1 +
      (gramNodeWeight 17 2 : ℤ) * pairsWide 930 oddCrossLitB1P17N2 +
      (gramNodeWeight 17 3 : ℤ) * pairsWide 930 oddCrossLitB1P17N3 +
      (gramNodeWeight 17 4 : ℤ) * pairsWide 930 oddCrossLitB1P17N4 +
      (gramNodeWeight 17 5 : ℤ) * pairsWide 930 oddCrossLitB1P17N5 +
      (gramNodeWeight 17 6 : ℤ) * pairsWide 930 oddCrossLitB1P17N6 +
      (gramNodeWeight 17 7 : ℤ) * pairsWide 930 oddCrossLitB1P17N7 +
      (gramNodeWeight 17 8 : ℤ) * pairsWide 930 oddCrossLitB1P17N8 +
      (gramNodeWeight 17 9 : ℤ) * pairsWide 930 oddCrossLitB1P17N9 +
      (gramNodeWeight 17 10 : ℤ) * pairsWide 930 oddCrossLitB1P17N10 +
      (gramNodeWeight 17 11 : ℤ) * pairsWide 930 oddCrossLitB1P17N11 +
      (gramNodeWeight 17 12 : ℤ) * pairsWide 930 oddCrossLitB1P17N12 +
      (gramNodeWeight 17 13 : ℤ) * pairsWide 930 oddCrossLitB1P17N13 +
      (gramNodeWeight 17 14 : ℤ) * pairsWide 930 oddCrossLitB1P17N14 +
      (gramNodeWeight 17 15 : ℤ) * pairsWide 930 oddCrossLitB1P17N15 +
      (gramNodeWeight 17 16 : ℤ) * pairsWide 930 oddCrossLitB1P17N16 +
      (gramNodeWeight 17 17 : ℤ) * pairsWide 930 oddCrossLitB1P17N17 +
      (gramNodeWeight 17 18 : ℤ) * pairsWide 930 oddCrossLitB1P17N18 +
      (gramNodeWeight 17 19 : ℤ) * pairsWide 930 oddCrossLitB1P17N19 +
      (gramNodeWeight 17 20 : ℤ) * pairsWide 930 oddCrossLitB1P17N20 +
      (gramNodeWeight 17 21 : ℤ) * pairsWide 930 oddCrossLitB1P17N21 +
      (gramNodeWeight 17 22 : ℤ) * pairsWide 930 oddCrossLitB1P17N22 +
      (gramNodeWeight 17 23 : ℤ) * pairsWide 930 oddCrossLitB1P17N23 +
      (gramNodeWeight 17 24 : ℤ) * pairsWide 930 oddCrossLitB1P17N24 +
      (gramNodeWeight 17 25 : ℤ) * pairsWide 930 oddCrossLitB1P17N25 +
      (gramNodeWeight 17 26 : ℤ) * pairsWide 930 oddCrossLitB1P17N26 +
      (gramNodeWeight 17 27 : ℤ) * pairsWide 930 oddCrossLitB1P17N27 +
      (gramNodeWeight 17 28 : ℤ) * pairsWide 930 oddCrossLitB1P17N28 +
      (gramNodeWeight 17 29 : ℤ) * pairsWide 930 oddCrossLitB1P17N29 +
      (gramNodeWeight 17 30 : ℤ) * pairsWide 930 oddCrossLitB1P17N30 +
      (gramNodeWeight 17 31 : ℤ) * pairsWide 930 oddCrossLitB1P17N31 +
      zBias 256 930))

/-- The literal of panel `17` of the block `1` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB1P17 :
    (oddCrossPanelLitB1P17 : ℤ) = oddCrossPanelSum 1 17 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB1P17 : ℤ) =
      (gramNodeWeight 17 0 : ℤ) * pairsWide 930 oddCrossLitB1P17N0 +
      (gramNodeWeight 17 1 : ℤ) * pairsWide 930 oddCrossLitB1P17N1 +
      (gramNodeWeight 17 2 : ℤ) * pairsWide 930 oddCrossLitB1P17N2 +
      (gramNodeWeight 17 3 : ℤ) * pairsWide 930 oddCrossLitB1P17N3 +
      (gramNodeWeight 17 4 : ℤ) * pairsWide 930 oddCrossLitB1P17N4 +
      (gramNodeWeight 17 5 : ℤ) * pairsWide 930 oddCrossLitB1P17N5 +
      (gramNodeWeight 17 6 : ℤ) * pairsWide 930 oddCrossLitB1P17N6 +
      (gramNodeWeight 17 7 : ℤ) * pairsWide 930 oddCrossLitB1P17N7 +
      (gramNodeWeight 17 8 : ℤ) * pairsWide 930 oddCrossLitB1P17N8 +
      (gramNodeWeight 17 9 : ℤ) * pairsWide 930 oddCrossLitB1P17N9 +
      (gramNodeWeight 17 10 : ℤ) * pairsWide 930 oddCrossLitB1P17N10 +
      (gramNodeWeight 17 11 : ℤ) * pairsWide 930 oddCrossLitB1P17N11 +
      (gramNodeWeight 17 12 : ℤ) * pairsWide 930 oddCrossLitB1P17N12 +
      (gramNodeWeight 17 13 : ℤ) * pairsWide 930 oddCrossLitB1P17N13 +
      (gramNodeWeight 17 14 : ℤ) * pairsWide 930 oddCrossLitB1P17N14 +
      (gramNodeWeight 17 15 : ℤ) * pairsWide 930 oddCrossLitB1P17N15 +
      (gramNodeWeight 17 16 : ℤ) * pairsWide 930 oddCrossLitB1P17N16 +
      (gramNodeWeight 17 17 : ℤ) * pairsWide 930 oddCrossLitB1P17N17 +
      (gramNodeWeight 17 18 : ℤ) * pairsWide 930 oddCrossLitB1P17N18 +
      (gramNodeWeight 17 19 : ℤ) * pairsWide 930 oddCrossLitB1P17N19 +
      (gramNodeWeight 17 20 : ℤ) * pairsWide 930 oddCrossLitB1P17N20 +
      (gramNodeWeight 17 21 : ℤ) * pairsWide 930 oddCrossLitB1P17N21 +
      (gramNodeWeight 17 22 : ℤ) * pairsWide 930 oddCrossLitB1P17N22 +
      (gramNodeWeight 17 23 : ℤ) * pairsWide 930 oddCrossLitB1P17N23 +
      (gramNodeWeight 17 24 : ℤ) * pairsWide 930 oddCrossLitB1P17N24 +
      (gramNodeWeight 17 25 : ℤ) * pairsWide 930 oddCrossLitB1P17N25 +
      (gramNodeWeight 17 26 : ℤ) * pairsWide 930 oddCrossLitB1P17N26 +
      (gramNodeWeight 17 27 : ℤ) * pairsWide 930 oddCrossLitB1P17N27 +
      (gramNodeWeight 17 28 : ℤ) * pairsWide 930 oddCrossLitB1P17N28 +
      (gramNodeWeight 17 29 : ℤ) * pairsWide 930 oddCrossLitB1P17N29 +
      (gramNodeWeight 17 30 : ℤ) * pairsWide 930 oddCrossLitB1P17N30 +
      (gramNodeWeight 17 31 : ℤ) * pairsWide 930 oddCrossLitB1P17N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB1P17 : ℤ) =
          (gramNodeWeight 17 0 : ℤ) * pairsWide 930 oddCrossLitB1P17N0 +
          (gramNodeWeight 17 1 : ℤ) * pairsWide 930 oddCrossLitB1P17N1 +
          (gramNodeWeight 17 2 : ℤ) * pairsWide 930 oddCrossLitB1P17N2 +
          (gramNodeWeight 17 3 : ℤ) * pairsWide 930 oddCrossLitB1P17N3 +
          (gramNodeWeight 17 4 : ℤ) * pairsWide 930 oddCrossLitB1P17N4 +
          (gramNodeWeight 17 5 : ℤ) * pairsWide 930 oddCrossLitB1P17N5 +
          (gramNodeWeight 17 6 : ℤ) * pairsWide 930 oddCrossLitB1P17N6 +
          (gramNodeWeight 17 7 : ℤ) * pairsWide 930 oddCrossLitB1P17N7 +
          (gramNodeWeight 17 8 : ℤ) * pairsWide 930 oddCrossLitB1P17N8 +
          (gramNodeWeight 17 9 : ℤ) * pairsWide 930 oddCrossLitB1P17N9 +
          (gramNodeWeight 17 10 : ℤ) * pairsWide 930 oddCrossLitB1P17N10 +
          (gramNodeWeight 17 11 : ℤ) * pairsWide 930 oddCrossLitB1P17N11 +
          (gramNodeWeight 17 12 : ℤ) * pairsWide 930 oddCrossLitB1P17N12 +
          (gramNodeWeight 17 13 : ℤ) * pairsWide 930 oddCrossLitB1P17N13 +
          (gramNodeWeight 17 14 : ℤ) * pairsWide 930 oddCrossLitB1P17N14 +
          (gramNodeWeight 17 15 : ℤ) * pairsWide 930 oddCrossLitB1P17N15 +
          (gramNodeWeight 17 16 : ℤ) * pairsWide 930 oddCrossLitB1P17N16 +
          (gramNodeWeight 17 17 : ℤ) * pairsWide 930 oddCrossLitB1P17N17 +
          (gramNodeWeight 17 18 : ℤ) * pairsWide 930 oddCrossLitB1P17N18 +
          (gramNodeWeight 17 19 : ℤ) * pairsWide 930 oddCrossLitB1P17N19 +
          (gramNodeWeight 17 20 : ℤ) * pairsWide 930 oddCrossLitB1P17N20 +
          (gramNodeWeight 17 21 : ℤ) * pairsWide 930 oddCrossLitB1P17N21 +
          (gramNodeWeight 17 22 : ℤ) * pairsWide 930 oddCrossLitB1P17N22 +
          (gramNodeWeight 17 23 : ℤ) * pairsWide 930 oddCrossLitB1P17N23 +
          (gramNodeWeight 17 24 : ℤ) * pairsWide 930 oddCrossLitB1P17N24 +
          (gramNodeWeight 17 25 : ℤ) * pairsWide 930 oddCrossLitB1P17N25 +
          (gramNodeWeight 17 26 : ℤ) * pairsWide 930 oddCrossLitB1P17N26 +
          (gramNodeWeight 17 27 : ℤ) * pairsWide 930 oddCrossLitB1P17N27 +
          (gramNodeWeight 17 28 : ℤ) * pairsWide 930 oddCrossLitB1P17N28 +
          (gramNodeWeight 17 29 : ℤ) * pairsWide 930 oddCrossLitB1P17N29 +
          (gramNodeWeight 17 30 : ℤ) * pairsWide 930 oddCrossLitB1P17N30 +
          (gramNodeWeight 17 31 : ℤ) * pairsWide 930 oddCrossLitB1P17N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB1P17N0.1, oddCrossB1P17N1.1, oddCrossB1P17N2.1,
    oddCrossB1P17N3.1, oddCrossB1P17N4.1, oddCrossB1P17N5.1,
    oddCrossB1P17N6.1, oddCrossB1P17N7.1, oddCrossB1P17N8.1,
    oddCrossB1P17N9.1, oddCrossB1P17N10.1, oddCrossB1P17N11.1,
    oddCrossB1P17N12.1, oddCrossB1P17N13.1, oddCrossB1P17N14.1,
    oddCrossB1P17N15.1, oddCrossB1P17N16.1, oddCrossB1P17N17.1,
    oddCrossB1P17N18.1, oddCrossB1P17N19.1, oddCrossB1P17N20.1,
    oddCrossB1P17N21.1, oddCrossB1P17N22.1, oddCrossB1P17N23.1,
    oddCrossB1P17N24.1, oddCrossB1P17N25.1, oddCrossB1P17N26.1,
    oddCrossB1P17N27.1, oddCrossB1P17N28.1, oddCrossB1P17N29.1,
    oddCrossB1P17N30.1, oddCrossB1P17N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
