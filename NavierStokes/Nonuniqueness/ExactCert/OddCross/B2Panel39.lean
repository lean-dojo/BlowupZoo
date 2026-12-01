/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P39A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P39B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P39A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P39B

/-!
# The kernel of the cross pairs of the block `2` on panel `39`

## Motivation

What do the `32` nodes of panel `39` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `10` to `14`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB2P39`, `oddCrossAbsB2P39` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB2P39`, `oddCrossPanelB2P39` (one example): the literal is
  `oddCrossPanelSum 2 39` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B2P39A.lean` and `B2P39B.lean`. `B2Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `39` the output of `oddCrossOut 2` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB2P39 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 2 39 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB2P39N0, oddCrossFlagB2P39N1, oddCrossFlagB2P39N2,
    oddCrossFlagB2P39N3, oddCrossFlagB2P39N4, oddCrossFlagB2P39N5,
    oddCrossFlagB2P39N6, oddCrossFlagB2P39N7, oddCrossFlagB2P39N8,
    oddCrossFlagB2P39N9, oddCrossFlagB2P39N10, oddCrossFlagB2P39N11,
    oddCrossFlagB2P39N12, oddCrossFlagB2P39N13, oddCrossFlagB2P39N14,
    oddCrossFlagB2P39N15, oddCrossFlagB2P39N16, oddCrossFlagB2P39N17,
    oddCrossFlagB2P39N18, oddCrossFlagB2P39N19, oddCrossFlagB2P39N20,
    oddCrossFlagB2P39N21, oddCrossFlagB2P39N22, oddCrossFlagB2P39N23,
    oddCrossFlagB2P39N24, oddCrossFlagB2P39N25, oddCrossFlagB2P39N26,
    oddCrossFlagB2P39N27, oddCrossFlagB2P39N28, oddCrossFlagB2P39N29,
    oddCrossFlagB2P39N30, oddCrossFlagB2P39N31]

/-- At all `32` nodes of panel `39` the sums of the coefficients of the table rows of the five
stored fields of the block `2` pass their test. -/
theorem oddCrossAbsB2P39 : ∀ i < 32, oddCrossAbsOk 2 39 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB2P39N0.2, oddCrossB2P39N1.2, oddCrossB2P39N2.2,
    oddCrossB2P39N3.2, oddCrossB2P39N4.2, oddCrossB2P39N5.2,
    oddCrossB2P39N6.2, oddCrossB2P39N7.2, oddCrossB2P39N8.2,
    oddCrossB2P39N9.2, oddCrossB2P39N10.2, oddCrossB2P39N11.2,
    oddCrossB2P39N12.2, oddCrossB2P39N13.2, oddCrossB2P39N14.2,
    oddCrossB2P39N15.2, oddCrossB2P39N16.2, oddCrossB2P39N17.2,
    oddCrossB2P39N18.2, oddCrossB2P39N19.2, oddCrossB2P39N20.2,
    oddCrossB2P39N21.2, oddCrossB2P39N22.2, oddCrossB2P39N23.2,
    oddCrossB2P39N24.2, oddCrossB2P39N25.2, oddCrossB2P39N26.2,
    oddCrossB2P39N27.2, oddCrossB2P39N28.2, oddCrossB2P39N29.2,
    oddCrossB2P39N30.2, oddCrossB2P39N31.2]

/-- The pair rows of the `32` nodes of panel `39` of the block `2` with the node weights, plus
the bias. -/
def oddCrossPanelLitB2P39 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 39 0 : ℤ) * pairsWide 930 oddCrossLitB2P39N0 +
      (gramNodeWeight 39 1 : ℤ) * pairsWide 930 oddCrossLitB2P39N1 +
      (gramNodeWeight 39 2 : ℤ) * pairsWide 930 oddCrossLitB2P39N2 +
      (gramNodeWeight 39 3 : ℤ) * pairsWide 930 oddCrossLitB2P39N3 +
      (gramNodeWeight 39 4 : ℤ) * pairsWide 930 oddCrossLitB2P39N4 +
      (gramNodeWeight 39 5 : ℤ) * pairsWide 930 oddCrossLitB2P39N5 +
      (gramNodeWeight 39 6 : ℤ) * pairsWide 930 oddCrossLitB2P39N6 +
      (gramNodeWeight 39 7 : ℤ) * pairsWide 930 oddCrossLitB2P39N7 +
      (gramNodeWeight 39 8 : ℤ) * pairsWide 930 oddCrossLitB2P39N8 +
      (gramNodeWeight 39 9 : ℤ) * pairsWide 930 oddCrossLitB2P39N9 +
      (gramNodeWeight 39 10 : ℤ) * pairsWide 930 oddCrossLitB2P39N10 +
      (gramNodeWeight 39 11 : ℤ) * pairsWide 930 oddCrossLitB2P39N11 +
      (gramNodeWeight 39 12 : ℤ) * pairsWide 930 oddCrossLitB2P39N12 +
      (gramNodeWeight 39 13 : ℤ) * pairsWide 930 oddCrossLitB2P39N13 +
      (gramNodeWeight 39 14 : ℤ) * pairsWide 930 oddCrossLitB2P39N14 +
      (gramNodeWeight 39 15 : ℤ) * pairsWide 930 oddCrossLitB2P39N15 +
      (gramNodeWeight 39 16 : ℤ) * pairsWide 930 oddCrossLitB2P39N16 +
      (gramNodeWeight 39 17 : ℤ) * pairsWide 930 oddCrossLitB2P39N17 +
      (gramNodeWeight 39 18 : ℤ) * pairsWide 930 oddCrossLitB2P39N18 +
      (gramNodeWeight 39 19 : ℤ) * pairsWide 930 oddCrossLitB2P39N19 +
      (gramNodeWeight 39 20 : ℤ) * pairsWide 930 oddCrossLitB2P39N20 +
      (gramNodeWeight 39 21 : ℤ) * pairsWide 930 oddCrossLitB2P39N21 +
      (gramNodeWeight 39 22 : ℤ) * pairsWide 930 oddCrossLitB2P39N22 +
      (gramNodeWeight 39 23 : ℤ) * pairsWide 930 oddCrossLitB2P39N23 +
      (gramNodeWeight 39 24 : ℤ) * pairsWide 930 oddCrossLitB2P39N24 +
      (gramNodeWeight 39 25 : ℤ) * pairsWide 930 oddCrossLitB2P39N25 +
      (gramNodeWeight 39 26 : ℤ) * pairsWide 930 oddCrossLitB2P39N26 +
      (gramNodeWeight 39 27 : ℤ) * pairsWide 930 oddCrossLitB2P39N27 +
      (gramNodeWeight 39 28 : ℤ) * pairsWide 930 oddCrossLitB2P39N28 +
      (gramNodeWeight 39 29 : ℤ) * pairsWide 930 oddCrossLitB2P39N29 +
      (gramNodeWeight 39 30 : ℤ) * pairsWide 930 oddCrossLitB2P39N30 +
      (gramNodeWeight 39 31 : ℤ) * pairsWide 930 oddCrossLitB2P39N31 +
      zBias 256 930))

/-- The literal of panel `39` of the block `2` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB2P39 :
    (oddCrossPanelLitB2P39 : ℤ) = oddCrossPanelSum 2 39 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB2P39 : ℤ) =
      (gramNodeWeight 39 0 : ℤ) * pairsWide 930 oddCrossLitB2P39N0 +
      (gramNodeWeight 39 1 : ℤ) * pairsWide 930 oddCrossLitB2P39N1 +
      (gramNodeWeight 39 2 : ℤ) * pairsWide 930 oddCrossLitB2P39N2 +
      (gramNodeWeight 39 3 : ℤ) * pairsWide 930 oddCrossLitB2P39N3 +
      (gramNodeWeight 39 4 : ℤ) * pairsWide 930 oddCrossLitB2P39N4 +
      (gramNodeWeight 39 5 : ℤ) * pairsWide 930 oddCrossLitB2P39N5 +
      (gramNodeWeight 39 6 : ℤ) * pairsWide 930 oddCrossLitB2P39N6 +
      (gramNodeWeight 39 7 : ℤ) * pairsWide 930 oddCrossLitB2P39N7 +
      (gramNodeWeight 39 8 : ℤ) * pairsWide 930 oddCrossLitB2P39N8 +
      (gramNodeWeight 39 9 : ℤ) * pairsWide 930 oddCrossLitB2P39N9 +
      (gramNodeWeight 39 10 : ℤ) * pairsWide 930 oddCrossLitB2P39N10 +
      (gramNodeWeight 39 11 : ℤ) * pairsWide 930 oddCrossLitB2P39N11 +
      (gramNodeWeight 39 12 : ℤ) * pairsWide 930 oddCrossLitB2P39N12 +
      (gramNodeWeight 39 13 : ℤ) * pairsWide 930 oddCrossLitB2P39N13 +
      (gramNodeWeight 39 14 : ℤ) * pairsWide 930 oddCrossLitB2P39N14 +
      (gramNodeWeight 39 15 : ℤ) * pairsWide 930 oddCrossLitB2P39N15 +
      (gramNodeWeight 39 16 : ℤ) * pairsWide 930 oddCrossLitB2P39N16 +
      (gramNodeWeight 39 17 : ℤ) * pairsWide 930 oddCrossLitB2P39N17 +
      (gramNodeWeight 39 18 : ℤ) * pairsWide 930 oddCrossLitB2P39N18 +
      (gramNodeWeight 39 19 : ℤ) * pairsWide 930 oddCrossLitB2P39N19 +
      (gramNodeWeight 39 20 : ℤ) * pairsWide 930 oddCrossLitB2P39N20 +
      (gramNodeWeight 39 21 : ℤ) * pairsWide 930 oddCrossLitB2P39N21 +
      (gramNodeWeight 39 22 : ℤ) * pairsWide 930 oddCrossLitB2P39N22 +
      (gramNodeWeight 39 23 : ℤ) * pairsWide 930 oddCrossLitB2P39N23 +
      (gramNodeWeight 39 24 : ℤ) * pairsWide 930 oddCrossLitB2P39N24 +
      (gramNodeWeight 39 25 : ℤ) * pairsWide 930 oddCrossLitB2P39N25 +
      (gramNodeWeight 39 26 : ℤ) * pairsWide 930 oddCrossLitB2P39N26 +
      (gramNodeWeight 39 27 : ℤ) * pairsWide 930 oddCrossLitB2P39N27 +
      (gramNodeWeight 39 28 : ℤ) * pairsWide 930 oddCrossLitB2P39N28 +
      (gramNodeWeight 39 29 : ℤ) * pairsWide 930 oddCrossLitB2P39N29 +
      (gramNodeWeight 39 30 : ℤ) * pairsWide 930 oddCrossLitB2P39N30 +
      (gramNodeWeight 39 31 : ℤ) * pairsWide 930 oddCrossLitB2P39N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB2P39 : ℤ) =
          (gramNodeWeight 39 0 : ℤ) * pairsWide 930 oddCrossLitB2P39N0 +
          (gramNodeWeight 39 1 : ℤ) * pairsWide 930 oddCrossLitB2P39N1 +
          (gramNodeWeight 39 2 : ℤ) * pairsWide 930 oddCrossLitB2P39N2 +
          (gramNodeWeight 39 3 : ℤ) * pairsWide 930 oddCrossLitB2P39N3 +
          (gramNodeWeight 39 4 : ℤ) * pairsWide 930 oddCrossLitB2P39N4 +
          (gramNodeWeight 39 5 : ℤ) * pairsWide 930 oddCrossLitB2P39N5 +
          (gramNodeWeight 39 6 : ℤ) * pairsWide 930 oddCrossLitB2P39N6 +
          (gramNodeWeight 39 7 : ℤ) * pairsWide 930 oddCrossLitB2P39N7 +
          (gramNodeWeight 39 8 : ℤ) * pairsWide 930 oddCrossLitB2P39N8 +
          (gramNodeWeight 39 9 : ℤ) * pairsWide 930 oddCrossLitB2P39N9 +
          (gramNodeWeight 39 10 : ℤ) * pairsWide 930 oddCrossLitB2P39N10 +
          (gramNodeWeight 39 11 : ℤ) * pairsWide 930 oddCrossLitB2P39N11 +
          (gramNodeWeight 39 12 : ℤ) * pairsWide 930 oddCrossLitB2P39N12 +
          (gramNodeWeight 39 13 : ℤ) * pairsWide 930 oddCrossLitB2P39N13 +
          (gramNodeWeight 39 14 : ℤ) * pairsWide 930 oddCrossLitB2P39N14 +
          (gramNodeWeight 39 15 : ℤ) * pairsWide 930 oddCrossLitB2P39N15 +
          (gramNodeWeight 39 16 : ℤ) * pairsWide 930 oddCrossLitB2P39N16 +
          (gramNodeWeight 39 17 : ℤ) * pairsWide 930 oddCrossLitB2P39N17 +
          (gramNodeWeight 39 18 : ℤ) * pairsWide 930 oddCrossLitB2P39N18 +
          (gramNodeWeight 39 19 : ℤ) * pairsWide 930 oddCrossLitB2P39N19 +
          (gramNodeWeight 39 20 : ℤ) * pairsWide 930 oddCrossLitB2P39N20 +
          (gramNodeWeight 39 21 : ℤ) * pairsWide 930 oddCrossLitB2P39N21 +
          (gramNodeWeight 39 22 : ℤ) * pairsWide 930 oddCrossLitB2P39N22 +
          (gramNodeWeight 39 23 : ℤ) * pairsWide 930 oddCrossLitB2P39N23 +
          (gramNodeWeight 39 24 : ℤ) * pairsWide 930 oddCrossLitB2P39N24 +
          (gramNodeWeight 39 25 : ℤ) * pairsWide 930 oddCrossLitB2P39N25 +
          (gramNodeWeight 39 26 : ℤ) * pairsWide 930 oddCrossLitB2P39N26 +
          (gramNodeWeight 39 27 : ℤ) * pairsWide 930 oddCrossLitB2P39N27 +
          (gramNodeWeight 39 28 : ℤ) * pairsWide 930 oddCrossLitB2P39N28 +
          (gramNodeWeight 39 29 : ℤ) * pairsWide 930 oddCrossLitB2P39N29 +
          (gramNodeWeight 39 30 : ℤ) * pairsWide 930 oddCrossLitB2P39N30 +
          (gramNodeWeight 39 31 : ℤ) * pairsWide 930 oddCrossLitB2P39N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB2P39N0.1, oddCrossB2P39N1.1, oddCrossB2P39N2.1,
    oddCrossB2P39N3.1, oddCrossB2P39N4.1, oddCrossB2P39N5.1,
    oddCrossB2P39N6.1, oddCrossB2P39N7.1, oddCrossB2P39N8.1,
    oddCrossB2P39N9.1, oddCrossB2P39N10.1, oddCrossB2P39N11.1,
    oddCrossB2P39N12.1, oddCrossB2P39N13.1, oddCrossB2P39N14.1,
    oddCrossB2P39N15.1, oddCrossB2P39N16.1, oddCrossB2P39N17.1,
    oddCrossB2P39N18.1, oddCrossB2P39N19.1, oddCrossB2P39N20.1,
    oddCrossB2P39N21.1, oddCrossB2P39N22.1, oddCrossB2P39N23.1,
    oddCrossB2P39N24.1, oddCrossB2P39N25.1, oddCrossB2P39N26.1,
    oddCrossB2P39N27.1, oddCrossB2P39N28.1, oddCrossB2P39N29.1,
    oddCrossB2P39N30.1, oddCrossB2P39N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
