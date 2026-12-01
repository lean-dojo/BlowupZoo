/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P35A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P35B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P35A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P35B

/-!
# The kernel of the cross pairs of the block `4` on panel `35`

## Motivation

What do the `32` nodes of panel `35` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `20` to `24`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB4P35`, `oddCrossAbsB4P35` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB4P35`, `oddCrossPanelB4P35` (one example): the literal is
  `oddCrossPanelSum 4 35` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B4P35A.lean` and `B4P35B.lean`. `B4Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `35` the output of `oddCrossOut 4` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB4P35 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 4 35 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB4P35N0, oddCrossFlagB4P35N1, oddCrossFlagB4P35N2,
    oddCrossFlagB4P35N3, oddCrossFlagB4P35N4, oddCrossFlagB4P35N5,
    oddCrossFlagB4P35N6, oddCrossFlagB4P35N7, oddCrossFlagB4P35N8,
    oddCrossFlagB4P35N9, oddCrossFlagB4P35N10, oddCrossFlagB4P35N11,
    oddCrossFlagB4P35N12, oddCrossFlagB4P35N13, oddCrossFlagB4P35N14,
    oddCrossFlagB4P35N15, oddCrossFlagB4P35N16, oddCrossFlagB4P35N17,
    oddCrossFlagB4P35N18, oddCrossFlagB4P35N19, oddCrossFlagB4P35N20,
    oddCrossFlagB4P35N21, oddCrossFlagB4P35N22, oddCrossFlagB4P35N23,
    oddCrossFlagB4P35N24, oddCrossFlagB4P35N25, oddCrossFlagB4P35N26,
    oddCrossFlagB4P35N27, oddCrossFlagB4P35N28, oddCrossFlagB4P35N29,
    oddCrossFlagB4P35N30, oddCrossFlagB4P35N31]

/-- At all `32` nodes of panel `35` the sums of the coefficients of the table rows of the five
stored fields of the block `4` pass their test. -/
theorem oddCrossAbsB4P35 : ∀ i < 32, oddCrossAbsOk 4 35 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB4P35N0.2, oddCrossB4P35N1.2, oddCrossB4P35N2.2,
    oddCrossB4P35N3.2, oddCrossB4P35N4.2, oddCrossB4P35N5.2,
    oddCrossB4P35N6.2, oddCrossB4P35N7.2, oddCrossB4P35N8.2,
    oddCrossB4P35N9.2, oddCrossB4P35N10.2, oddCrossB4P35N11.2,
    oddCrossB4P35N12.2, oddCrossB4P35N13.2, oddCrossB4P35N14.2,
    oddCrossB4P35N15.2, oddCrossB4P35N16.2, oddCrossB4P35N17.2,
    oddCrossB4P35N18.2, oddCrossB4P35N19.2, oddCrossB4P35N20.2,
    oddCrossB4P35N21.2, oddCrossB4P35N22.2, oddCrossB4P35N23.2,
    oddCrossB4P35N24.2, oddCrossB4P35N25.2, oddCrossB4P35N26.2,
    oddCrossB4P35N27.2, oddCrossB4P35N28.2, oddCrossB4P35N29.2,
    oddCrossB4P35N30.2, oddCrossB4P35N31.2]

/-- The pair rows of the `32` nodes of panel `35` of the block `4` with the node weights, plus
the bias. -/
def oddCrossPanelLitB4P35 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 35 0 : ℤ) * pairsWide 930 oddCrossLitB4P35N0 +
      (gramNodeWeight 35 1 : ℤ) * pairsWide 930 oddCrossLitB4P35N1 +
      (gramNodeWeight 35 2 : ℤ) * pairsWide 930 oddCrossLitB4P35N2 +
      (gramNodeWeight 35 3 : ℤ) * pairsWide 930 oddCrossLitB4P35N3 +
      (gramNodeWeight 35 4 : ℤ) * pairsWide 930 oddCrossLitB4P35N4 +
      (gramNodeWeight 35 5 : ℤ) * pairsWide 930 oddCrossLitB4P35N5 +
      (gramNodeWeight 35 6 : ℤ) * pairsWide 930 oddCrossLitB4P35N6 +
      (gramNodeWeight 35 7 : ℤ) * pairsWide 930 oddCrossLitB4P35N7 +
      (gramNodeWeight 35 8 : ℤ) * pairsWide 930 oddCrossLitB4P35N8 +
      (gramNodeWeight 35 9 : ℤ) * pairsWide 930 oddCrossLitB4P35N9 +
      (gramNodeWeight 35 10 : ℤ) * pairsWide 930 oddCrossLitB4P35N10 +
      (gramNodeWeight 35 11 : ℤ) * pairsWide 930 oddCrossLitB4P35N11 +
      (gramNodeWeight 35 12 : ℤ) * pairsWide 930 oddCrossLitB4P35N12 +
      (gramNodeWeight 35 13 : ℤ) * pairsWide 930 oddCrossLitB4P35N13 +
      (gramNodeWeight 35 14 : ℤ) * pairsWide 930 oddCrossLitB4P35N14 +
      (gramNodeWeight 35 15 : ℤ) * pairsWide 930 oddCrossLitB4P35N15 +
      (gramNodeWeight 35 16 : ℤ) * pairsWide 930 oddCrossLitB4P35N16 +
      (gramNodeWeight 35 17 : ℤ) * pairsWide 930 oddCrossLitB4P35N17 +
      (gramNodeWeight 35 18 : ℤ) * pairsWide 930 oddCrossLitB4P35N18 +
      (gramNodeWeight 35 19 : ℤ) * pairsWide 930 oddCrossLitB4P35N19 +
      (gramNodeWeight 35 20 : ℤ) * pairsWide 930 oddCrossLitB4P35N20 +
      (gramNodeWeight 35 21 : ℤ) * pairsWide 930 oddCrossLitB4P35N21 +
      (gramNodeWeight 35 22 : ℤ) * pairsWide 930 oddCrossLitB4P35N22 +
      (gramNodeWeight 35 23 : ℤ) * pairsWide 930 oddCrossLitB4P35N23 +
      (gramNodeWeight 35 24 : ℤ) * pairsWide 930 oddCrossLitB4P35N24 +
      (gramNodeWeight 35 25 : ℤ) * pairsWide 930 oddCrossLitB4P35N25 +
      (gramNodeWeight 35 26 : ℤ) * pairsWide 930 oddCrossLitB4P35N26 +
      (gramNodeWeight 35 27 : ℤ) * pairsWide 930 oddCrossLitB4P35N27 +
      (gramNodeWeight 35 28 : ℤ) * pairsWide 930 oddCrossLitB4P35N28 +
      (gramNodeWeight 35 29 : ℤ) * pairsWide 930 oddCrossLitB4P35N29 +
      (gramNodeWeight 35 30 : ℤ) * pairsWide 930 oddCrossLitB4P35N30 +
      (gramNodeWeight 35 31 : ℤ) * pairsWide 930 oddCrossLitB4P35N31 +
      zBias 256 930))

/-- The literal of panel `35` of the block `4` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB4P35 :
    (oddCrossPanelLitB4P35 : ℤ) = oddCrossPanelSum 4 35 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB4P35 : ℤ) =
      (gramNodeWeight 35 0 : ℤ) * pairsWide 930 oddCrossLitB4P35N0 +
      (gramNodeWeight 35 1 : ℤ) * pairsWide 930 oddCrossLitB4P35N1 +
      (gramNodeWeight 35 2 : ℤ) * pairsWide 930 oddCrossLitB4P35N2 +
      (gramNodeWeight 35 3 : ℤ) * pairsWide 930 oddCrossLitB4P35N3 +
      (gramNodeWeight 35 4 : ℤ) * pairsWide 930 oddCrossLitB4P35N4 +
      (gramNodeWeight 35 5 : ℤ) * pairsWide 930 oddCrossLitB4P35N5 +
      (gramNodeWeight 35 6 : ℤ) * pairsWide 930 oddCrossLitB4P35N6 +
      (gramNodeWeight 35 7 : ℤ) * pairsWide 930 oddCrossLitB4P35N7 +
      (gramNodeWeight 35 8 : ℤ) * pairsWide 930 oddCrossLitB4P35N8 +
      (gramNodeWeight 35 9 : ℤ) * pairsWide 930 oddCrossLitB4P35N9 +
      (gramNodeWeight 35 10 : ℤ) * pairsWide 930 oddCrossLitB4P35N10 +
      (gramNodeWeight 35 11 : ℤ) * pairsWide 930 oddCrossLitB4P35N11 +
      (gramNodeWeight 35 12 : ℤ) * pairsWide 930 oddCrossLitB4P35N12 +
      (gramNodeWeight 35 13 : ℤ) * pairsWide 930 oddCrossLitB4P35N13 +
      (gramNodeWeight 35 14 : ℤ) * pairsWide 930 oddCrossLitB4P35N14 +
      (gramNodeWeight 35 15 : ℤ) * pairsWide 930 oddCrossLitB4P35N15 +
      (gramNodeWeight 35 16 : ℤ) * pairsWide 930 oddCrossLitB4P35N16 +
      (gramNodeWeight 35 17 : ℤ) * pairsWide 930 oddCrossLitB4P35N17 +
      (gramNodeWeight 35 18 : ℤ) * pairsWide 930 oddCrossLitB4P35N18 +
      (gramNodeWeight 35 19 : ℤ) * pairsWide 930 oddCrossLitB4P35N19 +
      (gramNodeWeight 35 20 : ℤ) * pairsWide 930 oddCrossLitB4P35N20 +
      (gramNodeWeight 35 21 : ℤ) * pairsWide 930 oddCrossLitB4P35N21 +
      (gramNodeWeight 35 22 : ℤ) * pairsWide 930 oddCrossLitB4P35N22 +
      (gramNodeWeight 35 23 : ℤ) * pairsWide 930 oddCrossLitB4P35N23 +
      (gramNodeWeight 35 24 : ℤ) * pairsWide 930 oddCrossLitB4P35N24 +
      (gramNodeWeight 35 25 : ℤ) * pairsWide 930 oddCrossLitB4P35N25 +
      (gramNodeWeight 35 26 : ℤ) * pairsWide 930 oddCrossLitB4P35N26 +
      (gramNodeWeight 35 27 : ℤ) * pairsWide 930 oddCrossLitB4P35N27 +
      (gramNodeWeight 35 28 : ℤ) * pairsWide 930 oddCrossLitB4P35N28 +
      (gramNodeWeight 35 29 : ℤ) * pairsWide 930 oddCrossLitB4P35N29 +
      (gramNodeWeight 35 30 : ℤ) * pairsWide 930 oddCrossLitB4P35N30 +
      (gramNodeWeight 35 31 : ℤ) * pairsWide 930 oddCrossLitB4P35N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB4P35 : ℤ) =
          (gramNodeWeight 35 0 : ℤ) * pairsWide 930 oddCrossLitB4P35N0 +
          (gramNodeWeight 35 1 : ℤ) * pairsWide 930 oddCrossLitB4P35N1 +
          (gramNodeWeight 35 2 : ℤ) * pairsWide 930 oddCrossLitB4P35N2 +
          (gramNodeWeight 35 3 : ℤ) * pairsWide 930 oddCrossLitB4P35N3 +
          (gramNodeWeight 35 4 : ℤ) * pairsWide 930 oddCrossLitB4P35N4 +
          (gramNodeWeight 35 5 : ℤ) * pairsWide 930 oddCrossLitB4P35N5 +
          (gramNodeWeight 35 6 : ℤ) * pairsWide 930 oddCrossLitB4P35N6 +
          (gramNodeWeight 35 7 : ℤ) * pairsWide 930 oddCrossLitB4P35N7 +
          (gramNodeWeight 35 8 : ℤ) * pairsWide 930 oddCrossLitB4P35N8 +
          (gramNodeWeight 35 9 : ℤ) * pairsWide 930 oddCrossLitB4P35N9 +
          (gramNodeWeight 35 10 : ℤ) * pairsWide 930 oddCrossLitB4P35N10 +
          (gramNodeWeight 35 11 : ℤ) * pairsWide 930 oddCrossLitB4P35N11 +
          (gramNodeWeight 35 12 : ℤ) * pairsWide 930 oddCrossLitB4P35N12 +
          (gramNodeWeight 35 13 : ℤ) * pairsWide 930 oddCrossLitB4P35N13 +
          (gramNodeWeight 35 14 : ℤ) * pairsWide 930 oddCrossLitB4P35N14 +
          (gramNodeWeight 35 15 : ℤ) * pairsWide 930 oddCrossLitB4P35N15 +
          (gramNodeWeight 35 16 : ℤ) * pairsWide 930 oddCrossLitB4P35N16 +
          (gramNodeWeight 35 17 : ℤ) * pairsWide 930 oddCrossLitB4P35N17 +
          (gramNodeWeight 35 18 : ℤ) * pairsWide 930 oddCrossLitB4P35N18 +
          (gramNodeWeight 35 19 : ℤ) * pairsWide 930 oddCrossLitB4P35N19 +
          (gramNodeWeight 35 20 : ℤ) * pairsWide 930 oddCrossLitB4P35N20 +
          (gramNodeWeight 35 21 : ℤ) * pairsWide 930 oddCrossLitB4P35N21 +
          (gramNodeWeight 35 22 : ℤ) * pairsWide 930 oddCrossLitB4P35N22 +
          (gramNodeWeight 35 23 : ℤ) * pairsWide 930 oddCrossLitB4P35N23 +
          (gramNodeWeight 35 24 : ℤ) * pairsWide 930 oddCrossLitB4P35N24 +
          (gramNodeWeight 35 25 : ℤ) * pairsWide 930 oddCrossLitB4P35N25 +
          (gramNodeWeight 35 26 : ℤ) * pairsWide 930 oddCrossLitB4P35N26 +
          (gramNodeWeight 35 27 : ℤ) * pairsWide 930 oddCrossLitB4P35N27 +
          (gramNodeWeight 35 28 : ℤ) * pairsWide 930 oddCrossLitB4P35N28 +
          (gramNodeWeight 35 29 : ℤ) * pairsWide 930 oddCrossLitB4P35N29 +
          (gramNodeWeight 35 30 : ℤ) * pairsWide 930 oddCrossLitB4P35N30 +
          (gramNodeWeight 35 31 : ℤ) * pairsWide 930 oddCrossLitB4P35N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB4P35N0.1, oddCrossB4P35N1.1, oddCrossB4P35N2.1,
    oddCrossB4P35N3.1, oddCrossB4P35N4.1, oddCrossB4P35N5.1,
    oddCrossB4P35N6.1, oddCrossB4P35N7.1, oddCrossB4P35N8.1,
    oddCrossB4P35N9.1, oddCrossB4P35N10.1, oddCrossB4P35N11.1,
    oddCrossB4P35N12.1, oddCrossB4P35N13.1, oddCrossB4P35N14.1,
    oddCrossB4P35N15.1, oddCrossB4P35N16.1, oddCrossB4P35N17.1,
    oddCrossB4P35N18.1, oddCrossB4P35N19.1, oddCrossB4P35N20.1,
    oddCrossB4P35N21.1, oddCrossB4P35N22.1, oddCrossB4P35N23.1,
    oddCrossB4P35N24.1, oddCrossB4P35N25.1, oddCrossB4P35N26.1,
    oddCrossB4P35N27.1, oddCrossB4P35N28.1, oddCrossB4P35N29.1,
    oddCrossB4P35N30.1, oddCrossB4P35N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
