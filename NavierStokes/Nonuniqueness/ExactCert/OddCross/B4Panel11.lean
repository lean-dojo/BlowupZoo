/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P11A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P11B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P11A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P11B

/-!
# The kernel of the cross pairs of the block `4` on panel `11`

## Motivation

What do the `32` nodes of panel `11` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `20` to `24`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB4P11`, `oddCrossAbsB4P11` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB4P11`, `oddCrossPanelB4P11` (one example): the literal is
  `oddCrossPanelSum 4 11` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B4P11A.lean` and `B4P11B.lean`. `B4Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `11` the output of `oddCrossOut 4` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB4P11 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 4 11 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB4P11N0, oddCrossFlagB4P11N1, oddCrossFlagB4P11N2,
    oddCrossFlagB4P11N3, oddCrossFlagB4P11N4, oddCrossFlagB4P11N5,
    oddCrossFlagB4P11N6, oddCrossFlagB4P11N7, oddCrossFlagB4P11N8,
    oddCrossFlagB4P11N9, oddCrossFlagB4P11N10, oddCrossFlagB4P11N11,
    oddCrossFlagB4P11N12, oddCrossFlagB4P11N13, oddCrossFlagB4P11N14,
    oddCrossFlagB4P11N15, oddCrossFlagB4P11N16, oddCrossFlagB4P11N17,
    oddCrossFlagB4P11N18, oddCrossFlagB4P11N19, oddCrossFlagB4P11N20,
    oddCrossFlagB4P11N21, oddCrossFlagB4P11N22, oddCrossFlagB4P11N23,
    oddCrossFlagB4P11N24, oddCrossFlagB4P11N25, oddCrossFlagB4P11N26,
    oddCrossFlagB4P11N27, oddCrossFlagB4P11N28, oddCrossFlagB4P11N29,
    oddCrossFlagB4P11N30, oddCrossFlagB4P11N31]

/-- At all `32` nodes of panel `11` the sums of the coefficients of the table rows of the five
stored fields of the block `4` pass their test. -/
theorem oddCrossAbsB4P11 : ∀ i < 32, oddCrossAbsOk 4 11 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB4P11N0.2, oddCrossB4P11N1.2, oddCrossB4P11N2.2,
    oddCrossB4P11N3.2, oddCrossB4P11N4.2, oddCrossB4P11N5.2,
    oddCrossB4P11N6.2, oddCrossB4P11N7.2, oddCrossB4P11N8.2,
    oddCrossB4P11N9.2, oddCrossB4P11N10.2, oddCrossB4P11N11.2,
    oddCrossB4P11N12.2, oddCrossB4P11N13.2, oddCrossB4P11N14.2,
    oddCrossB4P11N15.2, oddCrossB4P11N16.2, oddCrossB4P11N17.2,
    oddCrossB4P11N18.2, oddCrossB4P11N19.2, oddCrossB4P11N20.2,
    oddCrossB4P11N21.2, oddCrossB4P11N22.2, oddCrossB4P11N23.2,
    oddCrossB4P11N24.2, oddCrossB4P11N25.2, oddCrossB4P11N26.2,
    oddCrossB4P11N27.2, oddCrossB4P11N28.2, oddCrossB4P11N29.2,
    oddCrossB4P11N30.2, oddCrossB4P11N31.2]

/-- The pair rows of the `32` nodes of panel `11` of the block `4` with the node weights, plus
the bias. -/
def oddCrossPanelLitB4P11 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 11 0 : ℤ) * pairsWide 930 oddCrossLitB4P11N0 +
      (gramNodeWeight 11 1 : ℤ) * pairsWide 930 oddCrossLitB4P11N1 +
      (gramNodeWeight 11 2 : ℤ) * pairsWide 930 oddCrossLitB4P11N2 +
      (gramNodeWeight 11 3 : ℤ) * pairsWide 930 oddCrossLitB4P11N3 +
      (gramNodeWeight 11 4 : ℤ) * pairsWide 930 oddCrossLitB4P11N4 +
      (gramNodeWeight 11 5 : ℤ) * pairsWide 930 oddCrossLitB4P11N5 +
      (gramNodeWeight 11 6 : ℤ) * pairsWide 930 oddCrossLitB4P11N6 +
      (gramNodeWeight 11 7 : ℤ) * pairsWide 930 oddCrossLitB4P11N7 +
      (gramNodeWeight 11 8 : ℤ) * pairsWide 930 oddCrossLitB4P11N8 +
      (gramNodeWeight 11 9 : ℤ) * pairsWide 930 oddCrossLitB4P11N9 +
      (gramNodeWeight 11 10 : ℤ) * pairsWide 930 oddCrossLitB4P11N10 +
      (gramNodeWeight 11 11 : ℤ) * pairsWide 930 oddCrossLitB4P11N11 +
      (gramNodeWeight 11 12 : ℤ) * pairsWide 930 oddCrossLitB4P11N12 +
      (gramNodeWeight 11 13 : ℤ) * pairsWide 930 oddCrossLitB4P11N13 +
      (gramNodeWeight 11 14 : ℤ) * pairsWide 930 oddCrossLitB4P11N14 +
      (gramNodeWeight 11 15 : ℤ) * pairsWide 930 oddCrossLitB4P11N15 +
      (gramNodeWeight 11 16 : ℤ) * pairsWide 930 oddCrossLitB4P11N16 +
      (gramNodeWeight 11 17 : ℤ) * pairsWide 930 oddCrossLitB4P11N17 +
      (gramNodeWeight 11 18 : ℤ) * pairsWide 930 oddCrossLitB4P11N18 +
      (gramNodeWeight 11 19 : ℤ) * pairsWide 930 oddCrossLitB4P11N19 +
      (gramNodeWeight 11 20 : ℤ) * pairsWide 930 oddCrossLitB4P11N20 +
      (gramNodeWeight 11 21 : ℤ) * pairsWide 930 oddCrossLitB4P11N21 +
      (gramNodeWeight 11 22 : ℤ) * pairsWide 930 oddCrossLitB4P11N22 +
      (gramNodeWeight 11 23 : ℤ) * pairsWide 930 oddCrossLitB4P11N23 +
      (gramNodeWeight 11 24 : ℤ) * pairsWide 930 oddCrossLitB4P11N24 +
      (gramNodeWeight 11 25 : ℤ) * pairsWide 930 oddCrossLitB4P11N25 +
      (gramNodeWeight 11 26 : ℤ) * pairsWide 930 oddCrossLitB4P11N26 +
      (gramNodeWeight 11 27 : ℤ) * pairsWide 930 oddCrossLitB4P11N27 +
      (gramNodeWeight 11 28 : ℤ) * pairsWide 930 oddCrossLitB4P11N28 +
      (gramNodeWeight 11 29 : ℤ) * pairsWide 930 oddCrossLitB4P11N29 +
      (gramNodeWeight 11 30 : ℤ) * pairsWide 930 oddCrossLitB4P11N30 +
      (gramNodeWeight 11 31 : ℤ) * pairsWide 930 oddCrossLitB4P11N31 +
      zBias 256 930))

/-- The literal of panel `11` of the block `4` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB4P11 :
    (oddCrossPanelLitB4P11 : ℤ) = oddCrossPanelSum 4 11 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB4P11 : ℤ) =
      (gramNodeWeight 11 0 : ℤ) * pairsWide 930 oddCrossLitB4P11N0 +
      (gramNodeWeight 11 1 : ℤ) * pairsWide 930 oddCrossLitB4P11N1 +
      (gramNodeWeight 11 2 : ℤ) * pairsWide 930 oddCrossLitB4P11N2 +
      (gramNodeWeight 11 3 : ℤ) * pairsWide 930 oddCrossLitB4P11N3 +
      (gramNodeWeight 11 4 : ℤ) * pairsWide 930 oddCrossLitB4P11N4 +
      (gramNodeWeight 11 5 : ℤ) * pairsWide 930 oddCrossLitB4P11N5 +
      (gramNodeWeight 11 6 : ℤ) * pairsWide 930 oddCrossLitB4P11N6 +
      (gramNodeWeight 11 7 : ℤ) * pairsWide 930 oddCrossLitB4P11N7 +
      (gramNodeWeight 11 8 : ℤ) * pairsWide 930 oddCrossLitB4P11N8 +
      (gramNodeWeight 11 9 : ℤ) * pairsWide 930 oddCrossLitB4P11N9 +
      (gramNodeWeight 11 10 : ℤ) * pairsWide 930 oddCrossLitB4P11N10 +
      (gramNodeWeight 11 11 : ℤ) * pairsWide 930 oddCrossLitB4P11N11 +
      (gramNodeWeight 11 12 : ℤ) * pairsWide 930 oddCrossLitB4P11N12 +
      (gramNodeWeight 11 13 : ℤ) * pairsWide 930 oddCrossLitB4P11N13 +
      (gramNodeWeight 11 14 : ℤ) * pairsWide 930 oddCrossLitB4P11N14 +
      (gramNodeWeight 11 15 : ℤ) * pairsWide 930 oddCrossLitB4P11N15 +
      (gramNodeWeight 11 16 : ℤ) * pairsWide 930 oddCrossLitB4P11N16 +
      (gramNodeWeight 11 17 : ℤ) * pairsWide 930 oddCrossLitB4P11N17 +
      (gramNodeWeight 11 18 : ℤ) * pairsWide 930 oddCrossLitB4P11N18 +
      (gramNodeWeight 11 19 : ℤ) * pairsWide 930 oddCrossLitB4P11N19 +
      (gramNodeWeight 11 20 : ℤ) * pairsWide 930 oddCrossLitB4P11N20 +
      (gramNodeWeight 11 21 : ℤ) * pairsWide 930 oddCrossLitB4P11N21 +
      (gramNodeWeight 11 22 : ℤ) * pairsWide 930 oddCrossLitB4P11N22 +
      (gramNodeWeight 11 23 : ℤ) * pairsWide 930 oddCrossLitB4P11N23 +
      (gramNodeWeight 11 24 : ℤ) * pairsWide 930 oddCrossLitB4P11N24 +
      (gramNodeWeight 11 25 : ℤ) * pairsWide 930 oddCrossLitB4P11N25 +
      (gramNodeWeight 11 26 : ℤ) * pairsWide 930 oddCrossLitB4P11N26 +
      (gramNodeWeight 11 27 : ℤ) * pairsWide 930 oddCrossLitB4P11N27 +
      (gramNodeWeight 11 28 : ℤ) * pairsWide 930 oddCrossLitB4P11N28 +
      (gramNodeWeight 11 29 : ℤ) * pairsWide 930 oddCrossLitB4P11N29 +
      (gramNodeWeight 11 30 : ℤ) * pairsWide 930 oddCrossLitB4P11N30 +
      (gramNodeWeight 11 31 : ℤ) * pairsWide 930 oddCrossLitB4P11N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB4P11 : ℤ) =
          (gramNodeWeight 11 0 : ℤ) * pairsWide 930 oddCrossLitB4P11N0 +
          (gramNodeWeight 11 1 : ℤ) * pairsWide 930 oddCrossLitB4P11N1 +
          (gramNodeWeight 11 2 : ℤ) * pairsWide 930 oddCrossLitB4P11N2 +
          (gramNodeWeight 11 3 : ℤ) * pairsWide 930 oddCrossLitB4P11N3 +
          (gramNodeWeight 11 4 : ℤ) * pairsWide 930 oddCrossLitB4P11N4 +
          (gramNodeWeight 11 5 : ℤ) * pairsWide 930 oddCrossLitB4P11N5 +
          (gramNodeWeight 11 6 : ℤ) * pairsWide 930 oddCrossLitB4P11N6 +
          (gramNodeWeight 11 7 : ℤ) * pairsWide 930 oddCrossLitB4P11N7 +
          (gramNodeWeight 11 8 : ℤ) * pairsWide 930 oddCrossLitB4P11N8 +
          (gramNodeWeight 11 9 : ℤ) * pairsWide 930 oddCrossLitB4P11N9 +
          (gramNodeWeight 11 10 : ℤ) * pairsWide 930 oddCrossLitB4P11N10 +
          (gramNodeWeight 11 11 : ℤ) * pairsWide 930 oddCrossLitB4P11N11 +
          (gramNodeWeight 11 12 : ℤ) * pairsWide 930 oddCrossLitB4P11N12 +
          (gramNodeWeight 11 13 : ℤ) * pairsWide 930 oddCrossLitB4P11N13 +
          (gramNodeWeight 11 14 : ℤ) * pairsWide 930 oddCrossLitB4P11N14 +
          (gramNodeWeight 11 15 : ℤ) * pairsWide 930 oddCrossLitB4P11N15 +
          (gramNodeWeight 11 16 : ℤ) * pairsWide 930 oddCrossLitB4P11N16 +
          (gramNodeWeight 11 17 : ℤ) * pairsWide 930 oddCrossLitB4P11N17 +
          (gramNodeWeight 11 18 : ℤ) * pairsWide 930 oddCrossLitB4P11N18 +
          (gramNodeWeight 11 19 : ℤ) * pairsWide 930 oddCrossLitB4P11N19 +
          (gramNodeWeight 11 20 : ℤ) * pairsWide 930 oddCrossLitB4P11N20 +
          (gramNodeWeight 11 21 : ℤ) * pairsWide 930 oddCrossLitB4P11N21 +
          (gramNodeWeight 11 22 : ℤ) * pairsWide 930 oddCrossLitB4P11N22 +
          (gramNodeWeight 11 23 : ℤ) * pairsWide 930 oddCrossLitB4P11N23 +
          (gramNodeWeight 11 24 : ℤ) * pairsWide 930 oddCrossLitB4P11N24 +
          (gramNodeWeight 11 25 : ℤ) * pairsWide 930 oddCrossLitB4P11N25 +
          (gramNodeWeight 11 26 : ℤ) * pairsWide 930 oddCrossLitB4P11N26 +
          (gramNodeWeight 11 27 : ℤ) * pairsWide 930 oddCrossLitB4P11N27 +
          (gramNodeWeight 11 28 : ℤ) * pairsWide 930 oddCrossLitB4P11N28 +
          (gramNodeWeight 11 29 : ℤ) * pairsWide 930 oddCrossLitB4P11N29 +
          (gramNodeWeight 11 30 : ℤ) * pairsWide 930 oddCrossLitB4P11N30 +
          (gramNodeWeight 11 31 : ℤ) * pairsWide 930 oddCrossLitB4P11N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB4P11N0.1, oddCrossB4P11N1.1, oddCrossB4P11N2.1,
    oddCrossB4P11N3.1, oddCrossB4P11N4.1, oddCrossB4P11N5.1,
    oddCrossB4P11N6.1, oddCrossB4P11N7.1, oddCrossB4P11N8.1,
    oddCrossB4P11N9.1, oddCrossB4P11N10.1, oddCrossB4P11N11.1,
    oddCrossB4P11N12.1, oddCrossB4P11N13.1, oddCrossB4P11N14.1,
    oddCrossB4P11N15.1, oddCrossB4P11N16.1, oddCrossB4P11N17.1,
    oddCrossB4P11N18.1, oddCrossB4P11N19.1, oddCrossB4P11N20.1,
    oddCrossB4P11N21.1, oddCrossB4P11N22.1, oddCrossB4P11N23.1,
    oddCrossB4P11N24.1, oddCrossB4P11N25.1, oddCrossB4P11N26.1,
    oddCrossB4P11N27.1, oddCrossB4P11N28.1, oddCrossB4P11N29.1,
    oddCrossB4P11N30.1, oddCrossB4P11N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
