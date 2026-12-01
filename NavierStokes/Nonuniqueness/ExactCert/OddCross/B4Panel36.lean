/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P36A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P36B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P36A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P36B

/-!
# The kernel of the cross pairs of the block `4` on panel `36`

## Motivation

What do the `32` nodes of panel `36` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `20` to `24`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB4P36`, `oddCrossAbsB4P36` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB4P36`, `oddCrossPanelB4P36` (one example): the literal is
  `oddCrossPanelSum 4 36` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B4P36A.lean` and `B4P36B.lean`. `B4Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `36` the output of `oddCrossOut 4` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB4P36 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 4 36 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB4P36N0, oddCrossFlagB4P36N1, oddCrossFlagB4P36N2,
    oddCrossFlagB4P36N3, oddCrossFlagB4P36N4, oddCrossFlagB4P36N5,
    oddCrossFlagB4P36N6, oddCrossFlagB4P36N7, oddCrossFlagB4P36N8,
    oddCrossFlagB4P36N9, oddCrossFlagB4P36N10, oddCrossFlagB4P36N11,
    oddCrossFlagB4P36N12, oddCrossFlagB4P36N13, oddCrossFlagB4P36N14,
    oddCrossFlagB4P36N15, oddCrossFlagB4P36N16, oddCrossFlagB4P36N17,
    oddCrossFlagB4P36N18, oddCrossFlagB4P36N19, oddCrossFlagB4P36N20,
    oddCrossFlagB4P36N21, oddCrossFlagB4P36N22, oddCrossFlagB4P36N23,
    oddCrossFlagB4P36N24, oddCrossFlagB4P36N25, oddCrossFlagB4P36N26,
    oddCrossFlagB4P36N27, oddCrossFlagB4P36N28, oddCrossFlagB4P36N29,
    oddCrossFlagB4P36N30, oddCrossFlagB4P36N31]

/-- At all `32` nodes of panel `36` the sums of the coefficients of the table rows of the five
stored fields of the block `4` pass their test. -/
theorem oddCrossAbsB4P36 : ∀ i < 32, oddCrossAbsOk 4 36 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB4P36N0.2, oddCrossB4P36N1.2, oddCrossB4P36N2.2,
    oddCrossB4P36N3.2, oddCrossB4P36N4.2, oddCrossB4P36N5.2,
    oddCrossB4P36N6.2, oddCrossB4P36N7.2, oddCrossB4P36N8.2,
    oddCrossB4P36N9.2, oddCrossB4P36N10.2, oddCrossB4P36N11.2,
    oddCrossB4P36N12.2, oddCrossB4P36N13.2, oddCrossB4P36N14.2,
    oddCrossB4P36N15.2, oddCrossB4P36N16.2, oddCrossB4P36N17.2,
    oddCrossB4P36N18.2, oddCrossB4P36N19.2, oddCrossB4P36N20.2,
    oddCrossB4P36N21.2, oddCrossB4P36N22.2, oddCrossB4P36N23.2,
    oddCrossB4P36N24.2, oddCrossB4P36N25.2, oddCrossB4P36N26.2,
    oddCrossB4P36N27.2, oddCrossB4P36N28.2, oddCrossB4P36N29.2,
    oddCrossB4P36N30.2, oddCrossB4P36N31.2]

/-- The pair rows of the `32` nodes of panel `36` of the block `4` with the node weights, plus
the bias. -/
def oddCrossPanelLitB4P36 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 36 0 : ℤ) * pairsWide 930 oddCrossLitB4P36N0 +
      (gramNodeWeight 36 1 : ℤ) * pairsWide 930 oddCrossLitB4P36N1 +
      (gramNodeWeight 36 2 : ℤ) * pairsWide 930 oddCrossLitB4P36N2 +
      (gramNodeWeight 36 3 : ℤ) * pairsWide 930 oddCrossLitB4P36N3 +
      (gramNodeWeight 36 4 : ℤ) * pairsWide 930 oddCrossLitB4P36N4 +
      (gramNodeWeight 36 5 : ℤ) * pairsWide 930 oddCrossLitB4P36N5 +
      (gramNodeWeight 36 6 : ℤ) * pairsWide 930 oddCrossLitB4P36N6 +
      (gramNodeWeight 36 7 : ℤ) * pairsWide 930 oddCrossLitB4P36N7 +
      (gramNodeWeight 36 8 : ℤ) * pairsWide 930 oddCrossLitB4P36N8 +
      (gramNodeWeight 36 9 : ℤ) * pairsWide 930 oddCrossLitB4P36N9 +
      (gramNodeWeight 36 10 : ℤ) * pairsWide 930 oddCrossLitB4P36N10 +
      (gramNodeWeight 36 11 : ℤ) * pairsWide 930 oddCrossLitB4P36N11 +
      (gramNodeWeight 36 12 : ℤ) * pairsWide 930 oddCrossLitB4P36N12 +
      (gramNodeWeight 36 13 : ℤ) * pairsWide 930 oddCrossLitB4P36N13 +
      (gramNodeWeight 36 14 : ℤ) * pairsWide 930 oddCrossLitB4P36N14 +
      (gramNodeWeight 36 15 : ℤ) * pairsWide 930 oddCrossLitB4P36N15 +
      (gramNodeWeight 36 16 : ℤ) * pairsWide 930 oddCrossLitB4P36N16 +
      (gramNodeWeight 36 17 : ℤ) * pairsWide 930 oddCrossLitB4P36N17 +
      (gramNodeWeight 36 18 : ℤ) * pairsWide 930 oddCrossLitB4P36N18 +
      (gramNodeWeight 36 19 : ℤ) * pairsWide 930 oddCrossLitB4P36N19 +
      (gramNodeWeight 36 20 : ℤ) * pairsWide 930 oddCrossLitB4P36N20 +
      (gramNodeWeight 36 21 : ℤ) * pairsWide 930 oddCrossLitB4P36N21 +
      (gramNodeWeight 36 22 : ℤ) * pairsWide 930 oddCrossLitB4P36N22 +
      (gramNodeWeight 36 23 : ℤ) * pairsWide 930 oddCrossLitB4P36N23 +
      (gramNodeWeight 36 24 : ℤ) * pairsWide 930 oddCrossLitB4P36N24 +
      (gramNodeWeight 36 25 : ℤ) * pairsWide 930 oddCrossLitB4P36N25 +
      (gramNodeWeight 36 26 : ℤ) * pairsWide 930 oddCrossLitB4P36N26 +
      (gramNodeWeight 36 27 : ℤ) * pairsWide 930 oddCrossLitB4P36N27 +
      (gramNodeWeight 36 28 : ℤ) * pairsWide 930 oddCrossLitB4P36N28 +
      (gramNodeWeight 36 29 : ℤ) * pairsWide 930 oddCrossLitB4P36N29 +
      (gramNodeWeight 36 30 : ℤ) * pairsWide 930 oddCrossLitB4P36N30 +
      (gramNodeWeight 36 31 : ℤ) * pairsWide 930 oddCrossLitB4P36N31 +
      zBias 256 930))

/-- The literal of panel `36` of the block `4` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB4P36 :
    (oddCrossPanelLitB4P36 : ℤ) = oddCrossPanelSum 4 36 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB4P36 : ℤ) =
      (gramNodeWeight 36 0 : ℤ) * pairsWide 930 oddCrossLitB4P36N0 +
      (gramNodeWeight 36 1 : ℤ) * pairsWide 930 oddCrossLitB4P36N1 +
      (gramNodeWeight 36 2 : ℤ) * pairsWide 930 oddCrossLitB4P36N2 +
      (gramNodeWeight 36 3 : ℤ) * pairsWide 930 oddCrossLitB4P36N3 +
      (gramNodeWeight 36 4 : ℤ) * pairsWide 930 oddCrossLitB4P36N4 +
      (gramNodeWeight 36 5 : ℤ) * pairsWide 930 oddCrossLitB4P36N5 +
      (gramNodeWeight 36 6 : ℤ) * pairsWide 930 oddCrossLitB4P36N6 +
      (gramNodeWeight 36 7 : ℤ) * pairsWide 930 oddCrossLitB4P36N7 +
      (gramNodeWeight 36 8 : ℤ) * pairsWide 930 oddCrossLitB4P36N8 +
      (gramNodeWeight 36 9 : ℤ) * pairsWide 930 oddCrossLitB4P36N9 +
      (gramNodeWeight 36 10 : ℤ) * pairsWide 930 oddCrossLitB4P36N10 +
      (gramNodeWeight 36 11 : ℤ) * pairsWide 930 oddCrossLitB4P36N11 +
      (gramNodeWeight 36 12 : ℤ) * pairsWide 930 oddCrossLitB4P36N12 +
      (gramNodeWeight 36 13 : ℤ) * pairsWide 930 oddCrossLitB4P36N13 +
      (gramNodeWeight 36 14 : ℤ) * pairsWide 930 oddCrossLitB4P36N14 +
      (gramNodeWeight 36 15 : ℤ) * pairsWide 930 oddCrossLitB4P36N15 +
      (gramNodeWeight 36 16 : ℤ) * pairsWide 930 oddCrossLitB4P36N16 +
      (gramNodeWeight 36 17 : ℤ) * pairsWide 930 oddCrossLitB4P36N17 +
      (gramNodeWeight 36 18 : ℤ) * pairsWide 930 oddCrossLitB4P36N18 +
      (gramNodeWeight 36 19 : ℤ) * pairsWide 930 oddCrossLitB4P36N19 +
      (gramNodeWeight 36 20 : ℤ) * pairsWide 930 oddCrossLitB4P36N20 +
      (gramNodeWeight 36 21 : ℤ) * pairsWide 930 oddCrossLitB4P36N21 +
      (gramNodeWeight 36 22 : ℤ) * pairsWide 930 oddCrossLitB4P36N22 +
      (gramNodeWeight 36 23 : ℤ) * pairsWide 930 oddCrossLitB4P36N23 +
      (gramNodeWeight 36 24 : ℤ) * pairsWide 930 oddCrossLitB4P36N24 +
      (gramNodeWeight 36 25 : ℤ) * pairsWide 930 oddCrossLitB4P36N25 +
      (gramNodeWeight 36 26 : ℤ) * pairsWide 930 oddCrossLitB4P36N26 +
      (gramNodeWeight 36 27 : ℤ) * pairsWide 930 oddCrossLitB4P36N27 +
      (gramNodeWeight 36 28 : ℤ) * pairsWide 930 oddCrossLitB4P36N28 +
      (gramNodeWeight 36 29 : ℤ) * pairsWide 930 oddCrossLitB4P36N29 +
      (gramNodeWeight 36 30 : ℤ) * pairsWide 930 oddCrossLitB4P36N30 +
      (gramNodeWeight 36 31 : ℤ) * pairsWide 930 oddCrossLitB4P36N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB4P36 : ℤ) =
          (gramNodeWeight 36 0 : ℤ) * pairsWide 930 oddCrossLitB4P36N0 +
          (gramNodeWeight 36 1 : ℤ) * pairsWide 930 oddCrossLitB4P36N1 +
          (gramNodeWeight 36 2 : ℤ) * pairsWide 930 oddCrossLitB4P36N2 +
          (gramNodeWeight 36 3 : ℤ) * pairsWide 930 oddCrossLitB4P36N3 +
          (gramNodeWeight 36 4 : ℤ) * pairsWide 930 oddCrossLitB4P36N4 +
          (gramNodeWeight 36 5 : ℤ) * pairsWide 930 oddCrossLitB4P36N5 +
          (gramNodeWeight 36 6 : ℤ) * pairsWide 930 oddCrossLitB4P36N6 +
          (gramNodeWeight 36 7 : ℤ) * pairsWide 930 oddCrossLitB4P36N7 +
          (gramNodeWeight 36 8 : ℤ) * pairsWide 930 oddCrossLitB4P36N8 +
          (gramNodeWeight 36 9 : ℤ) * pairsWide 930 oddCrossLitB4P36N9 +
          (gramNodeWeight 36 10 : ℤ) * pairsWide 930 oddCrossLitB4P36N10 +
          (gramNodeWeight 36 11 : ℤ) * pairsWide 930 oddCrossLitB4P36N11 +
          (gramNodeWeight 36 12 : ℤ) * pairsWide 930 oddCrossLitB4P36N12 +
          (gramNodeWeight 36 13 : ℤ) * pairsWide 930 oddCrossLitB4P36N13 +
          (gramNodeWeight 36 14 : ℤ) * pairsWide 930 oddCrossLitB4P36N14 +
          (gramNodeWeight 36 15 : ℤ) * pairsWide 930 oddCrossLitB4P36N15 +
          (gramNodeWeight 36 16 : ℤ) * pairsWide 930 oddCrossLitB4P36N16 +
          (gramNodeWeight 36 17 : ℤ) * pairsWide 930 oddCrossLitB4P36N17 +
          (gramNodeWeight 36 18 : ℤ) * pairsWide 930 oddCrossLitB4P36N18 +
          (gramNodeWeight 36 19 : ℤ) * pairsWide 930 oddCrossLitB4P36N19 +
          (gramNodeWeight 36 20 : ℤ) * pairsWide 930 oddCrossLitB4P36N20 +
          (gramNodeWeight 36 21 : ℤ) * pairsWide 930 oddCrossLitB4P36N21 +
          (gramNodeWeight 36 22 : ℤ) * pairsWide 930 oddCrossLitB4P36N22 +
          (gramNodeWeight 36 23 : ℤ) * pairsWide 930 oddCrossLitB4P36N23 +
          (gramNodeWeight 36 24 : ℤ) * pairsWide 930 oddCrossLitB4P36N24 +
          (gramNodeWeight 36 25 : ℤ) * pairsWide 930 oddCrossLitB4P36N25 +
          (gramNodeWeight 36 26 : ℤ) * pairsWide 930 oddCrossLitB4P36N26 +
          (gramNodeWeight 36 27 : ℤ) * pairsWide 930 oddCrossLitB4P36N27 +
          (gramNodeWeight 36 28 : ℤ) * pairsWide 930 oddCrossLitB4P36N28 +
          (gramNodeWeight 36 29 : ℤ) * pairsWide 930 oddCrossLitB4P36N29 +
          (gramNodeWeight 36 30 : ℤ) * pairsWide 930 oddCrossLitB4P36N30 +
          (gramNodeWeight 36 31 : ℤ) * pairsWide 930 oddCrossLitB4P36N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB4P36N0.1, oddCrossB4P36N1.1, oddCrossB4P36N2.1,
    oddCrossB4P36N3.1, oddCrossB4P36N4.1, oddCrossB4P36N5.1,
    oddCrossB4P36N6.1, oddCrossB4P36N7.1, oddCrossB4P36N8.1,
    oddCrossB4P36N9.1, oddCrossB4P36N10.1, oddCrossB4P36N11.1,
    oddCrossB4P36N12.1, oddCrossB4P36N13.1, oddCrossB4P36N14.1,
    oddCrossB4P36N15.1, oddCrossB4P36N16.1, oddCrossB4P36N17.1,
    oddCrossB4P36N18.1, oddCrossB4P36N19.1, oddCrossB4P36N20.1,
    oddCrossB4P36N21.1, oddCrossB4P36N22.1, oddCrossB4P36N23.1,
    oddCrossB4P36N24.1, oddCrossB4P36N25.1, oddCrossB4P36N26.1,
    oddCrossB4P36N27.1, oddCrossB4P36N28.1, oddCrossB4P36N29.1,
    oddCrossB4P36N30.1, oddCrossB4P36N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
