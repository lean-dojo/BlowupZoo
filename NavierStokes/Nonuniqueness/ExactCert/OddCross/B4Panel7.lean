/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P7A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P7B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P7A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P7B

/-!
# The kernel of the cross pairs of the block `4` on panel `7`

## Motivation

What do the `32` nodes of panel `7` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `20` to `24`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB4P7`, `oddCrossAbsB4P7` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB4P7`, `oddCrossPanelB4P7` (one example): the literal is `oddCrossPanelSum 4 7`
  plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B4P7A.lean` and `B4P7B.lean`. `B4Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `7` the output of `oddCrossOut 4` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB4P7 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 4 7 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB4P7N0, oddCrossFlagB4P7N1, oddCrossFlagB4P7N2,
    oddCrossFlagB4P7N3, oddCrossFlagB4P7N4, oddCrossFlagB4P7N5,
    oddCrossFlagB4P7N6, oddCrossFlagB4P7N7, oddCrossFlagB4P7N8,
    oddCrossFlagB4P7N9, oddCrossFlagB4P7N10, oddCrossFlagB4P7N11,
    oddCrossFlagB4P7N12, oddCrossFlagB4P7N13, oddCrossFlagB4P7N14,
    oddCrossFlagB4P7N15, oddCrossFlagB4P7N16, oddCrossFlagB4P7N17,
    oddCrossFlagB4P7N18, oddCrossFlagB4P7N19, oddCrossFlagB4P7N20,
    oddCrossFlagB4P7N21, oddCrossFlagB4P7N22, oddCrossFlagB4P7N23,
    oddCrossFlagB4P7N24, oddCrossFlagB4P7N25, oddCrossFlagB4P7N26,
    oddCrossFlagB4P7N27, oddCrossFlagB4P7N28, oddCrossFlagB4P7N29,
    oddCrossFlagB4P7N30, oddCrossFlagB4P7N31]

/-- At all `32` nodes of panel `7` the sums of the coefficients of the table rows of the five
stored fields of the block `4` pass their test. -/
theorem oddCrossAbsB4P7 : ∀ i < 32, oddCrossAbsOk 4 7 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB4P7N0.2, oddCrossB4P7N1.2, oddCrossB4P7N2.2,
    oddCrossB4P7N3.2, oddCrossB4P7N4.2, oddCrossB4P7N5.2,
    oddCrossB4P7N6.2, oddCrossB4P7N7.2, oddCrossB4P7N8.2,
    oddCrossB4P7N9.2, oddCrossB4P7N10.2, oddCrossB4P7N11.2,
    oddCrossB4P7N12.2, oddCrossB4P7N13.2, oddCrossB4P7N14.2,
    oddCrossB4P7N15.2, oddCrossB4P7N16.2, oddCrossB4P7N17.2,
    oddCrossB4P7N18.2, oddCrossB4P7N19.2, oddCrossB4P7N20.2,
    oddCrossB4P7N21.2, oddCrossB4P7N22.2, oddCrossB4P7N23.2,
    oddCrossB4P7N24.2, oddCrossB4P7N25.2, oddCrossB4P7N26.2,
    oddCrossB4P7N27.2, oddCrossB4P7N28.2, oddCrossB4P7N29.2,
    oddCrossB4P7N30.2, oddCrossB4P7N31.2]

/-- The pair rows of the `32` nodes of panel `7` of the block `4` with the node weights, plus the
bias. -/
def oddCrossPanelLitB4P7 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 7 0 : ℤ) * pairsWide 930 oddCrossLitB4P7N0 +
      (gramNodeWeight 7 1 : ℤ) * pairsWide 930 oddCrossLitB4P7N1 +
      (gramNodeWeight 7 2 : ℤ) * pairsWide 930 oddCrossLitB4P7N2 +
      (gramNodeWeight 7 3 : ℤ) * pairsWide 930 oddCrossLitB4P7N3 +
      (gramNodeWeight 7 4 : ℤ) * pairsWide 930 oddCrossLitB4P7N4 +
      (gramNodeWeight 7 5 : ℤ) * pairsWide 930 oddCrossLitB4P7N5 +
      (gramNodeWeight 7 6 : ℤ) * pairsWide 930 oddCrossLitB4P7N6 +
      (gramNodeWeight 7 7 : ℤ) * pairsWide 930 oddCrossLitB4P7N7 +
      (gramNodeWeight 7 8 : ℤ) * pairsWide 930 oddCrossLitB4P7N8 +
      (gramNodeWeight 7 9 : ℤ) * pairsWide 930 oddCrossLitB4P7N9 +
      (gramNodeWeight 7 10 : ℤ) * pairsWide 930 oddCrossLitB4P7N10 +
      (gramNodeWeight 7 11 : ℤ) * pairsWide 930 oddCrossLitB4P7N11 +
      (gramNodeWeight 7 12 : ℤ) * pairsWide 930 oddCrossLitB4P7N12 +
      (gramNodeWeight 7 13 : ℤ) * pairsWide 930 oddCrossLitB4P7N13 +
      (gramNodeWeight 7 14 : ℤ) * pairsWide 930 oddCrossLitB4P7N14 +
      (gramNodeWeight 7 15 : ℤ) * pairsWide 930 oddCrossLitB4P7N15 +
      (gramNodeWeight 7 16 : ℤ) * pairsWide 930 oddCrossLitB4P7N16 +
      (gramNodeWeight 7 17 : ℤ) * pairsWide 930 oddCrossLitB4P7N17 +
      (gramNodeWeight 7 18 : ℤ) * pairsWide 930 oddCrossLitB4P7N18 +
      (gramNodeWeight 7 19 : ℤ) * pairsWide 930 oddCrossLitB4P7N19 +
      (gramNodeWeight 7 20 : ℤ) * pairsWide 930 oddCrossLitB4P7N20 +
      (gramNodeWeight 7 21 : ℤ) * pairsWide 930 oddCrossLitB4P7N21 +
      (gramNodeWeight 7 22 : ℤ) * pairsWide 930 oddCrossLitB4P7N22 +
      (gramNodeWeight 7 23 : ℤ) * pairsWide 930 oddCrossLitB4P7N23 +
      (gramNodeWeight 7 24 : ℤ) * pairsWide 930 oddCrossLitB4P7N24 +
      (gramNodeWeight 7 25 : ℤ) * pairsWide 930 oddCrossLitB4P7N25 +
      (gramNodeWeight 7 26 : ℤ) * pairsWide 930 oddCrossLitB4P7N26 +
      (gramNodeWeight 7 27 : ℤ) * pairsWide 930 oddCrossLitB4P7N27 +
      (gramNodeWeight 7 28 : ℤ) * pairsWide 930 oddCrossLitB4P7N28 +
      (gramNodeWeight 7 29 : ℤ) * pairsWide 930 oddCrossLitB4P7N29 +
      (gramNodeWeight 7 30 : ℤ) * pairsWide 930 oddCrossLitB4P7N30 +
      (gramNodeWeight 7 31 : ℤ) * pairsWide 930 oddCrossLitB4P7N31 +
      zBias 256 930))

/-- The literal of panel `7` of the block `4` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB4P7 :
    (oddCrossPanelLitB4P7 : ℤ) = oddCrossPanelSum 4 7 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB4P7 : ℤ) =
      (gramNodeWeight 7 0 : ℤ) * pairsWide 930 oddCrossLitB4P7N0 +
      (gramNodeWeight 7 1 : ℤ) * pairsWide 930 oddCrossLitB4P7N1 +
      (gramNodeWeight 7 2 : ℤ) * pairsWide 930 oddCrossLitB4P7N2 +
      (gramNodeWeight 7 3 : ℤ) * pairsWide 930 oddCrossLitB4P7N3 +
      (gramNodeWeight 7 4 : ℤ) * pairsWide 930 oddCrossLitB4P7N4 +
      (gramNodeWeight 7 5 : ℤ) * pairsWide 930 oddCrossLitB4P7N5 +
      (gramNodeWeight 7 6 : ℤ) * pairsWide 930 oddCrossLitB4P7N6 +
      (gramNodeWeight 7 7 : ℤ) * pairsWide 930 oddCrossLitB4P7N7 +
      (gramNodeWeight 7 8 : ℤ) * pairsWide 930 oddCrossLitB4P7N8 +
      (gramNodeWeight 7 9 : ℤ) * pairsWide 930 oddCrossLitB4P7N9 +
      (gramNodeWeight 7 10 : ℤ) * pairsWide 930 oddCrossLitB4P7N10 +
      (gramNodeWeight 7 11 : ℤ) * pairsWide 930 oddCrossLitB4P7N11 +
      (gramNodeWeight 7 12 : ℤ) * pairsWide 930 oddCrossLitB4P7N12 +
      (gramNodeWeight 7 13 : ℤ) * pairsWide 930 oddCrossLitB4P7N13 +
      (gramNodeWeight 7 14 : ℤ) * pairsWide 930 oddCrossLitB4P7N14 +
      (gramNodeWeight 7 15 : ℤ) * pairsWide 930 oddCrossLitB4P7N15 +
      (gramNodeWeight 7 16 : ℤ) * pairsWide 930 oddCrossLitB4P7N16 +
      (gramNodeWeight 7 17 : ℤ) * pairsWide 930 oddCrossLitB4P7N17 +
      (gramNodeWeight 7 18 : ℤ) * pairsWide 930 oddCrossLitB4P7N18 +
      (gramNodeWeight 7 19 : ℤ) * pairsWide 930 oddCrossLitB4P7N19 +
      (gramNodeWeight 7 20 : ℤ) * pairsWide 930 oddCrossLitB4P7N20 +
      (gramNodeWeight 7 21 : ℤ) * pairsWide 930 oddCrossLitB4P7N21 +
      (gramNodeWeight 7 22 : ℤ) * pairsWide 930 oddCrossLitB4P7N22 +
      (gramNodeWeight 7 23 : ℤ) * pairsWide 930 oddCrossLitB4P7N23 +
      (gramNodeWeight 7 24 : ℤ) * pairsWide 930 oddCrossLitB4P7N24 +
      (gramNodeWeight 7 25 : ℤ) * pairsWide 930 oddCrossLitB4P7N25 +
      (gramNodeWeight 7 26 : ℤ) * pairsWide 930 oddCrossLitB4P7N26 +
      (gramNodeWeight 7 27 : ℤ) * pairsWide 930 oddCrossLitB4P7N27 +
      (gramNodeWeight 7 28 : ℤ) * pairsWide 930 oddCrossLitB4P7N28 +
      (gramNodeWeight 7 29 : ℤ) * pairsWide 930 oddCrossLitB4P7N29 +
      (gramNodeWeight 7 30 : ℤ) * pairsWide 930 oddCrossLitB4P7N30 +
      (gramNodeWeight 7 31 : ℤ) * pairsWide 930 oddCrossLitB4P7N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB4P7 : ℤ) =
          (gramNodeWeight 7 0 : ℤ) * pairsWide 930 oddCrossLitB4P7N0 +
          (gramNodeWeight 7 1 : ℤ) * pairsWide 930 oddCrossLitB4P7N1 +
          (gramNodeWeight 7 2 : ℤ) * pairsWide 930 oddCrossLitB4P7N2 +
          (gramNodeWeight 7 3 : ℤ) * pairsWide 930 oddCrossLitB4P7N3 +
          (gramNodeWeight 7 4 : ℤ) * pairsWide 930 oddCrossLitB4P7N4 +
          (gramNodeWeight 7 5 : ℤ) * pairsWide 930 oddCrossLitB4P7N5 +
          (gramNodeWeight 7 6 : ℤ) * pairsWide 930 oddCrossLitB4P7N6 +
          (gramNodeWeight 7 7 : ℤ) * pairsWide 930 oddCrossLitB4P7N7 +
          (gramNodeWeight 7 8 : ℤ) * pairsWide 930 oddCrossLitB4P7N8 +
          (gramNodeWeight 7 9 : ℤ) * pairsWide 930 oddCrossLitB4P7N9 +
          (gramNodeWeight 7 10 : ℤ) * pairsWide 930 oddCrossLitB4P7N10 +
          (gramNodeWeight 7 11 : ℤ) * pairsWide 930 oddCrossLitB4P7N11 +
          (gramNodeWeight 7 12 : ℤ) * pairsWide 930 oddCrossLitB4P7N12 +
          (gramNodeWeight 7 13 : ℤ) * pairsWide 930 oddCrossLitB4P7N13 +
          (gramNodeWeight 7 14 : ℤ) * pairsWide 930 oddCrossLitB4P7N14 +
          (gramNodeWeight 7 15 : ℤ) * pairsWide 930 oddCrossLitB4P7N15 +
          (gramNodeWeight 7 16 : ℤ) * pairsWide 930 oddCrossLitB4P7N16 +
          (gramNodeWeight 7 17 : ℤ) * pairsWide 930 oddCrossLitB4P7N17 +
          (gramNodeWeight 7 18 : ℤ) * pairsWide 930 oddCrossLitB4P7N18 +
          (gramNodeWeight 7 19 : ℤ) * pairsWide 930 oddCrossLitB4P7N19 +
          (gramNodeWeight 7 20 : ℤ) * pairsWide 930 oddCrossLitB4P7N20 +
          (gramNodeWeight 7 21 : ℤ) * pairsWide 930 oddCrossLitB4P7N21 +
          (gramNodeWeight 7 22 : ℤ) * pairsWide 930 oddCrossLitB4P7N22 +
          (gramNodeWeight 7 23 : ℤ) * pairsWide 930 oddCrossLitB4P7N23 +
          (gramNodeWeight 7 24 : ℤ) * pairsWide 930 oddCrossLitB4P7N24 +
          (gramNodeWeight 7 25 : ℤ) * pairsWide 930 oddCrossLitB4P7N25 +
          (gramNodeWeight 7 26 : ℤ) * pairsWide 930 oddCrossLitB4P7N26 +
          (gramNodeWeight 7 27 : ℤ) * pairsWide 930 oddCrossLitB4P7N27 +
          (gramNodeWeight 7 28 : ℤ) * pairsWide 930 oddCrossLitB4P7N28 +
          (gramNodeWeight 7 29 : ℤ) * pairsWide 930 oddCrossLitB4P7N29 +
          (gramNodeWeight 7 30 : ℤ) * pairsWide 930 oddCrossLitB4P7N30 +
          (gramNodeWeight 7 31 : ℤ) * pairsWide 930 oddCrossLitB4P7N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB4P7N0.1, oddCrossB4P7N1.1, oddCrossB4P7N2.1,
    oddCrossB4P7N3.1, oddCrossB4P7N4.1, oddCrossB4P7N5.1,
    oddCrossB4P7N6.1, oddCrossB4P7N7.1, oddCrossB4P7N8.1,
    oddCrossB4P7N9.1, oddCrossB4P7N10.1, oddCrossB4P7N11.1,
    oddCrossB4P7N12.1, oddCrossB4P7N13.1, oddCrossB4P7N14.1,
    oddCrossB4P7N15.1, oddCrossB4P7N16.1, oddCrossB4P7N17.1,
    oddCrossB4P7N18.1, oddCrossB4P7N19.1, oddCrossB4P7N20.1,
    oddCrossB4P7N21.1, oddCrossB4P7N22.1, oddCrossB4P7N23.1,
    oddCrossB4P7N24.1, oddCrossB4P7N25.1, oddCrossB4P7N26.1,
    oddCrossB4P7N27.1, oddCrossB4P7N28.1, oddCrossB4P7N29.1,
    oddCrossB4P7N30.1, oddCrossB4P7N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
