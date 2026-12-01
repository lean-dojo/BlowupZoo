/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P37A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P37B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P37A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P37B

/-!
# The kernel of the cross pairs of the block `3` on panel `37`

## Motivation

What do the `32` nodes of panel `37` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `15` to `19`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB3P37`, `oddCrossAbsB3P37` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB3P37`, `oddCrossPanelB3P37` (one example): the literal is
  `oddCrossPanelSum 3 37` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B3P37A.lean` and `B3P37B.lean`. `B3Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `37` the output of `oddCrossOut 3` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB3P37 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 3 37 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB3P37N0, oddCrossFlagB3P37N1, oddCrossFlagB3P37N2,
    oddCrossFlagB3P37N3, oddCrossFlagB3P37N4, oddCrossFlagB3P37N5,
    oddCrossFlagB3P37N6, oddCrossFlagB3P37N7, oddCrossFlagB3P37N8,
    oddCrossFlagB3P37N9, oddCrossFlagB3P37N10, oddCrossFlagB3P37N11,
    oddCrossFlagB3P37N12, oddCrossFlagB3P37N13, oddCrossFlagB3P37N14,
    oddCrossFlagB3P37N15, oddCrossFlagB3P37N16, oddCrossFlagB3P37N17,
    oddCrossFlagB3P37N18, oddCrossFlagB3P37N19, oddCrossFlagB3P37N20,
    oddCrossFlagB3P37N21, oddCrossFlagB3P37N22, oddCrossFlagB3P37N23,
    oddCrossFlagB3P37N24, oddCrossFlagB3P37N25, oddCrossFlagB3P37N26,
    oddCrossFlagB3P37N27, oddCrossFlagB3P37N28, oddCrossFlagB3P37N29,
    oddCrossFlagB3P37N30, oddCrossFlagB3P37N31]

/-- At all `32` nodes of panel `37` the sums of the coefficients of the table rows of the five
stored fields of the block `3` pass their test. -/
theorem oddCrossAbsB3P37 : ∀ i < 32, oddCrossAbsOk 3 37 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB3P37N0.2, oddCrossB3P37N1.2, oddCrossB3P37N2.2,
    oddCrossB3P37N3.2, oddCrossB3P37N4.2, oddCrossB3P37N5.2,
    oddCrossB3P37N6.2, oddCrossB3P37N7.2, oddCrossB3P37N8.2,
    oddCrossB3P37N9.2, oddCrossB3P37N10.2, oddCrossB3P37N11.2,
    oddCrossB3P37N12.2, oddCrossB3P37N13.2, oddCrossB3P37N14.2,
    oddCrossB3P37N15.2, oddCrossB3P37N16.2, oddCrossB3P37N17.2,
    oddCrossB3P37N18.2, oddCrossB3P37N19.2, oddCrossB3P37N20.2,
    oddCrossB3P37N21.2, oddCrossB3P37N22.2, oddCrossB3P37N23.2,
    oddCrossB3P37N24.2, oddCrossB3P37N25.2, oddCrossB3P37N26.2,
    oddCrossB3P37N27.2, oddCrossB3P37N28.2, oddCrossB3P37N29.2,
    oddCrossB3P37N30.2, oddCrossB3P37N31.2]

/-- The pair rows of the `32` nodes of panel `37` of the block `3` with the node weights, plus
the bias. -/
def oddCrossPanelLitB3P37 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 37 0 : ℤ) * pairsWide 930 oddCrossLitB3P37N0 +
      (gramNodeWeight 37 1 : ℤ) * pairsWide 930 oddCrossLitB3P37N1 +
      (gramNodeWeight 37 2 : ℤ) * pairsWide 930 oddCrossLitB3P37N2 +
      (gramNodeWeight 37 3 : ℤ) * pairsWide 930 oddCrossLitB3P37N3 +
      (gramNodeWeight 37 4 : ℤ) * pairsWide 930 oddCrossLitB3P37N4 +
      (gramNodeWeight 37 5 : ℤ) * pairsWide 930 oddCrossLitB3P37N5 +
      (gramNodeWeight 37 6 : ℤ) * pairsWide 930 oddCrossLitB3P37N6 +
      (gramNodeWeight 37 7 : ℤ) * pairsWide 930 oddCrossLitB3P37N7 +
      (gramNodeWeight 37 8 : ℤ) * pairsWide 930 oddCrossLitB3P37N8 +
      (gramNodeWeight 37 9 : ℤ) * pairsWide 930 oddCrossLitB3P37N9 +
      (gramNodeWeight 37 10 : ℤ) * pairsWide 930 oddCrossLitB3P37N10 +
      (gramNodeWeight 37 11 : ℤ) * pairsWide 930 oddCrossLitB3P37N11 +
      (gramNodeWeight 37 12 : ℤ) * pairsWide 930 oddCrossLitB3P37N12 +
      (gramNodeWeight 37 13 : ℤ) * pairsWide 930 oddCrossLitB3P37N13 +
      (gramNodeWeight 37 14 : ℤ) * pairsWide 930 oddCrossLitB3P37N14 +
      (gramNodeWeight 37 15 : ℤ) * pairsWide 930 oddCrossLitB3P37N15 +
      (gramNodeWeight 37 16 : ℤ) * pairsWide 930 oddCrossLitB3P37N16 +
      (gramNodeWeight 37 17 : ℤ) * pairsWide 930 oddCrossLitB3P37N17 +
      (gramNodeWeight 37 18 : ℤ) * pairsWide 930 oddCrossLitB3P37N18 +
      (gramNodeWeight 37 19 : ℤ) * pairsWide 930 oddCrossLitB3P37N19 +
      (gramNodeWeight 37 20 : ℤ) * pairsWide 930 oddCrossLitB3P37N20 +
      (gramNodeWeight 37 21 : ℤ) * pairsWide 930 oddCrossLitB3P37N21 +
      (gramNodeWeight 37 22 : ℤ) * pairsWide 930 oddCrossLitB3P37N22 +
      (gramNodeWeight 37 23 : ℤ) * pairsWide 930 oddCrossLitB3P37N23 +
      (gramNodeWeight 37 24 : ℤ) * pairsWide 930 oddCrossLitB3P37N24 +
      (gramNodeWeight 37 25 : ℤ) * pairsWide 930 oddCrossLitB3P37N25 +
      (gramNodeWeight 37 26 : ℤ) * pairsWide 930 oddCrossLitB3P37N26 +
      (gramNodeWeight 37 27 : ℤ) * pairsWide 930 oddCrossLitB3P37N27 +
      (gramNodeWeight 37 28 : ℤ) * pairsWide 930 oddCrossLitB3P37N28 +
      (gramNodeWeight 37 29 : ℤ) * pairsWide 930 oddCrossLitB3P37N29 +
      (gramNodeWeight 37 30 : ℤ) * pairsWide 930 oddCrossLitB3P37N30 +
      (gramNodeWeight 37 31 : ℤ) * pairsWide 930 oddCrossLitB3P37N31 +
      zBias 256 930))

/-- The literal of panel `37` of the block `3` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB3P37 :
    (oddCrossPanelLitB3P37 : ℤ) = oddCrossPanelSum 3 37 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB3P37 : ℤ) =
      (gramNodeWeight 37 0 : ℤ) * pairsWide 930 oddCrossLitB3P37N0 +
      (gramNodeWeight 37 1 : ℤ) * pairsWide 930 oddCrossLitB3P37N1 +
      (gramNodeWeight 37 2 : ℤ) * pairsWide 930 oddCrossLitB3P37N2 +
      (gramNodeWeight 37 3 : ℤ) * pairsWide 930 oddCrossLitB3P37N3 +
      (gramNodeWeight 37 4 : ℤ) * pairsWide 930 oddCrossLitB3P37N4 +
      (gramNodeWeight 37 5 : ℤ) * pairsWide 930 oddCrossLitB3P37N5 +
      (gramNodeWeight 37 6 : ℤ) * pairsWide 930 oddCrossLitB3P37N6 +
      (gramNodeWeight 37 7 : ℤ) * pairsWide 930 oddCrossLitB3P37N7 +
      (gramNodeWeight 37 8 : ℤ) * pairsWide 930 oddCrossLitB3P37N8 +
      (gramNodeWeight 37 9 : ℤ) * pairsWide 930 oddCrossLitB3P37N9 +
      (gramNodeWeight 37 10 : ℤ) * pairsWide 930 oddCrossLitB3P37N10 +
      (gramNodeWeight 37 11 : ℤ) * pairsWide 930 oddCrossLitB3P37N11 +
      (gramNodeWeight 37 12 : ℤ) * pairsWide 930 oddCrossLitB3P37N12 +
      (gramNodeWeight 37 13 : ℤ) * pairsWide 930 oddCrossLitB3P37N13 +
      (gramNodeWeight 37 14 : ℤ) * pairsWide 930 oddCrossLitB3P37N14 +
      (gramNodeWeight 37 15 : ℤ) * pairsWide 930 oddCrossLitB3P37N15 +
      (gramNodeWeight 37 16 : ℤ) * pairsWide 930 oddCrossLitB3P37N16 +
      (gramNodeWeight 37 17 : ℤ) * pairsWide 930 oddCrossLitB3P37N17 +
      (gramNodeWeight 37 18 : ℤ) * pairsWide 930 oddCrossLitB3P37N18 +
      (gramNodeWeight 37 19 : ℤ) * pairsWide 930 oddCrossLitB3P37N19 +
      (gramNodeWeight 37 20 : ℤ) * pairsWide 930 oddCrossLitB3P37N20 +
      (gramNodeWeight 37 21 : ℤ) * pairsWide 930 oddCrossLitB3P37N21 +
      (gramNodeWeight 37 22 : ℤ) * pairsWide 930 oddCrossLitB3P37N22 +
      (gramNodeWeight 37 23 : ℤ) * pairsWide 930 oddCrossLitB3P37N23 +
      (gramNodeWeight 37 24 : ℤ) * pairsWide 930 oddCrossLitB3P37N24 +
      (gramNodeWeight 37 25 : ℤ) * pairsWide 930 oddCrossLitB3P37N25 +
      (gramNodeWeight 37 26 : ℤ) * pairsWide 930 oddCrossLitB3P37N26 +
      (gramNodeWeight 37 27 : ℤ) * pairsWide 930 oddCrossLitB3P37N27 +
      (gramNodeWeight 37 28 : ℤ) * pairsWide 930 oddCrossLitB3P37N28 +
      (gramNodeWeight 37 29 : ℤ) * pairsWide 930 oddCrossLitB3P37N29 +
      (gramNodeWeight 37 30 : ℤ) * pairsWide 930 oddCrossLitB3P37N30 +
      (gramNodeWeight 37 31 : ℤ) * pairsWide 930 oddCrossLitB3P37N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB3P37 : ℤ) =
          (gramNodeWeight 37 0 : ℤ) * pairsWide 930 oddCrossLitB3P37N0 +
          (gramNodeWeight 37 1 : ℤ) * pairsWide 930 oddCrossLitB3P37N1 +
          (gramNodeWeight 37 2 : ℤ) * pairsWide 930 oddCrossLitB3P37N2 +
          (gramNodeWeight 37 3 : ℤ) * pairsWide 930 oddCrossLitB3P37N3 +
          (gramNodeWeight 37 4 : ℤ) * pairsWide 930 oddCrossLitB3P37N4 +
          (gramNodeWeight 37 5 : ℤ) * pairsWide 930 oddCrossLitB3P37N5 +
          (gramNodeWeight 37 6 : ℤ) * pairsWide 930 oddCrossLitB3P37N6 +
          (gramNodeWeight 37 7 : ℤ) * pairsWide 930 oddCrossLitB3P37N7 +
          (gramNodeWeight 37 8 : ℤ) * pairsWide 930 oddCrossLitB3P37N8 +
          (gramNodeWeight 37 9 : ℤ) * pairsWide 930 oddCrossLitB3P37N9 +
          (gramNodeWeight 37 10 : ℤ) * pairsWide 930 oddCrossLitB3P37N10 +
          (gramNodeWeight 37 11 : ℤ) * pairsWide 930 oddCrossLitB3P37N11 +
          (gramNodeWeight 37 12 : ℤ) * pairsWide 930 oddCrossLitB3P37N12 +
          (gramNodeWeight 37 13 : ℤ) * pairsWide 930 oddCrossLitB3P37N13 +
          (gramNodeWeight 37 14 : ℤ) * pairsWide 930 oddCrossLitB3P37N14 +
          (gramNodeWeight 37 15 : ℤ) * pairsWide 930 oddCrossLitB3P37N15 +
          (gramNodeWeight 37 16 : ℤ) * pairsWide 930 oddCrossLitB3P37N16 +
          (gramNodeWeight 37 17 : ℤ) * pairsWide 930 oddCrossLitB3P37N17 +
          (gramNodeWeight 37 18 : ℤ) * pairsWide 930 oddCrossLitB3P37N18 +
          (gramNodeWeight 37 19 : ℤ) * pairsWide 930 oddCrossLitB3P37N19 +
          (gramNodeWeight 37 20 : ℤ) * pairsWide 930 oddCrossLitB3P37N20 +
          (gramNodeWeight 37 21 : ℤ) * pairsWide 930 oddCrossLitB3P37N21 +
          (gramNodeWeight 37 22 : ℤ) * pairsWide 930 oddCrossLitB3P37N22 +
          (gramNodeWeight 37 23 : ℤ) * pairsWide 930 oddCrossLitB3P37N23 +
          (gramNodeWeight 37 24 : ℤ) * pairsWide 930 oddCrossLitB3P37N24 +
          (gramNodeWeight 37 25 : ℤ) * pairsWide 930 oddCrossLitB3P37N25 +
          (gramNodeWeight 37 26 : ℤ) * pairsWide 930 oddCrossLitB3P37N26 +
          (gramNodeWeight 37 27 : ℤ) * pairsWide 930 oddCrossLitB3P37N27 +
          (gramNodeWeight 37 28 : ℤ) * pairsWide 930 oddCrossLitB3P37N28 +
          (gramNodeWeight 37 29 : ℤ) * pairsWide 930 oddCrossLitB3P37N29 +
          (gramNodeWeight 37 30 : ℤ) * pairsWide 930 oddCrossLitB3P37N30 +
          (gramNodeWeight 37 31 : ℤ) * pairsWide 930 oddCrossLitB3P37N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB3P37N0.1, oddCrossB3P37N1.1, oddCrossB3P37N2.1,
    oddCrossB3P37N3.1, oddCrossB3P37N4.1, oddCrossB3P37N5.1,
    oddCrossB3P37N6.1, oddCrossB3P37N7.1, oddCrossB3P37N8.1,
    oddCrossB3P37N9.1, oddCrossB3P37N10.1, oddCrossB3P37N11.1,
    oddCrossB3P37N12.1, oddCrossB3P37N13.1, oddCrossB3P37N14.1,
    oddCrossB3P37N15.1, oddCrossB3P37N16.1, oddCrossB3P37N17.1,
    oddCrossB3P37N18.1, oddCrossB3P37N19.1, oddCrossB3P37N20.1,
    oddCrossB3P37N21.1, oddCrossB3P37N22.1, oddCrossB3P37N23.1,
    oddCrossB3P37N24.1, oddCrossB3P37N25.1, oddCrossB3P37N26.1,
    oddCrossB3P37N27.1, oddCrossB3P37N28.1, oddCrossB3P37N29.1,
    oddCrossB3P37N30.1, oddCrossB3P37N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
