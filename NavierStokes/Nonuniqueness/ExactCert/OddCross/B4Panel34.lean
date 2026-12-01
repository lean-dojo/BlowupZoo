/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P34A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P34B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P34A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P34B

/-!
# The kernel of the cross pairs of the block `4` on panel `34`

## Motivation

What do the `32` nodes of panel `34` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `20` to `24`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB4P34`, `oddCrossAbsB4P34` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB4P34`, `oddCrossPanelB4P34` (one example): the literal is
  `oddCrossPanelSum 4 34` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B4P34A.lean` and `B4P34B.lean`. `B4Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `34` the output of `oddCrossOut 4` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB4P34 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 4 34 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB4P34N0, oddCrossFlagB4P34N1, oddCrossFlagB4P34N2,
    oddCrossFlagB4P34N3, oddCrossFlagB4P34N4, oddCrossFlagB4P34N5,
    oddCrossFlagB4P34N6, oddCrossFlagB4P34N7, oddCrossFlagB4P34N8,
    oddCrossFlagB4P34N9, oddCrossFlagB4P34N10, oddCrossFlagB4P34N11,
    oddCrossFlagB4P34N12, oddCrossFlagB4P34N13, oddCrossFlagB4P34N14,
    oddCrossFlagB4P34N15, oddCrossFlagB4P34N16, oddCrossFlagB4P34N17,
    oddCrossFlagB4P34N18, oddCrossFlagB4P34N19, oddCrossFlagB4P34N20,
    oddCrossFlagB4P34N21, oddCrossFlagB4P34N22, oddCrossFlagB4P34N23,
    oddCrossFlagB4P34N24, oddCrossFlagB4P34N25, oddCrossFlagB4P34N26,
    oddCrossFlagB4P34N27, oddCrossFlagB4P34N28, oddCrossFlagB4P34N29,
    oddCrossFlagB4P34N30, oddCrossFlagB4P34N31]

/-- At all `32` nodes of panel `34` the sums of the coefficients of the table rows of the five
stored fields of the block `4` pass their test. -/
theorem oddCrossAbsB4P34 : ∀ i < 32, oddCrossAbsOk 4 34 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB4P34N0.2, oddCrossB4P34N1.2, oddCrossB4P34N2.2,
    oddCrossB4P34N3.2, oddCrossB4P34N4.2, oddCrossB4P34N5.2,
    oddCrossB4P34N6.2, oddCrossB4P34N7.2, oddCrossB4P34N8.2,
    oddCrossB4P34N9.2, oddCrossB4P34N10.2, oddCrossB4P34N11.2,
    oddCrossB4P34N12.2, oddCrossB4P34N13.2, oddCrossB4P34N14.2,
    oddCrossB4P34N15.2, oddCrossB4P34N16.2, oddCrossB4P34N17.2,
    oddCrossB4P34N18.2, oddCrossB4P34N19.2, oddCrossB4P34N20.2,
    oddCrossB4P34N21.2, oddCrossB4P34N22.2, oddCrossB4P34N23.2,
    oddCrossB4P34N24.2, oddCrossB4P34N25.2, oddCrossB4P34N26.2,
    oddCrossB4P34N27.2, oddCrossB4P34N28.2, oddCrossB4P34N29.2,
    oddCrossB4P34N30.2, oddCrossB4P34N31.2]

/-- The pair rows of the `32` nodes of panel `34` of the block `4` with the node weights, plus
the bias. -/
def oddCrossPanelLitB4P34 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 34 0 : ℤ) * pairsWide 930 oddCrossLitB4P34N0 +
      (gramNodeWeight 34 1 : ℤ) * pairsWide 930 oddCrossLitB4P34N1 +
      (gramNodeWeight 34 2 : ℤ) * pairsWide 930 oddCrossLitB4P34N2 +
      (gramNodeWeight 34 3 : ℤ) * pairsWide 930 oddCrossLitB4P34N3 +
      (gramNodeWeight 34 4 : ℤ) * pairsWide 930 oddCrossLitB4P34N4 +
      (gramNodeWeight 34 5 : ℤ) * pairsWide 930 oddCrossLitB4P34N5 +
      (gramNodeWeight 34 6 : ℤ) * pairsWide 930 oddCrossLitB4P34N6 +
      (gramNodeWeight 34 7 : ℤ) * pairsWide 930 oddCrossLitB4P34N7 +
      (gramNodeWeight 34 8 : ℤ) * pairsWide 930 oddCrossLitB4P34N8 +
      (gramNodeWeight 34 9 : ℤ) * pairsWide 930 oddCrossLitB4P34N9 +
      (gramNodeWeight 34 10 : ℤ) * pairsWide 930 oddCrossLitB4P34N10 +
      (gramNodeWeight 34 11 : ℤ) * pairsWide 930 oddCrossLitB4P34N11 +
      (gramNodeWeight 34 12 : ℤ) * pairsWide 930 oddCrossLitB4P34N12 +
      (gramNodeWeight 34 13 : ℤ) * pairsWide 930 oddCrossLitB4P34N13 +
      (gramNodeWeight 34 14 : ℤ) * pairsWide 930 oddCrossLitB4P34N14 +
      (gramNodeWeight 34 15 : ℤ) * pairsWide 930 oddCrossLitB4P34N15 +
      (gramNodeWeight 34 16 : ℤ) * pairsWide 930 oddCrossLitB4P34N16 +
      (gramNodeWeight 34 17 : ℤ) * pairsWide 930 oddCrossLitB4P34N17 +
      (gramNodeWeight 34 18 : ℤ) * pairsWide 930 oddCrossLitB4P34N18 +
      (gramNodeWeight 34 19 : ℤ) * pairsWide 930 oddCrossLitB4P34N19 +
      (gramNodeWeight 34 20 : ℤ) * pairsWide 930 oddCrossLitB4P34N20 +
      (gramNodeWeight 34 21 : ℤ) * pairsWide 930 oddCrossLitB4P34N21 +
      (gramNodeWeight 34 22 : ℤ) * pairsWide 930 oddCrossLitB4P34N22 +
      (gramNodeWeight 34 23 : ℤ) * pairsWide 930 oddCrossLitB4P34N23 +
      (gramNodeWeight 34 24 : ℤ) * pairsWide 930 oddCrossLitB4P34N24 +
      (gramNodeWeight 34 25 : ℤ) * pairsWide 930 oddCrossLitB4P34N25 +
      (gramNodeWeight 34 26 : ℤ) * pairsWide 930 oddCrossLitB4P34N26 +
      (gramNodeWeight 34 27 : ℤ) * pairsWide 930 oddCrossLitB4P34N27 +
      (gramNodeWeight 34 28 : ℤ) * pairsWide 930 oddCrossLitB4P34N28 +
      (gramNodeWeight 34 29 : ℤ) * pairsWide 930 oddCrossLitB4P34N29 +
      (gramNodeWeight 34 30 : ℤ) * pairsWide 930 oddCrossLitB4P34N30 +
      (gramNodeWeight 34 31 : ℤ) * pairsWide 930 oddCrossLitB4P34N31 +
      zBias 256 930))

/-- The literal of panel `34` of the block `4` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB4P34 :
    (oddCrossPanelLitB4P34 : ℤ) = oddCrossPanelSum 4 34 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB4P34 : ℤ) =
      (gramNodeWeight 34 0 : ℤ) * pairsWide 930 oddCrossLitB4P34N0 +
      (gramNodeWeight 34 1 : ℤ) * pairsWide 930 oddCrossLitB4P34N1 +
      (gramNodeWeight 34 2 : ℤ) * pairsWide 930 oddCrossLitB4P34N2 +
      (gramNodeWeight 34 3 : ℤ) * pairsWide 930 oddCrossLitB4P34N3 +
      (gramNodeWeight 34 4 : ℤ) * pairsWide 930 oddCrossLitB4P34N4 +
      (gramNodeWeight 34 5 : ℤ) * pairsWide 930 oddCrossLitB4P34N5 +
      (gramNodeWeight 34 6 : ℤ) * pairsWide 930 oddCrossLitB4P34N6 +
      (gramNodeWeight 34 7 : ℤ) * pairsWide 930 oddCrossLitB4P34N7 +
      (gramNodeWeight 34 8 : ℤ) * pairsWide 930 oddCrossLitB4P34N8 +
      (gramNodeWeight 34 9 : ℤ) * pairsWide 930 oddCrossLitB4P34N9 +
      (gramNodeWeight 34 10 : ℤ) * pairsWide 930 oddCrossLitB4P34N10 +
      (gramNodeWeight 34 11 : ℤ) * pairsWide 930 oddCrossLitB4P34N11 +
      (gramNodeWeight 34 12 : ℤ) * pairsWide 930 oddCrossLitB4P34N12 +
      (gramNodeWeight 34 13 : ℤ) * pairsWide 930 oddCrossLitB4P34N13 +
      (gramNodeWeight 34 14 : ℤ) * pairsWide 930 oddCrossLitB4P34N14 +
      (gramNodeWeight 34 15 : ℤ) * pairsWide 930 oddCrossLitB4P34N15 +
      (gramNodeWeight 34 16 : ℤ) * pairsWide 930 oddCrossLitB4P34N16 +
      (gramNodeWeight 34 17 : ℤ) * pairsWide 930 oddCrossLitB4P34N17 +
      (gramNodeWeight 34 18 : ℤ) * pairsWide 930 oddCrossLitB4P34N18 +
      (gramNodeWeight 34 19 : ℤ) * pairsWide 930 oddCrossLitB4P34N19 +
      (gramNodeWeight 34 20 : ℤ) * pairsWide 930 oddCrossLitB4P34N20 +
      (gramNodeWeight 34 21 : ℤ) * pairsWide 930 oddCrossLitB4P34N21 +
      (gramNodeWeight 34 22 : ℤ) * pairsWide 930 oddCrossLitB4P34N22 +
      (gramNodeWeight 34 23 : ℤ) * pairsWide 930 oddCrossLitB4P34N23 +
      (gramNodeWeight 34 24 : ℤ) * pairsWide 930 oddCrossLitB4P34N24 +
      (gramNodeWeight 34 25 : ℤ) * pairsWide 930 oddCrossLitB4P34N25 +
      (gramNodeWeight 34 26 : ℤ) * pairsWide 930 oddCrossLitB4P34N26 +
      (gramNodeWeight 34 27 : ℤ) * pairsWide 930 oddCrossLitB4P34N27 +
      (gramNodeWeight 34 28 : ℤ) * pairsWide 930 oddCrossLitB4P34N28 +
      (gramNodeWeight 34 29 : ℤ) * pairsWide 930 oddCrossLitB4P34N29 +
      (gramNodeWeight 34 30 : ℤ) * pairsWide 930 oddCrossLitB4P34N30 +
      (gramNodeWeight 34 31 : ℤ) * pairsWide 930 oddCrossLitB4P34N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB4P34 : ℤ) =
          (gramNodeWeight 34 0 : ℤ) * pairsWide 930 oddCrossLitB4P34N0 +
          (gramNodeWeight 34 1 : ℤ) * pairsWide 930 oddCrossLitB4P34N1 +
          (gramNodeWeight 34 2 : ℤ) * pairsWide 930 oddCrossLitB4P34N2 +
          (gramNodeWeight 34 3 : ℤ) * pairsWide 930 oddCrossLitB4P34N3 +
          (gramNodeWeight 34 4 : ℤ) * pairsWide 930 oddCrossLitB4P34N4 +
          (gramNodeWeight 34 5 : ℤ) * pairsWide 930 oddCrossLitB4P34N5 +
          (gramNodeWeight 34 6 : ℤ) * pairsWide 930 oddCrossLitB4P34N6 +
          (gramNodeWeight 34 7 : ℤ) * pairsWide 930 oddCrossLitB4P34N7 +
          (gramNodeWeight 34 8 : ℤ) * pairsWide 930 oddCrossLitB4P34N8 +
          (gramNodeWeight 34 9 : ℤ) * pairsWide 930 oddCrossLitB4P34N9 +
          (gramNodeWeight 34 10 : ℤ) * pairsWide 930 oddCrossLitB4P34N10 +
          (gramNodeWeight 34 11 : ℤ) * pairsWide 930 oddCrossLitB4P34N11 +
          (gramNodeWeight 34 12 : ℤ) * pairsWide 930 oddCrossLitB4P34N12 +
          (gramNodeWeight 34 13 : ℤ) * pairsWide 930 oddCrossLitB4P34N13 +
          (gramNodeWeight 34 14 : ℤ) * pairsWide 930 oddCrossLitB4P34N14 +
          (gramNodeWeight 34 15 : ℤ) * pairsWide 930 oddCrossLitB4P34N15 +
          (gramNodeWeight 34 16 : ℤ) * pairsWide 930 oddCrossLitB4P34N16 +
          (gramNodeWeight 34 17 : ℤ) * pairsWide 930 oddCrossLitB4P34N17 +
          (gramNodeWeight 34 18 : ℤ) * pairsWide 930 oddCrossLitB4P34N18 +
          (gramNodeWeight 34 19 : ℤ) * pairsWide 930 oddCrossLitB4P34N19 +
          (gramNodeWeight 34 20 : ℤ) * pairsWide 930 oddCrossLitB4P34N20 +
          (gramNodeWeight 34 21 : ℤ) * pairsWide 930 oddCrossLitB4P34N21 +
          (gramNodeWeight 34 22 : ℤ) * pairsWide 930 oddCrossLitB4P34N22 +
          (gramNodeWeight 34 23 : ℤ) * pairsWide 930 oddCrossLitB4P34N23 +
          (gramNodeWeight 34 24 : ℤ) * pairsWide 930 oddCrossLitB4P34N24 +
          (gramNodeWeight 34 25 : ℤ) * pairsWide 930 oddCrossLitB4P34N25 +
          (gramNodeWeight 34 26 : ℤ) * pairsWide 930 oddCrossLitB4P34N26 +
          (gramNodeWeight 34 27 : ℤ) * pairsWide 930 oddCrossLitB4P34N27 +
          (gramNodeWeight 34 28 : ℤ) * pairsWide 930 oddCrossLitB4P34N28 +
          (gramNodeWeight 34 29 : ℤ) * pairsWide 930 oddCrossLitB4P34N29 +
          (gramNodeWeight 34 30 : ℤ) * pairsWide 930 oddCrossLitB4P34N30 +
          (gramNodeWeight 34 31 : ℤ) * pairsWide 930 oddCrossLitB4P34N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB4P34N0.1, oddCrossB4P34N1.1, oddCrossB4P34N2.1,
    oddCrossB4P34N3.1, oddCrossB4P34N4.1, oddCrossB4P34N5.1,
    oddCrossB4P34N6.1, oddCrossB4P34N7.1, oddCrossB4P34N8.1,
    oddCrossB4P34N9.1, oddCrossB4P34N10.1, oddCrossB4P34N11.1,
    oddCrossB4P34N12.1, oddCrossB4P34N13.1, oddCrossB4P34N14.1,
    oddCrossB4P34N15.1, oddCrossB4P34N16.1, oddCrossB4P34N17.1,
    oddCrossB4P34N18.1, oddCrossB4P34N19.1, oddCrossB4P34N20.1,
    oddCrossB4P34N21.1, oddCrossB4P34N22.1, oddCrossB4P34N23.1,
    oddCrossB4P34N24.1, oddCrossB4P34N25.1, oddCrossB4P34N26.1,
    oddCrossB4P34N27.1, oddCrossB4P34N28.1, oddCrossB4P34N29.1,
    oddCrossB4P34N30.1, oddCrossB4P34N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
