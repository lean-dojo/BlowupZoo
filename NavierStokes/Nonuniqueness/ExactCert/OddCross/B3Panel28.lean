/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P28A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P28B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P28A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P28B

/-!
# The kernel of the cross pairs of the block `3` on panel `28`

## Motivation

What do the `32` nodes of panel `28` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `15` to `19`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB3P28`, `oddCrossAbsB3P28` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB3P28`, `oddCrossPanelB3P28` (one example): the literal is
  `oddCrossPanelSum 3 28` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B3P28A.lean` and `B3P28B.lean`. `B3Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `28` the output of `oddCrossOut 3` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB3P28 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 3 28 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB3P28N0, oddCrossFlagB3P28N1, oddCrossFlagB3P28N2,
    oddCrossFlagB3P28N3, oddCrossFlagB3P28N4, oddCrossFlagB3P28N5,
    oddCrossFlagB3P28N6, oddCrossFlagB3P28N7, oddCrossFlagB3P28N8,
    oddCrossFlagB3P28N9, oddCrossFlagB3P28N10, oddCrossFlagB3P28N11,
    oddCrossFlagB3P28N12, oddCrossFlagB3P28N13, oddCrossFlagB3P28N14,
    oddCrossFlagB3P28N15, oddCrossFlagB3P28N16, oddCrossFlagB3P28N17,
    oddCrossFlagB3P28N18, oddCrossFlagB3P28N19, oddCrossFlagB3P28N20,
    oddCrossFlagB3P28N21, oddCrossFlagB3P28N22, oddCrossFlagB3P28N23,
    oddCrossFlagB3P28N24, oddCrossFlagB3P28N25, oddCrossFlagB3P28N26,
    oddCrossFlagB3P28N27, oddCrossFlagB3P28N28, oddCrossFlagB3P28N29,
    oddCrossFlagB3P28N30, oddCrossFlagB3P28N31]

/-- At all `32` nodes of panel `28` the sums of the coefficients of the table rows of the five
stored fields of the block `3` pass their test. -/
theorem oddCrossAbsB3P28 : ∀ i < 32, oddCrossAbsOk 3 28 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB3P28N0.2, oddCrossB3P28N1.2, oddCrossB3P28N2.2,
    oddCrossB3P28N3.2, oddCrossB3P28N4.2, oddCrossB3P28N5.2,
    oddCrossB3P28N6.2, oddCrossB3P28N7.2, oddCrossB3P28N8.2,
    oddCrossB3P28N9.2, oddCrossB3P28N10.2, oddCrossB3P28N11.2,
    oddCrossB3P28N12.2, oddCrossB3P28N13.2, oddCrossB3P28N14.2,
    oddCrossB3P28N15.2, oddCrossB3P28N16.2, oddCrossB3P28N17.2,
    oddCrossB3P28N18.2, oddCrossB3P28N19.2, oddCrossB3P28N20.2,
    oddCrossB3P28N21.2, oddCrossB3P28N22.2, oddCrossB3P28N23.2,
    oddCrossB3P28N24.2, oddCrossB3P28N25.2, oddCrossB3P28N26.2,
    oddCrossB3P28N27.2, oddCrossB3P28N28.2, oddCrossB3P28N29.2,
    oddCrossB3P28N30.2, oddCrossB3P28N31.2]

/-- The pair rows of the `32` nodes of panel `28` of the block `3` with the node weights, plus
the bias. -/
def oddCrossPanelLitB3P28 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 28 0 : ℤ) * pairsWide 930 oddCrossLitB3P28N0 +
      (gramNodeWeight 28 1 : ℤ) * pairsWide 930 oddCrossLitB3P28N1 +
      (gramNodeWeight 28 2 : ℤ) * pairsWide 930 oddCrossLitB3P28N2 +
      (gramNodeWeight 28 3 : ℤ) * pairsWide 930 oddCrossLitB3P28N3 +
      (gramNodeWeight 28 4 : ℤ) * pairsWide 930 oddCrossLitB3P28N4 +
      (gramNodeWeight 28 5 : ℤ) * pairsWide 930 oddCrossLitB3P28N5 +
      (gramNodeWeight 28 6 : ℤ) * pairsWide 930 oddCrossLitB3P28N6 +
      (gramNodeWeight 28 7 : ℤ) * pairsWide 930 oddCrossLitB3P28N7 +
      (gramNodeWeight 28 8 : ℤ) * pairsWide 930 oddCrossLitB3P28N8 +
      (gramNodeWeight 28 9 : ℤ) * pairsWide 930 oddCrossLitB3P28N9 +
      (gramNodeWeight 28 10 : ℤ) * pairsWide 930 oddCrossLitB3P28N10 +
      (gramNodeWeight 28 11 : ℤ) * pairsWide 930 oddCrossLitB3P28N11 +
      (gramNodeWeight 28 12 : ℤ) * pairsWide 930 oddCrossLitB3P28N12 +
      (gramNodeWeight 28 13 : ℤ) * pairsWide 930 oddCrossLitB3P28N13 +
      (gramNodeWeight 28 14 : ℤ) * pairsWide 930 oddCrossLitB3P28N14 +
      (gramNodeWeight 28 15 : ℤ) * pairsWide 930 oddCrossLitB3P28N15 +
      (gramNodeWeight 28 16 : ℤ) * pairsWide 930 oddCrossLitB3P28N16 +
      (gramNodeWeight 28 17 : ℤ) * pairsWide 930 oddCrossLitB3P28N17 +
      (gramNodeWeight 28 18 : ℤ) * pairsWide 930 oddCrossLitB3P28N18 +
      (gramNodeWeight 28 19 : ℤ) * pairsWide 930 oddCrossLitB3P28N19 +
      (gramNodeWeight 28 20 : ℤ) * pairsWide 930 oddCrossLitB3P28N20 +
      (gramNodeWeight 28 21 : ℤ) * pairsWide 930 oddCrossLitB3P28N21 +
      (gramNodeWeight 28 22 : ℤ) * pairsWide 930 oddCrossLitB3P28N22 +
      (gramNodeWeight 28 23 : ℤ) * pairsWide 930 oddCrossLitB3P28N23 +
      (gramNodeWeight 28 24 : ℤ) * pairsWide 930 oddCrossLitB3P28N24 +
      (gramNodeWeight 28 25 : ℤ) * pairsWide 930 oddCrossLitB3P28N25 +
      (gramNodeWeight 28 26 : ℤ) * pairsWide 930 oddCrossLitB3P28N26 +
      (gramNodeWeight 28 27 : ℤ) * pairsWide 930 oddCrossLitB3P28N27 +
      (gramNodeWeight 28 28 : ℤ) * pairsWide 930 oddCrossLitB3P28N28 +
      (gramNodeWeight 28 29 : ℤ) * pairsWide 930 oddCrossLitB3P28N29 +
      (gramNodeWeight 28 30 : ℤ) * pairsWide 930 oddCrossLitB3P28N30 +
      (gramNodeWeight 28 31 : ℤ) * pairsWide 930 oddCrossLitB3P28N31 +
      zBias 256 930))

/-- The literal of panel `28` of the block `3` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB3P28 :
    (oddCrossPanelLitB3P28 : ℤ) = oddCrossPanelSum 3 28 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB3P28 : ℤ) =
      (gramNodeWeight 28 0 : ℤ) * pairsWide 930 oddCrossLitB3P28N0 +
      (gramNodeWeight 28 1 : ℤ) * pairsWide 930 oddCrossLitB3P28N1 +
      (gramNodeWeight 28 2 : ℤ) * pairsWide 930 oddCrossLitB3P28N2 +
      (gramNodeWeight 28 3 : ℤ) * pairsWide 930 oddCrossLitB3P28N3 +
      (gramNodeWeight 28 4 : ℤ) * pairsWide 930 oddCrossLitB3P28N4 +
      (gramNodeWeight 28 5 : ℤ) * pairsWide 930 oddCrossLitB3P28N5 +
      (gramNodeWeight 28 6 : ℤ) * pairsWide 930 oddCrossLitB3P28N6 +
      (gramNodeWeight 28 7 : ℤ) * pairsWide 930 oddCrossLitB3P28N7 +
      (gramNodeWeight 28 8 : ℤ) * pairsWide 930 oddCrossLitB3P28N8 +
      (gramNodeWeight 28 9 : ℤ) * pairsWide 930 oddCrossLitB3P28N9 +
      (gramNodeWeight 28 10 : ℤ) * pairsWide 930 oddCrossLitB3P28N10 +
      (gramNodeWeight 28 11 : ℤ) * pairsWide 930 oddCrossLitB3P28N11 +
      (gramNodeWeight 28 12 : ℤ) * pairsWide 930 oddCrossLitB3P28N12 +
      (gramNodeWeight 28 13 : ℤ) * pairsWide 930 oddCrossLitB3P28N13 +
      (gramNodeWeight 28 14 : ℤ) * pairsWide 930 oddCrossLitB3P28N14 +
      (gramNodeWeight 28 15 : ℤ) * pairsWide 930 oddCrossLitB3P28N15 +
      (gramNodeWeight 28 16 : ℤ) * pairsWide 930 oddCrossLitB3P28N16 +
      (gramNodeWeight 28 17 : ℤ) * pairsWide 930 oddCrossLitB3P28N17 +
      (gramNodeWeight 28 18 : ℤ) * pairsWide 930 oddCrossLitB3P28N18 +
      (gramNodeWeight 28 19 : ℤ) * pairsWide 930 oddCrossLitB3P28N19 +
      (gramNodeWeight 28 20 : ℤ) * pairsWide 930 oddCrossLitB3P28N20 +
      (gramNodeWeight 28 21 : ℤ) * pairsWide 930 oddCrossLitB3P28N21 +
      (gramNodeWeight 28 22 : ℤ) * pairsWide 930 oddCrossLitB3P28N22 +
      (gramNodeWeight 28 23 : ℤ) * pairsWide 930 oddCrossLitB3P28N23 +
      (gramNodeWeight 28 24 : ℤ) * pairsWide 930 oddCrossLitB3P28N24 +
      (gramNodeWeight 28 25 : ℤ) * pairsWide 930 oddCrossLitB3P28N25 +
      (gramNodeWeight 28 26 : ℤ) * pairsWide 930 oddCrossLitB3P28N26 +
      (gramNodeWeight 28 27 : ℤ) * pairsWide 930 oddCrossLitB3P28N27 +
      (gramNodeWeight 28 28 : ℤ) * pairsWide 930 oddCrossLitB3P28N28 +
      (gramNodeWeight 28 29 : ℤ) * pairsWide 930 oddCrossLitB3P28N29 +
      (gramNodeWeight 28 30 : ℤ) * pairsWide 930 oddCrossLitB3P28N30 +
      (gramNodeWeight 28 31 : ℤ) * pairsWide 930 oddCrossLitB3P28N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB3P28 : ℤ) =
          (gramNodeWeight 28 0 : ℤ) * pairsWide 930 oddCrossLitB3P28N0 +
          (gramNodeWeight 28 1 : ℤ) * pairsWide 930 oddCrossLitB3P28N1 +
          (gramNodeWeight 28 2 : ℤ) * pairsWide 930 oddCrossLitB3P28N2 +
          (gramNodeWeight 28 3 : ℤ) * pairsWide 930 oddCrossLitB3P28N3 +
          (gramNodeWeight 28 4 : ℤ) * pairsWide 930 oddCrossLitB3P28N4 +
          (gramNodeWeight 28 5 : ℤ) * pairsWide 930 oddCrossLitB3P28N5 +
          (gramNodeWeight 28 6 : ℤ) * pairsWide 930 oddCrossLitB3P28N6 +
          (gramNodeWeight 28 7 : ℤ) * pairsWide 930 oddCrossLitB3P28N7 +
          (gramNodeWeight 28 8 : ℤ) * pairsWide 930 oddCrossLitB3P28N8 +
          (gramNodeWeight 28 9 : ℤ) * pairsWide 930 oddCrossLitB3P28N9 +
          (gramNodeWeight 28 10 : ℤ) * pairsWide 930 oddCrossLitB3P28N10 +
          (gramNodeWeight 28 11 : ℤ) * pairsWide 930 oddCrossLitB3P28N11 +
          (gramNodeWeight 28 12 : ℤ) * pairsWide 930 oddCrossLitB3P28N12 +
          (gramNodeWeight 28 13 : ℤ) * pairsWide 930 oddCrossLitB3P28N13 +
          (gramNodeWeight 28 14 : ℤ) * pairsWide 930 oddCrossLitB3P28N14 +
          (gramNodeWeight 28 15 : ℤ) * pairsWide 930 oddCrossLitB3P28N15 +
          (gramNodeWeight 28 16 : ℤ) * pairsWide 930 oddCrossLitB3P28N16 +
          (gramNodeWeight 28 17 : ℤ) * pairsWide 930 oddCrossLitB3P28N17 +
          (gramNodeWeight 28 18 : ℤ) * pairsWide 930 oddCrossLitB3P28N18 +
          (gramNodeWeight 28 19 : ℤ) * pairsWide 930 oddCrossLitB3P28N19 +
          (gramNodeWeight 28 20 : ℤ) * pairsWide 930 oddCrossLitB3P28N20 +
          (gramNodeWeight 28 21 : ℤ) * pairsWide 930 oddCrossLitB3P28N21 +
          (gramNodeWeight 28 22 : ℤ) * pairsWide 930 oddCrossLitB3P28N22 +
          (gramNodeWeight 28 23 : ℤ) * pairsWide 930 oddCrossLitB3P28N23 +
          (gramNodeWeight 28 24 : ℤ) * pairsWide 930 oddCrossLitB3P28N24 +
          (gramNodeWeight 28 25 : ℤ) * pairsWide 930 oddCrossLitB3P28N25 +
          (gramNodeWeight 28 26 : ℤ) * pairsWide 930 oddCrossLitB3P28N26 +
          (gramNodeWeight 28 27 : ℤ) * pairsWide 930 oddCrossLitB3P28N27 +
          (gramNodeWeight 28 28 : ℤ) * pairsWide 930 oddCrossLitB3P28N28 +
          (gramNodeWeight 28 29 : ℤ) * pairsWide 930 oddCrossLitB3P28N29 +
          (gramNodeWeight 28 30 : ℤ) * pairsWide 930 oddCrossLitB3P28N30 +
          (gramNodeWeight 28 31 : ℤ) * pairsWide 930 oddCrossLitB3P28N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB3P28N0.1, oddCrossB3P28N1.1, oddCrossB3P28N2.1,
    oddCrossB3P28N3.1, oddCrossB3P28N4.1, oddCrossB3P28N5.1,
    oddCrossB3P28N6.1, oddCrossB3P28N7.1, oddCrossB3P28N8.1,
    oddCrossB3P28N9.1, oddCrossB3P28N10.1, oddCrossB3P28N11.1,
    oddCrossB3P28N12.1, oddCrossB3P28N13.1, oddCrossB3P28N14.1,
    oddCrossB3P28N15.1, oddCrossB3P28N16.1, oddCrossB3P28N17.1,
    oddCrossB3P28N18.1, oddCrossB3P28N19.1, oddCrossB3P28N20.1,
    oddCrossB3P28N21.1, oddCrossB3P28N22.1, oddCrossB3P28N23.1,
    oddCrossB3P28N24.1, oddCrossB3P28N25.1, oddCrossB3P28N26.1,
    oddCrossB3P28N27.1, oddCrossB3P28N28.1, oddCrossB3P28N29.1,
    oddCrossB3P28N30.1, oddCrossB3P28N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
