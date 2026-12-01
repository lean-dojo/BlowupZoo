/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P29A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P29B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P29A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P29B

/-!
# The kernel of the cross pairs of the block `3` on panel `29`

## Motivation

What do the `32` nodes of panel `29` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `15` to `19`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB3P29`, `oddCrossAbsB3P29` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB3P29`, `oddCrossPanelB3P29` (one example): the literal is
  `oddCrossPanelSum 3 29` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B3P29A.lean` and `B3P29B.lean`. `B3Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `29` the output of `oddCrossOut 3` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB3P29 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 3 29 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB3P29N0, oddCrossFlagB3P29N1, oddCrossFlagB3P29N2,
    oddCrossFlagB3P29N3, oddCrossFlagB3P29N4, oddCrossFlagB3P29N5,
    oddCrossFlagB3P29N6, oddCrossFlagB3P29N7, oddCrossFlagB3P29N8,
    oddCrossFlagB3P29N9, oddCrossFlagB3P29N10, oddCrossFlagB3P29N11,
    oddCrossFlagB3P29N12, oddCrossFlagB3P29N13, oddCrossFlagB3P29N14,
    oddCrossFlagB3P29N15, oddCrossFlagB3P29N16, oddCrossFlagB3P29N17,
    oddCrossFlagB3P29N18, oddCrossFlagB3P29N19, oddCrossFlagB3P29N20,
    oddCrossFlagB3P29N21, oddCrossFlagB3P29N22, oddCrossFlagB3P29N23,
    oddCrossFlagB3P29N24, oddCrossFlagB3P29N25, oddCrossFlagB3P29N26,
    oddCrossFlagB3P29N27, oddCrossFlagB3P29N28, oddCrossFlagB3P29N29,
    oddCrossFlagB3P29N30, oddCrossFlagB3P29N31]

/-- At all `32` nodes of panel `29` the sums of the coefficients of the table rows of the five
stored fields of the block `3` pass their test. -/
theorem oddCrossAbsB3P29 : ∀ i < 32, oddCrossAbsOk 3 29 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB3P29N0.2, oddCrossB3P29N1.2, oddCrossB3P29N2.2,
    oddCrossB3P29N3.2, oddCrossB3P29N4.2, oddCrossB3P29N5.2,
    oddCrossB3P29N6.2, oddCrossB3P29N7.2, oddCrossB3P29N8.2,
    oddCrossB3P29N9.2, oddCrossB3P29N10.2, oddCrossB3P29N11.2,
    oddCrossB3P29N12.2, oddCrossB3P29N13.2, oddCrossB3P29N14.2,
    oddCrossB3P29N15.2, oddCrossB3P29N16.2, oddCrossB3P29N17.2,
    oddCrossB3P29N18.2, oddCrossB3P29N19.2, oddCrossB3P29N20.2,
    oddCrossB3P29N21.2, oddCrossB3P29N22.2, oddCrossB3P29N23.2,
    oddCrossB3P29N24.2, oddCrossB3P29N25.2, oddCrossB3P29N26.2,
    oddCrossB3P29N27.2, oddCrossB3P29N28.2, oddCrossB3P29N29.2,
    oddCrossB3P29N30.2, oddCrossB3P29N31.2]

/-- The pair rows of the `32` nodes of panel `29` of the block `3` with the node weights, plus
the bias. -/
def oddCrossPanelLitB3P29 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 29 0 : ℤ) * pairsWide 930 oddCrossLitB3P29N0 +
      (gramNodeWeight 29 1 : ℤ) * pairsWide 930 oddCrossLitB3P29N1 +
      (gramNodeWeight 29 2 : ℤ) * pairsWide 930 oddCrossLitB3P29N2 +
      (gramNodeWeight 29 3 : ℤ) * pairsWide 930 oddCrossLitB3P29N3 +
      (gramNodeWeight 29 4 : ℤ) * pairsWide 930 oddCrossLitB3P29N4 +
      (gramNodeWeight 29 5 : ℤ) * pairsWide 930 oddCrossLitB3P29N5 +
      (gramNodeWeight 29 6 : ℤ) * pairsWide 930 oddCrossLitB3P29N6 +
      (gramNodeWeight 29 7 : ℤ) * pairsWide 930 oddCrossLitB3P29N7 +
      (gramNodeWeight 29 8 : ℤ) * pairsWide 930 oddCrossLitB3P29N8 +
      (gramNodeWeight 29 9 : ℤ) * pairsWide 930 oddCrossLitB3P29N9 +
      (gramNodeWeight 29 10 : ℤ) * pairsWide 930 oddCrossLitB3P29N10 +
      (gramNodeWeight 29 11 : ℤ) * pairsWide 930 oddCrossLitB3P29N11 +
      (gramNodeWeight 29 12 : ℤ) * pairsWide 930 oddCrossLitB3P29N12 +
      (gramNodeWeight 29 13 : ℤ) * pairsWide 930 oddCrossLitB3P29N13 +
      (gramNodeWeight 29 14 : ℤ) * pairsWide 930 oddCrossLitB3P29N14 +
      (gramNodeWeight 29 15 : ℤ) * pairsWide 930 oddCrossLitB3P29N15 +
      (gramNodeWeight 29 16 : ℤ) * pairsWide 930 oddCrossLitB3P29N16 +
      (gramNodeWeight 29 17 : ℤ) * pairsWide 930 oddCrossLitB3P29N17 +
      (gramNodeWeight 29 18 : ℤ) * pairsWide 930 oddCrossLitB3P29N18 +
      (gramNodeWeight 29 19 : ℤ) * pairsWide 930 oddCrossLitB3P29N19 +
      (gramNodeWeight 29 20 : ℤ) * pairsWide 930 oddCrossLitB3P29N20 +
      (gramNodeWeight 29 21 : ℤ) * pairsWide 930 oddCrossLitB3P29N21 +
      (gramNodeWeight 29 22 : ℤ) * pairsWide 930 oddCrossLitB3P29N22 +
      (gramNodeWeight 29 23 : ℤ) * pairsWide 930 oddCrossLitB3P29N23 +
      (gramNodeWeight 29 24 : ℤ) * pairsWide 930 oddCrossLitB3P29N24 +
      (gramNodeWeight 29 25 : ℤ) * pairsWide 930 oddCrossLitB3P29N25 +
      (gramNodeWeight 29 26 : ℤ) * pairsWide 930 oddCrossLitB3P29N26 +
      (gramNodeWeight 29 27 : ℤ) * pairsWide 930 oddCrossLitB3P29N27 +
      (gramNodeWeight 29 28 : ℤ) * pairsWide 930 oddCrossLitB3P29N28 +
      (gramNodeWeight 29 29 : ℤ) * pairsWide 930 oddCrossLitB3P29N29 +
      (gramNodeWeight 29 30 : ℤ) * pairsWide 930 oddCrossLitB3P29N30 +
      (gramNodeWeight 29 31 : ℤ) * pairsWide 930 oddCrossLitB3P29N31 +
      zBias 256 930))

/-- The literal of panel `29` of the block `3` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB3P29 :
    (oddCrossPanelLitB3P29 : ℤ) = oddCrossPanelSum 3 29 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB3P29 : ℤ) =
      (gramNodeWeight 29 0 : ℤ) * pairsWide 930 oddCrossLitB3P29N0 +
      (gramNodeWeight 29 1 : ℤ) * pairsWide 930 oddCrossLitB3P29N1 +
      (gramNodeWeight 29 2 : ℤ) * pairsWide 930 oddCrossLitB3P29N2 +
      (gramNodeWeight 29 3 : ℤ) * pairsWide 930 oddCrossLitB3P29N3 +
      (gramNodeWeight 29 4 : ℤ) * pairsWide 930 oddCrossLitB3P29N4 +
      (gramNodeWeight 29 5 : ℤ) * pairsWide 930 oddCrossLitB3P29N5 +
      (gramNodeWeight 29 6 : ℤ) * pairsWide 930 oddCrossLitB3P29N6 +
      (gramNodeWeight 29 7 : ℤ) * pairsWide 930 oddCrossLitB3P29N7 +
      (gramNodeWeight 29 8 : ℤ) * pairsWide 930 oddCrossLitB3P29N8 +
      (gramNodeWeight 29 9 : ℤ) * pairsWide 930 oddCrossLitB3P29N9 +
      (gramNodeWeight 29 10 : ℤ) * pairsWide 930 oddCrossLitB3P29N10 +
      (gramNodeWeight 29 11 : ℤ) * pairsWide 930 oddCrossLitB3P29N11 +
      (gramNodeWeight 29 12 : ℤ) * pairsWide 930 oddCrossLitB3P29N12 +
      (gramNodeWeight 29 13 : ℤ) * pairsWide 930 oddCrossLitB3P29N13 +
      (gramNodeWeight 29 14 : ℤ) * pairsWide 930 oddCrossLitB3P29N14 +
      (gramNodeWeight 29 15 : ℤ) * pairsWide 930 oddCrossLitB3P29N15 +
      (gramNodeWeight 29 16 : ℤ) * pairsWide 930 oddCrossLitB3P29N16 +
      (gramNodeWeight 29 17 : ℤ) * pairsWide 930 oddCrossLitB3P29N17 +
      (gramNodeWeight 29 18 : ℤ) * pairsWide 930 oddCrossLitB3P29N18 +
      (gramNodeWeight 29 19 : ℤ) * pairsWide 930 oddCrossLitB3P29N19 +
      (gramNodeWeight 29 20 : ℤ) * pairsWide 930 oddCrossLitB3P29N20 +
      (gramNodeWeight 29 21 : ℤ) * pairsWide 930 oddCrossLitB3P29N21 +
      (gramNodeWeight 29 22 : ℤ) * pairsWide 930 oddCrossLitB3P29N22 +
      (gramNodeWeight 29 23 : ℤ) * pairsWide 930 oddCrossLitB3P29N23 +
      (gramNodeWeight 29 24 : ℤ) * pairsWide 930 oddCrossLitB3P29N24 +
      (gramNodeWeight 29 25 : ℤ) * pairsWide 930 oddCrossLitB3P29N25 +
      (gramNodeWeight 29 26 : ℤ) * pairsWide 930 oddCrossLitB3P29N26 +
      (gramNodeWeight 29 27 : ℤ) * pairsWide 930 oddCrossLitB3P29N27 +
      (gramNodeWeight 29 28 : ℤ) * pairsWide 930 oddCrossLitB3P29N28 +
      (gramNodeWeight 29 29 : ℤ) * pairsWide 930 oddCrossLitB3P29N29 +
      (gramNodeWeight 29 30 : ℤ) * pairsWide 930 oddCrossLitB3P29N30 +
      (gramNodeWeight 29 31 : ℤ) * pairsWide 930 oddCrossLitB3P29N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB3P29 : ℤ) =
          (gramNodeWeight 29 0 : ℤ) * pairsWide 930 oddCrossLitB3P29N0 +
          (gramNodeWeight 29 1 : ℤ) * pairsWide 930 oddCrossLitB3P29N1 +
          (gramNodeWeight 29 2 : ℤ) * pairsWide 930 oddCrossLitB3P29N2 +
          (gramNodeWeight 29 3 : ℤ) * pairsWide 930 oddCrossLitB3P29N3 +
          (gramNodeWeight 29 4 : ℤ) * pairsWide 930 oddCrossLitB3P29N4 +
          (gramNodeWeight 29 5 : ℤ) * pairsWide 930 oddCrossLitB3P29N5 +
          (gramNodeWeight 29 6 : ℤ) * pairsWide 930 oddCrossLitB3P29N6 +
          (gramNodeWeight 29 7 : ℤ) * pairsWide 930 oddCrossLitB3P29N7 +
          (gramNodeWeight 29 8 : ℤ) * pairsWide 930 oddCrossLitB3P29N8 +
          (gramNodeWeight 29 9 : ℤ) * pairsWide 930 oddCrossLitB3P29N9 +
          (gramNodeWeight 29 10 : ℤ) * pairsWide 930 oddCrossLitB3P29N10 +
          (gramNodeWeight 29 11 : ℤ) * pairsWide 930 oddCrossLitB3P29N11 +
          (gramNodeWeight 29 12 : ℤ) * pairsWide 930 oddCrossLitB3P29N12 +
          (gramNodeWeight 29 13 : ℤ) * pairsWide 930 oddCrossLitB3P29N13 +
          (gramNodeWeight 29 14 : ℤ) * pairsWide 930 oddCrossLitB3P29N14 +
          (gramNodeWeight 29 15 : ℤ) * pairsWide 930 oddCrossLitB3P29N15 +
          (gramNodeWeight 29 16 : ℤ) * pairsWide 930 oddCrossLitB3P29N16 +
          (gramNodeWeight 29 17 : ℤ) * pairsWide 930 oddCrossLitB3P29N17 +
          (gramNodeWeight 29 18 : ℤ) * pairsWide 930 oddCrossLitB3P29N18 +
          (gramNodeWeight 29 19 : ℤ) * pairsWide 930 oddCrossLitB3P29N19 +
          (gramNodeWeight 29 20 : ℤ) * pairsWide 930 oddCrossLitB3P29N20 +
          (gramNodeWeight 29 21 : ℤ) * pairsWide 930 oddCrossLitB3P29N21 +
          (gramNodeWeight 29 22 : ℤ) * pairsWide 930 oddCrossLitB3P29N22 +
          (gramNodeWeight 29 23 : ℤ) * pairsWide 930 oddCrossLitB3P29N23 +
          (gramNodeWeight 29 24 : ℤ) * pairsWide 930 oddCrossLitB3P29N24 +
          (gramNodeWeight 29 25 : ℤ) * pairsWide 930 oddCrossLitB3P29N25 +
          (gramNodeWeight 29 26 : ℤ) * pairsWide 930 oddCrossLitB3P29N26 +
          (gramNodeWeight 29 27 : ℤ) * pairsWide 930 oddCrossLitB3P29N27 +
          (gramNodeWeight 29 28 : ℤ) * pairsWide 930 oddCrossLitB3P29N28 +
          (gramNodeWeight 29 29 : ℤ) * pairsWide 930 oddCrossLitB3P29N29 +
          (gramNodeWeight 29 30 : ℤ) * pairsWide 930 oddCrossLitB3P29N30 +
          (gramNodeWeight 29 31 : ℤ) * pairsWide 930 oddCrossLitB3P29N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB3P29N0.1, oddCrossB3P29N1.1, oddCrossB3P29N2.1,
    oddCrossB3P29N3.1, oddCrossB3P29N4.1, oddCrossB3P29N5.1,
    oddCrossB3P29N6.1, oddCrossB3P29N7.1, oddCrossB3P29N8.1,
    oddCrossB3P29N9.1, oddCrossB3P29N10.1, oddCrossB3P29N11.1,
    oddCrossB3P29N12.1, oddCrossB3P29N13.1, oddCrossB3P29N14.1,
    oddCrossB3P29N15.1, oddCrossB3P29N16.1, oddCrossB3P29N17.1,
    oddCrossB3P29N18.1, oddCrossB3P29N19.1, oddCrossB3P29N20.1,
    oddCrossB3P29N21.1, oddCrossB3P29N22.1, oddCrossB3P29N23.1,
    oddCrossB3P29N24.1, oddCrossB3P29N25.1, oddCrossB3P29N26.1,
    oddCrossB3P29N27.1, oddCrossB3P29N28.1, oddCrossB3P29N29.1,
    oddCrossB3P29N30.1, oddCrossB3P29N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
