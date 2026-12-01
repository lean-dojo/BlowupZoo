/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P8A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P8B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P8A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B3P8B

/-!
# The kernel of the cross pairs of the block `3` on panel `8`

## Motivation

What do the `32` nodes of panel `8` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `15` to `19`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB3P8`, `oddCrossAbsB3P8` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB3P8`, `oddCrossPanelB3P8` (one example): the literal is `oddCrossPanelSum 3 8`
  plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B3P8A.lean` and `B3P8B.lean`. `B3Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `8` the output of `oddCrossOut 3` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB3P8 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 3 8 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB3P8N0, oddCrossFlagB3P8N1, oddCrossFlagB3P8N2,
    oddCrossFlagB3P8N3, oddCrossFlagB3P8N4, oddCrossFlagB3P8N5,
    oddCrossFlagB3P8N6, oddCrossFlagB3P8N7, oddCrossFlagB3P8N8,
    oddCrossFlagB3P8N9, oddCrossFlagB3P8N10, oddCrossFlagB3P8N11,
    oddCrossFlagB3P8N12, oddCrossFlagB3P8N13, oddCrossFlagB3P8N14,
    oddCrossFlagB3P8N15, oddCrossFlagB3P8N16, oddCrossFlagB3P8N17,
    oddCrossFlagB3P8N18, oddCrossFlagB3P8N19, oddCrossFlagB3P8N20,
    oddCrossFlagB3P8N21, oddCrossFlagB3P8N22, oddCrossFlagB3P8N23,
    oddCrossFlagB3P8N24, oddCrossFlagB3P8N25, oddCrossFlagB3P8N26,
    oddCrossFlagB3P8N27, oddCrossFlagB3P8N28, oddCrossFlagB3P8N29,
    oddCrossFlagB3P8N30, oddCrossFlagB3P8N31]

/-- At all `32` nodes of panel `8` the sums of the coefficients of the table rows of the five
stored fields of the block `3` pass their test. -/
theorem oddCrossAbsB3P8 : ∀ i < 32, oddCrossAbsOk 3 8 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB3P8N0.2, oddCrossB3P8N1.2, oddCrossB3P8N2.2,
    oddCrossB3P8N3.2, oddCrossB3P8N4.2, oddCrossB3P8N5.2,
    oddCrossB3P8N6.2, oddCrossB3P8N7.2, oddCrossB3P8N8.2,
    oddCrossB3P8N9.2, oddCrossB3P8N10.2, oddCrossB3P8N11.2,
    oddCrossB3P8N12.2, oddCrossB3P8N13.2, oddCrossB3P8N14.2,
    oddCrossB3P8N15.2, oddCrossB3P8N16.2, oddCrossB3P8N17.2,
    oddCrossB3P8N18.2, oddCrossB3P8N19.2, oddCrossB3P8N20.2,
    oddCrossB3P8N21.2, oddCrossB3P8N22.2, oddCrossB3P8N23.2,
    oddCrossB3P8N24.2, oddCrossB3P8N25.2, oddCrossB3P8N26.2,
    oddCrossB3P8N27.2, oddCrossB3P8N28.2, oddCrossB3P8N29.2,
    oddCrossB3P8N30.2, oddCrossB3P8N31.2]

/-- The pair rows of the `32` nodes of panel `8` of the block `3` with the node weights, plus the
bias. -/
def oddCrossPanelLitB3P8 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 8 0 : ℤ) * pairsWide 930 oddCrossLitB3P8N0 +
      (gramNodeWeight 8 1 : ℤ) * pairsWide 930 oddCrossLitB3P8N1 +
      (gramNodeWeight 8 2 : ℤ) * pairsWide 930 oddCrossLitB3P8N2 +
      (gramNodeWeight 8 3 : ℤ) * pairsWide 930 oddCrossLitB3P8N3 +
      (gramNodeWeight 8 4 : ℤ) * pairsWide 930 oddCrossLitB3P8N4 +
      (gramNodeWeight 8 5 : ℤ) * pairsWide 930 oddCrossLitB3P8N5 +
      (gramNodeWeight 8 6 : ℤ) * pairsWide 930 oddCrossLitB3P8N6 +
      (gramNodeWeight 8 7 : ℤ) * pairsWide 930 oddCrossLitB3P8N7 +
      (gramNodeWeight 8 8 : ℤ) * pairsWide 930 oddCrossLitB3P8N8 +
      (gramNodeWeight 8 9 : ℤ) * pairsWide 930 oddCrossLitB3P8N9 +
      (gramNodeWeight 8 10 : ℤ) * pairsWide 930 oddCrossLitB3P8N10 +
      (gramNodeWeight 8 11 : ℤ) * pairsWide 930 oddCrossLitB3P8N11 +
      (gramNodeWeight 8 12 : ℤ) * pairsWide 930 oddCrossLitB3P8N12 +
      (gramNodeWeight 8 13 : ℤ) * pairsWide 930 oddCrossLitB3P8N13 +
      (gramNodeWeight 8 14 : ℤ) * pairsWide 930 oddCrossLitB3P8N14 +
      (gramNodeWeight 8 15 : ℤ) * pairsWide 930 oddCrossLitB3P8N15 +
      (gramNodeWeight 8 16 : ℤ) * pairsWide 930 oddCrossLitB3P8N16 +
      (gramNodeWeight 8 17 : ℤ) * pairsWide 930 oddCrossLitB3P8N17 +
      (gramNodeWeight 8 18 : ℤ) * pairsWide 930 oddCrossLitB3P8N18 +
      (gramNodeWeight 8 19 : ℤ) * pairsWide 930 oddCrossLitB3P8N19 +
      (gramNodeWeight 8 20 : ℤ) * pairsWide 930 oddCrossLitB3P8N20 +
      (gramNodeWeight 8 21 : ℤ) * pairsWide 930 oddCrossLitB3P8N21 +
      (gramNodeWeight 8 22 : ℤ) * pairsWide 930 oddCrossLitB3P8N22 +
      (gramNodeWeight 8 23 : ℤ) * pairsWide 930 oddCrossLitB3P8N23 +
      (gramNodeWeight 8 24 : ℤ) * pairsWide 930 oddCrossLitB3P8N24 +
      (gramNodeWeight 8 25 : ℤ) * pairsWide 930 oddCrossLitB3P8N25 +
      (gramNodeWeight 8 26 : ℤ) * pairsWide 930 oddCrossLitB3P8N26 +
      (gramNodeWeight 8 27 : ℤ) * pairsWide 930 oddCrossLitB3P8N27 +
      (gramNodeWeight 8 28 : ℤ) * pairsWide 930 oddCrossLitB3P8N28 +
      (gramNodeWeight 8 29 : ℤ) * pairsWide 930 oddCrossLitB3P8N29 +
      (gramNodeWeight 8 30 : ℤ) * pairsWide 930 oddCrossLitB3P8N30 +
      (gramNodeWeight 8 31 : ℤ) * pairsWide 930 oddCrossLitB3P8N31 +
      zBias 256 930))

/-- The literal of panel `8` of the block `3` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB3P8 :
    (oddCrossPanelLitB3P8 : ℤ) = oddCrossPanelSum 3 8 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB3P8 : ℤ) =
      (gramNodeWeight 8 0 : ℤ) * pairsWide 930 oddCrossLitB3P8N0 +
      (gramNodeWeight 8 1 : ℤ) * pairsWide 930 oddCrossLitB3P8N1 +
      (gramNodeWeight 8 2 : ℤ) * pairsWide 930 oddCrossLitB3P8N2 +
      (gramNodeWeight 8 3 : ℤ) * pairsWide 930 oddCrossLitB3P8N3 +
      (gramNodeWeight 8 4 : ℤ) * pairsWide 930 oddCrossLitB3P8N4 +
      (gramNodeWeight 8 5 : ℤ) * pairsWide 930 oddCrossLitB3P8N5 +
      (gramNodeWeight 8 6 : ℤ) * pairsWide 930 oddCrossLitB3P8N6 +
      (gramNodeWeight 8 7 : ℤ) * pairsWide 930 oddCrossLitB3P8N7 +
      (gramNodeWeight 8 8 : ℤ) * pairsWide 930 oddCrossLitB3P8N8 +
      (gramNodeWeight 8 9 : ℤ) * pairsWide 930 oddCrossLitB3P8N9 +
      (gramNodeWeight 8 10 : ℤ) * pairsWide 930 oddCrossLitB3P8N10 +
      (gramNodeWeight 8 11 : ℤ) * pairsWide 930 oddCrossLitB3P8N11 +
      (gramNodeWeight 8 12 : ℤ) * pairsWide 930 oddCrossLitB3P8N12 +
      (gramNodeWeight 8 13 : ℤ) * pairsWide 930 oddCrossLitB3P8N13 +
      (gramNodeWeight 8 14 : ℤ) * pairsWide 930 oddCrossLitB3P8N14 +
      (gramNodeWeight 8 15 : ℤ) * pairsWide 930 oddCrossLitB3P8N15 +
      (gramNodeWeight 8 16 : ℤ) * pairsWide 930 oddCrossLitB3P8N16 +
      (gramNodeWeight 8 17 : ℤ) * pairsWide 930 oddCrossLitB3P8N17 +
      (gramNodeWeight 8 18 : ℤ) * pairsWide 930 oddCrossLitB3P8N18 +
      (gramNodeWeight 8 19 : ℤ) * pairsWide 930 oddCrossLitB3P8N19 +
      (gramNodeWeight 8 20 : ℤ) * pairsWide 930 oddCrossLitB3P8N20 +
      (gramNodeWeight 8 21 : ℤ) * pairsWide 930 oddCrossLitB3P8N21 +
      (gramNodeWeight 8 22 : ℤ) * pairsWide 930 oddCrossLitB3P8N22 +
      (gramNodeWeight 8 23 : ℤ) * pairsWide 930 oddCrossLitB3P8N23 +
      (gramNodeWeight 8 24 : ℤ) * pairsWide 930 oddCrossLitB3P8N24 +
      (gramNodeWeight 8 25 : ℤ) * pairsWide 930 oddCrossLitB3P8N25 +
      (gramNodeWeight 8 26 : ℤ) * pairsWide 930 oddCrossLitB3P8N26 +
      (gramNodeWeight 8 27 : ℤ) * pairsWide 930 oddCrossLitB3P8N27 +
      (gramNodeWeight 8 28 : ℤ) * pairsWide 930 oddCrossLitB3P8N28 +
      (gramNodeWeight 8 29 : ℤ) * pairsWide 930 oddCrossLitB3P8N29 +
      (gramNodeWeight 8 30 : ℤ) * pairsWide 930 oddCrossLitB3P8N30 +
      (gramNodeWeight 8 31 : ℤ) * pairsWide 930 oddCrossLitB3P8N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB3P8 : ℤ) =
          (gramNodeWeight 8 0 : ℤ) * pairsWide 930 oddCrossLitB3P8N0 +
          (gramNodeWeight 8 1 : ℤ) * pairsWide 930 oddCrossLitB3P8N1 +
          (gramNodeWeight 8 2 : ℤ) * pairsWide 930 oddCrossLitB3P8N2 +
          (gramNodeWeight 8 3 : ℤ) * pairsWide 930 oddCrossLitB3P8N3 +
          (gramNodeWeight 8 4 : ℤ) * pairsWide 930 oddCrossLitB3P8N4 +
          (gramNodeWeight 8 5 : ℤ) * pairsWide 930 oddCrossLitB3P8N5 +
          (gramNodeWeight 8 6 : ℤ) * pairsWide 930 oddCrossLitB3P8N6 +
          (gramNodeWeight 8 7 : ℤ) * pairsWide 930 oddCrossLitB3P8N7 +
          (gramNodeWeight 8 8 : ℤ) * pairsWide 930 oddCrossLitB3P8N8 +
          (gramNodeWeight 8 9 : ℤ) * pairsWide 930 oddCrossLitB3P8N9 +
          (gramNodeWeight 8 10 : ℤ) * pairsWide 930 oddCrossLitB3P8N10 +
          (gramNodeWeight 8 11 : ℤ) * pairsWide 930 oddCrossLitB3P8N11 +
          (gramNodeWeight 8 12 : ℤ) * pairsWide 930 oddCrossLitB3P8N12 +
          (gramNodeWeight 8 13 : ℤ) * pairsWide 930 oddCrossLitB3P8N13 +
          (gramNodeWeight 8 14 : ℤ) * pairsWide 930 oddCrossLitB3P8N14 +
          (gramNodeWeight 8 15 : ℤ) * pairsWide 930 oddCrossLitB3P8N15 +
          (gramNodeWeight 8 16 : ℤ) * pairsWide 930 oddCrossLitB3P8N16 +
          (gramNodeWeight 8 17 : ℤ) * pairsWide 930 oddCrossLitB3P8N17 +
          (gramNodeWeight 8 18 : ℤ) * pairsWide 930 oddCrossLitB3P8N18 +
          (gramNodeWeight 8 19 : ℤ) * pairsWide 930 oddCrossLitB3P8N19 +
          (gramNodeWeight 8 20 : ℤ) * pairsWide 930 oddCrossLitB3P8N20 +
          (gramNodeWeight 8 21 : ℤ) * pairsWide 930 oddCrossLitB3P8N21 +
          (gramNodeWeight 8 22 : ℤ) * pairsWide 930 oddCrossLitB3P8N22 +
          (gramNodeWeight 8 23 : ℤ) * pairsWide 930 oddCrossLitB3P8N23 +
          (gramNodeWeight 8 24 : ℤ) * pairsWide 930 oddCrossLitB3P8N24 +
          (gramNodeWeight 8 25 : ℤ) * pairsWide 930 oddCrossLitB3P8N25 +
          (gramNodeWeight 8 26 : ℤ) * pairsWide 930 oddCrossLitB3P8N26 +
          (gramNodeWeight 8 27 : ℤ) * pairsWide 930 oddCrossLitB3P8N27 +
          (gramNodeWeight 8 28 : ℤ) * pairsWide 930 oddCrossLitB3P8N28 +
          (gramNodeWeight 8 29 : ℤ) * pairsWide 930 oddCrossLitB3P8N29 +
          (gramNodeWeight 8 30 : ℤ) * pairsWide 930 oddCrossLitB3P8N30 +
          (gramNodeWeight 8 31 : ℤ) * pairsWide 930 oddCrossLitB3P8N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB3P8N0.1, oddCrossB3P8N1.1, oddCrossB3P8N2.1,
    oddCrossB3P8N3.1, oddCrossB3P8N4.1, oddCrossB3P8N5.1,
    oddCrossB3P8N6.1, oddCrossB3P8N7.1, oddCrossB3P8N8.1,
    oddCrossB3P8N9.1, oddCrossB3P8N10.1, oddCrossB3P8N11.1,
    oddCrossB3P8N12.1, oddCrossB3P8N13.1, oddCrossB3P8N14.1,
    oddCrossB3P8N15.1, oddCrossB3P8N16.1, oddCrossB3P8N17.1,
    oddCrossB3P8N18.1, oddCrossB3P8N19.1, oddCrossB3P8N20.1,
    oddCrossB3P8N21.1, oddCrossB3P8N22.1, oddCrossB3P8N23.1,
    oddCrossB3P8N24.1, oddCrossB3P8N25.1, oddCrossB3P8N26.1,
    oddCrossB3P8N27.1, oddCrossB3P8N28.1, oddCrossB3P8N29.1,
    oddCrossB3P8N30.1, oddCrossB3P8N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
