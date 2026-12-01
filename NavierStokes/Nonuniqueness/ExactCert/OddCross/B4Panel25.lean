/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P25A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P25B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P25A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P25B

/-!
# The kernel of the cross pairs of the block `4` on panel `25`

## Motivation

What do the `32` nodes of panel `25` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `20` to `24`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB4P25`, `oddCrossAbsB4P25` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB4P25`, `oddCrossPanelB4P25` (one example): the literal is
  `oddCrossPanelSum 4 25` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B4P25A.lean` and `B4P25B.lean`. `B4Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `25` the output of `oddCrossOut 4` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB4P25 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 4 25 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB4P25N0, oddCrossFlagB4P25N1, oddCrossFlagB4P25N2,
    oddCrossFlagB4P25N3, oddCrossFlagB4P25N4, oddCrossFlagB4P25N5,
    oddCrossFlagB4P25N6, oddCrossFlagB4P25N7, oddCrossFlagB4P25N8,
    oddCrossFlagB4P25N9, oddCrossFlagB4P25N10, oddCrossFlagB4P25N11,
    oddCrossFlagB4P25N12, oddCrossFlagB4P25N13, oddCrossFlagB4P25N14,
    oddCrossFlagB4P25N15, oddCrossFlagB4P25N16, oddCrossFlagB4P25N17,
    oddCrossFlagB4P25N18, oddCrossFlagB4P25N19, oddCrossFlagB4P25N20,
    oddCrossFlagB4P25N21, oddCrossFlagB4P25N22, oddCrossFlagB4P25N23,
    oddCrossFlagB4P25N24, oddCrossFlagB4P25N25, oddCrossFlagB4P25N26,
    oddCrossFlagB4P25N27, oddCrossFlagB4P25N28, oddCrossFlagB4P25N29,
    oddCrossFlagB4P25N30, oddCrossFlagB4P25N31]

/-- At all `32` nodes of panel `25` the sums of the coefficients of the table rows of the five
stored fields of the block `4` pass their test. -/
theorem oddCrossAbsB4P25 : ∀ i < 32, oddCrossAbsOk 4 25 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB4P25N0.2, oddCrossB4P25N1.2, oddCrossB4P25N2.2,
    oddCrossB4P25N3.2, oddCrossB4P25N4.2, oddCrossB4P25N5.2,
    oddCrossB4P25N6.2, oddCrossB4P25N7.2, oddCrossB4P25N8.2,
    oddCrossB4P25N9.2, oddCrossB4P25N10.2, oddCrossB4P25N11.2,
    oddCrossB4P25N12.2, oddCrossB4P25N13.2, oddCrossB4P25N14.2,
    oddCrossB4P25N15.2, oddCrossB4P25N16.2, oddCrossB4P25N17.2,
    oddCrossB4P25N18.2, oddCrossB4P25N19.2, oddCrossB4P25N20.2,
    oddCrossB4P25N21.2, oddCrossB4P25N22.2, oddCrossB4P25N23.2,
    oddCrossB4P25N24.2, oddCrossB4P25N25.2, oddCrossB4P25N26.2,
    oddCrossB4P25N27.2, oddCrossB4P25N28.2, oddCrossB4P25N29.2,
    oddCrossB4P25N30.2, oddCrossB4P25N31.2]

/-- The pair rows of the `32` nodes of panel `25` of the block `4` with the node weights, plus
the bias. -/
def oddCrossPanelLitB4P25 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 25 0 : ℤ) * pairsWide 930 oddCrossLitB4P25N0 +
      (gramNodeWeight 25 1 : ℤ) * pairsWide 930 oddCrossLitB4P25N1 +
      (gramNodeWeight 25 2 : ℤ) * pairsWide 930 oddCrossLitB4P25N2 +
      (gramNodeWeight 25 3 : ℤ) * pairsWide 930 oddCrossLitB4P25N3 +
      (gramNodeWeight 25 4 : ℤ) * pairsWide 930 oddCrossLitB4P25N4 +
      (gramNodeWeight 25 5 : ℤ) * pairsWide 930 oddCrossLitB4P25N5 +
      (gramNodeWeight 25 6 : ℤ) * pairsWide 930 oddCrossLitB4P25N6 +
      (gramNodeWeight 25 7 : ℤ) * pairsWide 930 oddCrossLitB4P25N7 +
      (gramNodeWeight 25 8 : ℤ) * pairsWide 930 oddCrossLitB4P25N8 +
      (gramNodeWeight 25 9 : ℤ) * pairsWide 930 oddCrossLitB4P25N9 +
      (gramNodeWeight 25 10 : ℤ) * pairsWide 930 oddCrossLitB4P25N10 +
      (gramNodeWeight 25 11 : ℤ) * pairsWide 930 oddCrossLitB4P25N11 +
      (gramNodeWeight 25 12 : ℤ) * pairsWide 930 oddCrossLitB4P25N12 +
      (gramNodeWeight 25 13 : ℤ) * pairsWide 930 oddCrossLitB4P25N13 +
      (gramNodeWeight 25 14 : ℤ) * pairsWide 930 oddCrossLitB4P25N14 +
      (gramNodeWeight 25 15 : ℤ) * pairsWide 930 oddCrossLitB4P25N15 +
      (gramNodeWeight 25 16 : ℤ) * pairsWide 930 oddCrossLitB4P25N16 +
      (gramNodeWeight 25 17 : ℤ) * pairsWide 930 oddCrossLitB4P25N17 +
      (gramNodeWeight 25 18 : ℤ) * pairsWide 930 oddCrossLitB4P25N18 +
      (gramNodeWeight 25 19 : ℤ) * pairsWide 930 oddCrossLitB4P25N19 +
      (gramNodeWeight 25 20 : ℤ) * pairsWide 930 oddCrossLitB4P25N20 +
      (gramNodeWeight 25 21 : ℤ) * pairsWide 930 oddCrossLitB4P25N21 +
      (gramNodeWeight 25 22 : ℤ) * pairsWide 930 oddCrossLitB4P25N22 +
      (gramNodeWeight 25 23 : ℤ) * pairsWide 930 oddCrossLitB4P25N23 +
      (gramNodeWeight 25 24 : ℤ) * pairsWide 930 oddCrossLitB4P25N24 +
      (gramNodeWeight 25 25 : ℤ) * pairsWide 930 oddCrossLitB4P25N25 +
      (gramNodeWeight 25 26 : ℤ) * pairsWide 930 oddCrossLitB4P25N26 +
      (gramNodeWeight 25 27 : ℤ) * pairsWide 930 oddCrossLitB4P25N27 +
      (gramNodeWeight 25 28 : ℤ) * pairsWide 930 oddCrossLitB4P25N28 +
      (gramNodeWeight 25 29 : ℤ) * pairsWide 930 oddCrossLitB4P25N29 +
      (gramNodeWeight 25 30 : ℤ) * pairsWide 930 oddCrossLitB4P25N30 +
      (gramNodeWeight 25 31 : ℤ) * pairsWide 930 oddCrossLitB4P25N31 +
      zBias 256 930))

/-- The literal of panel `25` of the block `4` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB4P25 :
    (oddCrossPanelLitB4P25 : ℤ) = oddCrossPanelSum 4 25 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB4P25 : ℤ) =
      (gramNodeWeight 25 0 : ℤ) * pairsWide 930 oddCrossLitB4P25N0 +
      (gramNodeWeight 25 1 : ℤ) * pairsWide 930 oddCrossLitB4P25N1 +
      (gramNodeWeight 25 2 : ℤ) * pairsWide 930 oddCrossLitB4P25N2 +
      (gramNodeWeight 25 3 : ℤ) * pairsWide 930 oddCrossLitB4P25N3 +
      (gramNodeWeight 25 4 : ℤ) * pairsWide 930 oddCrossLitB4P25N4 +
      (gramNodeWeight 25 5 : ℤ) * pairsWide 930 oddCrossLitB4P25N5 +
      (gramNodeWeight 25 6 : ℤ) * pairsWide 930 oddCrossLitB4P25N6 +
      (gramNodeWeight 25 7 : ℤ) * pairsWide 930 oddCrossLitB4P25N7 +
      (gramNodeWeight 25 8 : ℤ) * pairsWide 930 oddCrossLitB4P25N8 +
      (gramNodeWeight 25 9 : ℤ) * pairsWide 930 oddCrossLitB4P25N9 +
      (gramNodeWeight 25 10 : ℤ) * pairsWide 930 oddCrossLitB4P25N10 +
      (gramNodeWeight 25 11 : ℤ) * pairsWide 930 oddCrossLitB4P25N11 +
      (gramNodeWeight 25 12 : ℤ) * pairsWide 930 oddCrossLitB4P25N12 +
      (gramNodeWeight 25 13 : ℤ) * pairsWide 930 oddCrossLitB4P25N13 +
      (gramNodeWeight 25 14 : ℤ) * pairsWide 930 oddCrossLitB4P25N14 +
      (gramNodeWeight 25 15 : ℤ) * pairsWide 930 oddCrossLitB4P25N15 +
      (gramNodeWeight 25 16 : ℤ) * pairsWide 930 oddCrossLitB4P25N16 +
      (gramNodeWeight 25 17 : ℤ) * pairsWide 930 oddCrossLitB4P25N17 +
      (gramNodeWeight 25 18 : ℤ) * pairsWide 930 oddCrossLitB4P25N18 +
      (gramNodeWeight 25 19 : ℤ) * pairsWide 930 oddCrossLitB4P25N19 +
      (gramNodeWeight 25 20 : ℤ) * pairsWide 930 oddCrossLitB4P25N20 +
      (gramNodeWeight 25 21 : ℤ) * pairsWide 930 oddCrossLitB4P25N21 +
      (gramNodeWeight 25 22 : ℤ) * pairsWide 930 oddCrossLitB4P25N22 +
      (gramNodeWeight 25 23 : ℤ) * pairsWide 930 oddCrossLitB4P25N23 +
      (gramNodeWeight 25 24 : ℤ) * pairsWide 930 oddCrossLitB4P25N24 +
      (gramNodeWeight 25 25 : ℤ) * pairsWide 930 oddCrossLitB4P25N25 +
      (gramNodeWeight 25 26 : ℤ) * pairsWide 930 oddCrossLitB4P25N26 +
      (gramNodeWeight 25 27 : ℤ) * pairsWide 930 oddCrossLitB4P25N27 +
      (gramNodeWeight 25 28 : ℤ) * pairsWide 930 oddCrossLitB4P25N28 +
      (gramNodeWeight 25 29 : ℤ) * pairsWide 930 oddCrossLitB4P25N29 +
      (gramNodeWeight 25 30 : ℤ) * pairsWide 930 oddCrossLitB4P25N30 +
      (gramNodeWeight 25 31 : ℤ) * pairsWide 930 oddCrossLitB4P25N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB4P25 : ℤ) =
          (gramNodeWeight 25 0 : ℤ) * pairsWide 930 oddCrossLitB4P25N0 +
          (gramNodeWeight 25 1 : ℤ) * pairsWide 930 oddCrossLitB4P25N1 +
          (gramNodeWeight 25 2 : ℤ) * pairsWide 930 oddCrossLitB4P25N2 +
          (gramNodeWeight 25 3 : ℤ) * pairsWide 930 oddCrossLitB4P25N3 +
          (gramNodeWeight 25 4 : ℤ) * pairsWide 930 oddCrossLitB4P25N4 +
          (gramNodeWeight 25 5 : ℤ) * pairsWide 930 oddCrossLitB4P25N5 +
          (gramNodeWeight 25 6 : ℤ) * pairsWide 930 oddCrossLitB4P25N6 +
          (gramNodeWeight 25 7 : ℤ) * pairsWide 930 oddCrossLitB4P25N7 +
          (gramNodeWeight 25 8 : ℤ) * pairsWide 930 oddCrossLitB4P25N8 +
          (gramNodeWeight 25 9 : ℤ) * pairsWide 930 oddCrossLitB4P25N9 +
          (gramNodeWeight 25 10 : ℤ) * pairsWide 930 oddCrossLitB4P25N10 +
          (gramNodeWeight 25 11 : ℤ) * pairsWide 930 oddCrossLitB4P25N11 +
          (gramNodeWeight 25 12 : ℤ) * pairsWide 930 oddCrossLitB4P25N12 +
          (gramNodeWeight 25 13 : ℤ) * pairsWide 930 oddCrossLitB4P25N13 +
          (gramNodeWeight 25 14 : ℤ) * pairsWide 930 oddCrossLitB4P25N14 +
          (gramNodeWeight 25 15 : ℤ) * pairsWide 930 oddCrossLitB4P25N15 +
          (gramNodeWeight 25 16 : ℤ) * pairsWide 930 oddCrossLitB4P25N16 +
          (gramNodeWeight 25 17 : ℤ) * pairsWide 930 oddCrossLitB4P25N17 +
          (gramNodeWeight 25 18 : ℤ) * pairsWide 930 oddCrossLitB4P25N18 +
          (gramNodeWeight 25 19 : ℤ) * pairsWide 930 oddCrossLitB4P25N19 +
          (gramNodeWeight 25 20 : ℤ) * pairsWide 930 oddCrossLitB4P25N20 +
          (gramNodeWeight 25 21 : ℤ) * pairsWide 930 oddCrossLitB4P25N21 +
          (gramNodeWeight 25 22 : ℤ) * pairsWide 930 oddCrossLitB4P25N22 +
          (gramNodeWeight 25 23 : ℤ) * pairsWide 930 oddCrossLitB4P25N23 +
          (gramNodeWeight 25 24 : ℤ) * pairsWide 930 oddCrossLitB4P25N24 +
          (gramNodeWeight 25 25 : ℤ) * pairsWide 930 oddCrossLitB4P25N25 +
          (gramNodeWeight 25 26 : ℤ) * pairsWide 930 oddCrossLitB4P25N26 +
          (gramNodeWeight 25 27 : ℤ) * pairsWide 930 oddCrossLitB4P25N27 +
          (gramNodeWeight 25 28 : ℤ) * pairsWide 930 oddCrossLitB4P25N28 +
          (gramNodeWeight 25 29 : ℤ) * pairsWide 930 oddCrossLitB4P25N29 +
          (gramNodeWeight 25 30 : ℤ) * pairsWide 930 oddCrossLitB4P25N30 +
          (gramNodeWeight 25 31 : ℤ) * pairsWide 930 oddCrossLitB4P25N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB4P25N0.1, oddCrossB4P25N1.1, oddCrossB4P25N2.1,
    oddCrossB4P25N3.1, oddCrossB4P25N4.1, oddCrossB4P25N5.1,
    oddCrossB4P25N6.1, oddCrossB4P25N7.1, oddCrossB4P25N8.1,
    oddCrossB4P25N9.1, oddCrossB4P25N10.1, oddCrossB4P25N11.1,
    oddCrossB4P25N12.1, oddCrossB4P25N13.1, oddCrossB4P25N14.1,
    oddCrossB4P25N15.1, oddCrossB4P25N16.1, oddCrossB4P25N17.1,
    oddCrossB4P25N18.1, oddCrossB4P25N19.1, oddCrossB4P25N20.1,
    oddCrossB4P25N21.1, oddCrossB4P25N22.1, oddCrossB4P25N23.1,
    oddCrossB4P25N24.1, oddCrossB4P25N25.1, oddCrossB4P25N26.1,
    oddCrossB4P25N27.1, oddCrossB4P25N28.1, oddCrossB4P25N29.1,
    oddCrossB4P25N30.1, oddCrossB4P25N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
