/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P24A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P24B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P24A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P24B

/-!
# The kernel of the cross pairs of the block `4` on panel `24`

## Motivation

What do the `32` nodes of panel `24` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `20` to `24`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB4P24`, `oddCrossAbsB4P24` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB4P24`, `oddCrossPanelB4P24` (one example): the literal is
  `oddCrossPanelSum 4 24` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B4P24A.lean` and `B4P24B.lean`. `B4Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `24` the output of `oddCrossOut 4` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB4P24 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 4 24 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB4P24N0, oddCrossFlagB4P24N1, oddCrossFlagB4P24N2,
    oddCrossFlagB4P24N3, oddCrossFlagB4P24N4, oddCrossFlagB4P24N5,
    oddCrossFlagB4P24N6, oddCrossFlagB4P24N7, oddCrossFlagB4P24N8,
    oddCrossFlagB4P24N9, oddCrossFlagB4P24N10, oddCrossFlagB4P24N11,
    oddCrossFlagB4P24N12, oddCrossFlagB4P24N13, oddCrossFlagB4P24N14,
    oddCrossFlagB4P24N15, oddCrossFlagB4P24N16, oddCrossFlagB4P24N17,
    oddCrossFlagB4P24N18, oddCrossFlagB4P24N19, oddCrossFlagB4P24N20,
    oddCrossFlagB4P24N21, oddCrossFlagB4P24N22, oddCrossFlagB4P24N23,
    oddCrossFlagB4P24N24, oddCrossFlagB4P24N25, oddCrossFlagB4P24N26,
    oddCrossFlagB4P24N27, oddCrossFlagB4P24N28, oddCrossFlagB4P24N29,
    oddCrossFlagB4P24N30, oddCrossFlagB4P24N31]

/-- At all `32` nodes of panel `24` the sums of the coefficients of the table rows of the five
stored fields of the block `4` pass their test. -/
theorem oddCrossAbsB4P24 : ∀ i < 32, oddCrossAbsOk 4 24 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB4P24N0.2, oddCrossB4P24N1.2, oddCrossB4P24N2.2,
    oddCrossB4P24N3.2, oddCrossB4P24N4.2, oddCrossB4P24N5.2,
    oddCrossB4P24N6.2, oddCrossB4P24N7.2, oddCrossB4P24N8.2,
    oddCrossB4P24N9.2, oddCrossB4P24N10.2, oddCrossB4P24N11.2,
    oddCrossB4P24N12.2, oddCrossB4P24N13.2, oddCrossB4P24N14.2,
    oddCrossB4P24N15.2, oddCrossB4P24N16.2, oddCrossB4P24N17.2,
    oddCrossB4P24N18.2, oddCrossB4P24N19.2, oddCrossB4P24N20.2,
    oddCrossB4P24N21.2, oddCrossB4P24N22.2, oddCrossB4P24N23.2,
    oddCrossB4P24N24.2, oddCrossB4P24N25.2, oddCrossB4P24N26.2,
    oddCrossB4P24N27.2, oddCrossB4P24N28.2, oddCrossB4P24N29.2,
    oddCrossB4P24N30.2, oddCrossB4P24N31.2]

/-- The pair rows of the `32` nodes of panel `24` of the block `4` with the node weights, plus
the bias. -/
def oddCrossPanelLitB4P24 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 24 0 : ℤ) * pairsWide 930 oddCrossLitB4P24N0 +
      (gramNodeWeight 24 1 : ℤ) * pairsWide 930 oddCrossLitB4P24N1 +
      (gramNodeWeight 24 2 : ℤ) * pairsWide 930 oddCrossLitB4P24N2 +
      (gramNodeWeight 24 3 : ℤ) * pairsWide 930 oddCrossLitB4P24N3 +
      (gramNodeWeight 24 4 : ℤ) * pairsWide 930 oddCrossLitB4P24N4 +
      (gramNodeWeight 24 5 : ℤ) * pairsWide 930 oddCrossLitB4P24N5 +
      (gramNodeWeight 24 6 : ℤ) * pairsWide 930 oddCrossLitB4P24N6 +
      (gramNodeWeight 24 7 : ℤ) * pairsWide 930 oddCrossLitB4P24N7 +
      (gramNodeWeight 24 8 : ℤ) * pairsWide 930 oddCrossLitB4P24N8 +
      (gramNodeWeight 24 9 : ℤ) * pairsWide 930 oddCrossLitB4P24N9 +
      (gramNodeWeight 24 10 : ℤ) * pairsWide 930 oddCrossLitB4P24N10 +
      (gramNodeWeight 24 11 : ℤ) * pairsWide 930 oddCrossLitB4P24N11 +
      (gramNodeWeight 24 12 : ℤ) * pairsWide 930 oddCrossLitB4P24N12 +
      (gramNodeWeight 24 13 : ℤ) * pairsWide 930 oddCrossLitB4P24N13 +
      (gramNodeWeight 24 14 : ℤ) * pairsWide 930 oddCrossLitB4P24N14 +
      (gramNodeWeight 24 15 : ℤ) * pairsWide 930 oddCrossLitB4P24N15 +
      (gramNodeWeight 24 16 : ℤ) * pairsWide 930 oddCrossLitB4P24N16 +
      (gramNodeWeight 24 17 : ℤ) * pairsWide 930 oddCrossLitB4P24N17 +
      (gramNodeWeight 24 18 : ℤ) * pairsWide 930 oddCrossLitB4P24N18 +
      (gramNodeWeight 24 19 : ℤ) * pairsWide 930 oddCrossLitB4P24N19 +
      (gramNodeWeight 24 20 : ℤ) * pairsWide 930 oddCrossLitB4P24N20 +
      (gramNodeWeight 24 21 : ℤ) * pairsWide 930 oddCrossLitB4P24N21 +
      (gramNodeWeight 24 22 : ℤ) * pairsWide 930 oddCrossLitB4P24N22 +
      (gramNodeWeight 24 23 : ℤ) * pairsWide 930 oddCrossLitB4P24N23 +
      (gramNodeWeight 24 24 : ℤ) * pairsWide 930 oddCrossLitB4P24N24 +
      (gramNodeWeight 24 25 : ℤ) * pairsWide 930 oddCrossLitB4P24N25 +
      (gramNodeWeight 24 26 : ℤ) * pairsWide 930 oddCrossLitB4P24N26 +
      (gramNodeWeight 24 27 : ℤ) * pairsWide 930 oddCrossLitB4P24N27 +
      (gramNodeWeight 24 28 : ℤ) * pairsWide 930 oddCrossLitB4P24N28 +
      (gramNodeWeight 24 29 : ℤ) * pairsWide 930 oddCrossLitB4P24N29 +
      (gramNodeWeight 24 30 : ℤ) * pairsWide 930 oddCrossLitB4P24N30 +
      (gramNodeWeight 24 31 : ℤ) * pairsWide 930 oddCrossLitB4P24N31 +
      zBias 256 930))

/-- The literal of panel `24` of the block `4` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB4P24 :
    (oddCrossPanelLitB4P24 : ℤ) = oddCrossPanelSum 4 24 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB4P24 : ℤ) =
      (gramNodeWeight 24 0 : ℤ) * pairsWide 930 oddCrossLitB4P24N0 +
      (gramNodeWeight 24 1 : ℤ) * pairsWide 930 oddCrossLitB4P24N1 +
      (gramNodeWeight 24 2 : ℤ) * pairsWide 930 oddCrossLitB4P24N2 +
      (gramNodeWeight 24 3 : ℤ) * pairsWide 930 oddCrossLitB4P24N3 +
      (gramNodeWeight 24 4 : ℤ) * pairsWide 930 oddCrossLitB4P24N4 +
      (gramNodeWeight 24 5 : ℤ) * pairsWide 930 oddCrossLitB4P24N5 +
      (gramNodeWeight 24 6 : ℤ) * pairsWide 930 oddCrossLitB4P24N6 +
      (gramNodeWeight 24 7 : ℤ) * pairsWide 930 oddCrossLitB4P24N7 +
      (gramNodeWeight 24 8 : ℤ) * pairsWide 930 oddCrossLitB4P24N8 +
      (gramNodeWeight 24 9 : ℤ) * pairsWide 930 oddCrossLitB4P24N9 +
      (gramNodeWeight 24 10 : ℤ) * pairsWide 930 oddCrossLitB4P24N10 +
      (gramNodeWeight 24 11 : ℤ) * pairsWide 930 oddCrossLitB4P24N11 +
      (gramNodeWeight 24 12 : ℤ) * pairsWide 930 oddCrossLitB4P24N12 +
      (gramNodeWeight 24 13 : ℤ) * pairsWide 930 oddCrossLitB4P24N13 +
      (gramNodeWeight 24 14 : ℤ) * pairsWide 930 oddCrossLitB4P24N14 +
      (gramNodeWeight 24 15 : ℤ) * pairsWide 930 oddCrossLitB4P24N15 +
      (gramNodeWeight 24 16 : ℤ) * pairsWide 930 oddCrossLitB4P24N16 +
      (gramNodeWeight 24 17 : ℤ) * pairsWide 930 oddCrossLitB4P24N17 +
      (gramNodeWeight 24 18 : ℤ) * pairsWide 930 oddCrossLitB4P24N18 +
      (gramNodeWeight 24 19 : ℤ) * pairsWide 930 oddCrossLitB4P24N19 +
      (gramNodeWeight 24 20 : ℤ) * pairsWide 930 oddCrossLitB4P24N20 +
      (gramNodeWeight 24 21 : ℤ) * pairsWide 930 oddCrossLitB4P24N21 +
      (gramNodeWeight 24 22 : ℤ) * pairsWide 930 oddCrossLitB4P24N22 +
      (gramNodeWeight 24 23 : ℤ) * pairsWide 930 oddCrossLitB4P24N23 +
      (gramNodeWeight 24 24 : ℤ) * pairsWide 930 oddCrossLitB4P24N24 +
      (gramNodeWeight 24 25 : ℤ) * pairsWide 930 oddCrossLitB4P24N25 +
      (gramNodeWeight 24 26 : ℤ) * pairsWide 930 oddCrossLitB4P24N26 +
      (gramNodeWeight 24 27 : ℤ) * pairsWide 930 oddCrossLitB4P24N27 +
      (gramNodeWeight 24 28 : ℤ) * pairsWide 930 oddCrossLitB4P24N28 +
      (gramNodeWeight 24 29 : ℤ) * pairsWide 930 oddCrossLitB4P24N29 +
      (gramNodeWeight 24 30 : ℤ) * pairsWide 930 oddCrossLitB4P24N30 +
      (gramNodeWeight 24 31 : ℤ) * pairsWide 930 oddCrossLitB4P24N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB4P24 : ℤ) =
          (gramNodeWeight 24 0 : ℤ) * pairsWide 930 oddCrossLitB4P24N0 +
          (gramNodeWeight 24 1 : ℤ) * pairsWide 930 oddCrossLitB4P24N1 +
          (gramNodeWeight 24 2 : ℤ) * pairsWide 930 oddCrossLitB4P24N2 +
          (gramNodeWeight 24 3 : ℤ) * pairsWide 930 oddCrossLitB4P24N3 +
          (gramNodeWeight 24 4 : ℤ) * pairsWide 930 oddCrossLitB4P24N4 +
          (gramNodeWeight 24 5 : ℤ) * pairsWide 930 oddCrossLitB4P24N5 +
          (gramNodeWeight 24 6 : ℤ) * pairsWide 930 oddCrossLitB4P24N6 +
          (gramNodeWeight 24 7 : ℤ) * pairsWide 930 oddCrossLitB4P24N7 +
          (gramNodeWeight 24 8 : ℤ) * pairsWide 930 oddCrossLitB4P24N8 +
          (gramNodeWeight 24 9 : ℤ) * pairsWide 930 oddCrossLitB4P24N9 +
          (gramNodeWeight 24 10 : ℤ) * pairsWide 930 oddCrossLitB4P24N10 +
          (gramNodeWeight 24 11 : ℤ) * pairsWide 930 oddCrossLitB4P24N11 +
          (gramNodeWeight 24 12 : ℤ) * pairsWide 930 oddCrossLitB4P24N12 +
          (gramNodeWeight 24 13 : ℤ) * pairsWide 930 oddCrossLitB4P24N13 +
          (gramNodeWeight 24 14 : ℤ) * pairsWide 930 oddCrossLitB4P24N14 +
          (gramNodeWeight 24 15 : ℤ) * pairsWide 930 oddCrossLitB4P24N15 +
          (gramNodeWeight 24 16 : ℤ) * pairsWide 930 oddCrossLitB4P24N16 +
          (gramNodeWeight 24 17 : ℤ) * pairsWide 930 oddCrossLitB4P24N17 +
          (gramNodeWeight 24 18 : ℤ) * pairsWide 930 oddCrossLitB4P24N18 +
          (gramNodeWeight 24 19 : ℤ) * pairsWide 930 oddCrossLitB4P24N19 +
          (gramNodeWeight 24 20 : ℤ) * pairsWide 930 oddCrossLitB4P24N20 +
          (gramNodeWeight 24 21 : ℤ) * pairsWide 930 oddCrossLitB4P24N21 +
          (gramNodeWeight 24 22 : ℤ) * pairsWide 930 oddCrossLitB4P24N22 +
          (gramNodeWeight 24 23 : ℤ) * pairsWide 930 oddCrossLitB4P24N23 +
          (gramNodeWeight 24 24 : ℤ) * pairsWide 930 oddCrossLitB4P24N24 +
          (gramNodeWeight 24 25 : ℤ) * pairsWide 930 oddCrossLitB4P24N25 +
          (gramNodeWeight 24 26 : ℤ) * pairsWide 930 oddCrossLitB4P24N26 +
          (gramNodeWeight 24 27 : ℤ) * pairsWide 930 oddCrossLitB4P24N27 +
          (gramNodeWeight 24 28 : ℤ) * pairsWide 930 oddCrossLitB4P24N28 +
          (gramNodeWeight 24 29 : ℤ) * pairsWide 930 oddCrossLitB4P24N29 +
          (gramNodeWeight 24 30 : ℤ) * pairsWide 930 oddCrossLitB4P24N30 +
          (gramNodeWeight 24 31 : ℤ) * pairsWide 930 oddCrossLitB4P24N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB4P24N0.1, oddCrossB4P24N1.1, oddCrossB4P24N2.1,
    oddCrossB4P24N3.1, oddCrossB4P24N4.1, oddCrossB4P24N5.1,
    oddCrossB4P24N6.1, oddCrossB4P24N7.1, oddCrossB4P24N8.1,
    oddCrossB4P24N9.1, oddCrossB4P24N10.1, oddCrossB4P24N11.1,
    oddCrossB4P24N12.1, oddCrossB4P24N13.1, oddCrossB4P24N14.1,
    oddCrossB4P24N15.1, oddCrossB4P24N16.1, oddCrossB4P24N17.1,
    oddCrossB4P24N18.1, oddCrossB4P24N19.1, oddCrossB4P24N20.1,
    oddCrossB4P24N21.1, oddCrossB4P24N22.1, oddCrossB4P24N23.1,
    oddCrossB4P24N24.1, oddCrossB4P24N25.1, oddCrossB4P24N26.1,
    oddCrossB4P24N27.1, oddCrossB4P24N28.1, oddCrossB4P24N29.1,
    oddCrossB4P24N30.1, oddCrossB4P24N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
