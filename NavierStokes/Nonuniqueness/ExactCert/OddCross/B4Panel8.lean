/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P8A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P8B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P8A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P8B

/-!
# The kernel of the cross pairs of the block `4` on panel `8`

## Motivation

What do the `32` nodes of panel `8` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `20` to `24`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB4P8`, `oddCrossAbsB4P8` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB4P8`, `oddCrossPanelB4P8` (one example): the literal is `oddCrossPanelSum 4 8`
  plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B4P8A.lean` and `B4P8B.lean`. `B4Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `8` the output of `oddCrossOut 4` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB4P8 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 4 8 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB4P8N0, oddCrossFlagB4P8N1, oddCrossFlagB4P8N2,
    oddCrossFlagB4P8N3, oddCrossFlagB4P8N4, oddCrossFlagB4P8N5,
    oddCrossFlagB4P8N6, oddCrossFlagB4P8N7, oddCrossFlagB4P8N8,
    oddCrossFlagB4P8N9, oddCrossFlagB4P8N10, oddCrossFlagB4P8N11,
    oddCrossFlagB4P8N12, oddCrossFlagB4P8N13, oddCrossFlagB4P8N14,
    oddCrossFlagB4P8N15, oddCrossFlagB4P8N16, oddCrossFlagB4P8N17,
    oddCrossFlagB4P8N18, oddCrossFlagB4P8N19, oddCrossFlagB4P8N20,
    oddCrossFlagB4P8N21, oddCrossFlagB4P8N22, oddCrossFlagB4P8N23,
    oddCrossFlagB4P8N24, oddCrossFlagB4P8N25, oddCrossFlagB4P8N26,
    oddCrossFlagB4P8N27, oddCrossFlagB4P8N28, oddCrossFlagB4P8N29,
    oddCrossFlagB4P8N30, oddCrossFlagB4P8N31]

/-- At all `32` nodes of panel `8` the sums of the coefficients of the table rows of the five
stored fields of the block `4` pass their test. -/
theorem oddCrossAbsB4P8 : ∀ i < 32, oddCrossAbsOk 4 8 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB4P8N0.2, oddCrossB4P8N1.2, oddCrossB4P8N2.2,
    oddCrossB4P8N3.2, oddCrossB4P8N4.2, oddCrossB4P8N5.2,
    oddCrossB4P8N6.2, oddCrossB4P8N7.2, oddCrossB4P8N8.2,
    oddCrossB4P8N9.2, oddCrossB4P8N10.2, oddCrossB4P8N11.2,
    oddCrossB4P8N12.2, oddCrossB4P8N13.2, oddCrossB4P8N14.2,
    oddCrossB4P8N15.2, oddCrossB4P8N16.2, oddCrossB4P8N17.2,
    oddCrossB4P8N18.2, oddCrossB4P8N19.2, oddCrossB4P8N20.2,
    oddCrossB4P8N21.2, oddCrossB4P8N22.2, oddCrossB4P8N23.2,
    oddCrossB4P8N24.2, oddCrossB4P8N25.2, oddCrossB4P8N26.2,
    oddCrossB4P8N27.2, oddCrossB4P8N28.2, oddCrossB4P8N29.2,
    oddCrossB4P8N30.2, oddCrossB4P8N31.2]

/-- The pair rows of the `32` nodes of panel `8` of the block `4` with the node weights, plus the
bias. -/
def oddCrossPanelLitB4P8 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 8 0 : ℤ) * pairsWide 930 oddCrossLitB4P8N0 +
      (gramNodeWeight 8 1 : ℤ) * pairsWide 930 oddCrossLitB4P8N1 +
      (gramNodeWeight 8 2 : ℤ) * pairsWide 930 oddCrossLitB4P8N2 +
      (gramNodeWeight 8 3 : ℤ) * pairsWide 930 oddCrossLitB4P8N3 +
      (gramNodeWeight 8 4 : ℤ) * pairsWide 930 oddCrossLitB4P8N4 +
      (gramNodeWeight 8 5 : ℤ) * pairsWide 930 oddCrossLitB4P8N5 +
      (gramNodeWeight 8 6 : ℤ) * pairsWide 930 oddCrossLitB4P8N6 +
      (gramNodeWeight 8 7 : ℤ) * pairsWide 930 oddCrossLitB4P8N7 +
      (gramNodeWeight 8 8 : ℤ) * pairsWide 930 oddCrossLitB4P8N8 +
      (gramNodeWeight 8 9 : ℤ) * pairsWide 930 oddCrossLitB4P8N9 +
      (gramNodeWeight 8 10 : ℤ) * pairsWide 930 oddCrossLitB4P8N10 +
      (gramNodeWeight 8 11 : ℤ) * pairsWide 930 oddCrossLitB4P8N11 +
      (gramNodeWeight 8 12 : ℤ) * pairsWide 930 oddCrossLitB4P8N12 +
      (gramNodeWeight 8 13 : ℤ) * pairsWide 930 oddCrossLitB4P8N13 +
      (gramNodeWeight 8 14 : ℤ) * pairsWide 930 oddCrossLitB4P8N14 +
      (gramNodeWeight 8 15 : ℤ) * pairsWide 930 oddCrossLitB4P8N15 +
      (gramNodeWeight 8 16 : ℤ) * pairsWide 930 oddCrossLitB4P8N16 +
      (gramNodeWeight 8 17 : ℤ) * pairsWide 930 oddCrossLitB4P8N17 +
      (gramNodeWeight 8 18 : ℤ) * pairsWide 930 oddCrossLitB4P8N18 +
      (gramNodeWeight 8 19 : ℤ) * pairsWide 930 oddCrossLitB4P8N19 +
      (gramNodeWeight 8 20 : ℤ) * pairsWide 930 oddCrossLitB4P8N20 +
      (gramNodeWeight 8 21 : ℤ) * pairsWide 930 oddCrossLitB4P8N21 +
      (gramNodeWeight 8 22 : ℤ) * pairsWide 930 oddCrossLitB4P8N22 +
      (gramNodeWeight 8 23 : ℤ) * pairsWide 930 oddCrossLitB4P8N23 +
      (gramNodeWeight 8 24 : ℤ) * pairsWide 930 oddCrossLitB4P8N24 +
      (gramNodeWeight 8 25 : ℤ) * pairsWide 930 oddCrossLitB4P8N25 +
      (gramNodeWeight 8 26 : ℤ) * pairsWide 930 oddCrossLitB4P8N26 +
      (gramNodeWeight 8 27 : ℤ) * pairsWide 930 oddCrossLitB4P8N27 +
      (gramNodeWeight 8 28 : ℤ) * pairsWide 930 oddCrossLitB4P8N28 +
      (gramNodeWeight 8 29 : ℤ) * pairsWide 930 oddCrossLitB4P8N29 +
      (gramNodeWeight 8 30 : ℤ) * pairsWide 930 oddCrossLitB4P8N30 +
      (gramNodeWeight 8 31 : ℤ) * pairsWide 930 oddCrossLitB4P8N31 +
      zBias 256 930))

/-- The literal of panel `8` of the block `4` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB4P8 :
    (oddCrossPanelLitB4P8 : ℤ) = oddCrossPanelSum 4 8 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB4P8 : ℤ) =
      (gramNodeWeight 8 0 : ℤ) * pairsWide 930 oddCrossLitB4P8N0 +
      (gramNodeWeight 8 1 : ℤ) * pairsWide 930 oddCrossLitB4P8N1 +
      (gramNodeWeight 8 2 : ℤ) * pairsWide 930 oddCrossLitB4P8N2 +
      (gramNodeWeight 8 3 : ℤ) * pairsWide 930 oddCrossLitB4P8N3 +
      (gramNodeWeight 8 4 : ℤ) * pairsWide 930 oddCrossLitB4P8N4 +
      (gramNodeWeight 8 5 : ℤ) * pairsWide 930 oddCrossLitB4P8N5 +
      (gramNodeWeight 8 6 : ℤ) * pairsWide 930 oddCrossLitB4P8N6 +
      (gramNodeWeight 8 7 : ℤ) * pairsWide 930 oddCrossLitB4P8N7 +
      (gramNodeWeight 8 8 : ℤ) * pairsWide 930 oddCrossLitB4P8N8 +
      (gramNodeWeight 8 9 : ℤ) * pairsWide 930 oddCrossLitB4P8N9 +
      (gramNodeWeight 8 10 : ℤ) * pairsWide 930 oddCrossLitB4P8N10 +
      (gramNodeWeight 8 11 : ℤ) * pairsWide 930 oddCrossLitB4P8N11 +
      (gramNodeWeight 8 12 : ℤ) * pairsWide 930 oddCrossLitB4P8N12 +
      (gramNodeWeight 8 13 : ℤ) * pairsWide 930 oddCrossLitB4P8N13 +
      (gramNodeWeight 8 14 : ℤ) * pairsWide 930 oddCrossLitB4P8N14 +
      (gramNodeWeight 8 15 : ℤ) * pairsWide 930 oddCrossLitB4P8N15 +
      (gramNodeWeight 8 16 : ℤ) * pairsWide 930 oddCrossLitB4P8N16 +
      (gramNodeWeight 8 17 : ℤ) * pairsWide 930 oddCrossLitB4P8N17 +
      (gramNodeWeight 8 18 : ℤ) * pairsWide 930 oddCrossLitB4P8N18 +
      (gramNodeWeight 8 19 : ℤ) * pairsWide 930 oddCrossLitB4P8N19 +
      (gramNodeWeight 8 20 : ℤ) * pairsWide 930 oddCrossLitB4P8N20 +
      (gramNodeWeight 8 21 : ℤ) * pairsWide 930 oddCrossLitB4P8N21 +
      (gramNodeWeight 8 22 : ℤ) * pairsWide 930 oddCrossLitB4P8N22 +
      (gramNodeWeight 8 23 : ℤ) * pairsWide 930 oddCrossLitB4P8N23 +
      (gramNodeWeight 8 24 : ℤ) * pairsWide 930 oddCrossLitB4P8N24 +
      (gramNodeWeight 8 25 : ℤ) * pairsWide 930 oddCrossLitB4P8N25 +
      (gramNodeWeight 8 26 : ℤ) * pairsWide 930 oddCrossLitB4P8N26 +
      (gramNodeWeight 8 27 : ℤ) * pairsWide 930 oddCrossLitB4P8N27 +
      (gramNodeWeight 8 28 : ℤ) * pairsWide 930 oddCrossLitB4P8N28 +
      (gramNodeWeight 8 29 : ℤ) * pairsWide 930 oddCrossLitB4P8N29 +
      (gramNodeWeight 8 30 : ℤ) * pairsWide 930 oddCrossLitB4P8N30 +
      (gramNodeWeight 8 31 : ℤ) * pairsWide 930 oddCrossLitB4P8N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB4P8 : ℤ) =
          (gramNodeWeight 8 0 : ℤ) * pairsWide 930 oddCrossLitB4P8N0 +
          (gramNodeWeight 8 1 : ℤ) * pairsWide 930 oddCrossLitB4P8N1 +
          (gramNodeWeight 8 2 : ℤ) * pairsWide 930 oddCrossLitB4P8N2 +
          (gramNodeWeight 8 3 : ℤ) * pairsWide 930 oddCrossLitB4P8N3 +
          (gramNodeWeight 8 4 : ℤ) * pairsWide 930 oddCrossLitB4P8N4 +
          (gramNodeWeight 8 5 : ℤ) * pairsWide 930 oddCrossLitB4P8N5 +
          (gramNodeWeight 8 6 : ℤ) * pairsWide 930 oddCrossLitB4P8N6 +
          (gramNodeWeight 8 7 : ℤ) * pairsWide 930 oddCrossLitB4P8N7 +
          (gramNodeWeight 8 8 : ℤ) * pairsWide 930 oddCrossLitB4P8N8 +
          (gramNodeWeight 8 9 : ℤ) * pairsWide 930 oddCrossLitB4P8N9 +
          (gramNodeWeight 8 10 : ℤ) * pairsWide 930 oddCrossLitB4P8N10 +
          (gramNodeWeight 8 11 : ℤ) * pairsWide 930 oddCrossLitB4P8N11 +
          (gramNodeWeight 8 12 : ℤ) * pairsWide 930 oddCrossLitB4P8N12 +
          (gramNodeWeight 8 13 : ℤ) * pairsWide 930 oddCrossLitB4P8N13 +
          (gramNodeWeight 8 14 : ℤ) * pairsWide 930 oddCrossLitB4P8N14 +
          (gramNodeWeight 8 15 : ℤ) * pairsWide 930 oddCrossLitB4P8N15 +
          (gramNodeWeight 8 16 : ℤ) * pairsWide 930 oddCrossLitB4P8N16 +
          (gramNodeWeight 8 17 : ℤ) * pairsWide 930 oddCrossLitB4P8N17 +
          (gramNodeWeight 8 18 : ℤ) * pairsWide 930 oddCrossLitB4P8N18 +
          (gramNodeWeight 8 19 : ℤ) * pairsWide 930 oddCrossLitB4P8N19 +
          (gramNodeWeight 8 20 : ℤ) * pairsWide 930 oddCrossLitB4P8N20 +
          (gramNodeWeight 8 21 : ℤ) * pairsWide 930 oddCrossLitB4P8N21 +
          (gramNodeWeight 8 22 : ℤ) * pairsWide 930 oddCrossLitB4P8N22 +
          (gramNodeWeight 8 23 : ℤ) * pairsWide 930 oddCrossLitB4P8N23 +
          (gramNodeWeight 8 24 : ℤ) * pairsWide 930 oddCrossLitB4P8N24 +
          (gramNodeWeight 8 25 : ℤ) * pairsWide 930 oddCrossLitB4P8N25 +
          (gramNodeWeight 8 26 : ℤ) * pairsWide 930 oddCrossLitB4P8N26 +
          (gramNodeWeight 8 27 : ℤ) * pairsWide 930 oddCrossLitB4P8N27 +
          (gramNodeWeight 8 28 : ℤ) * pairsWide 930 oddCrossLitB4P8N28 +
          (gramNodeWeight 8 29 : ℤ) * pairsWide 930 oddCrossLitB4P8N29 +
          (gramNodeWeight 8 30 : ℤ) * pairsWide 930 oddCrossLitB4P8N30 +
          (gramNodeWeight 8 31 : ℤ) * pairsWide 930 oddCrossLitB4P8N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB4P8N0.1, oddCrossB4P8N1.1, oddCrossB4P8N2.1,
    oddCrossB4P8N3.1, oddCrossB4P8N4.1, oddCrossB4P8N5.1,
    oddCrossB4P8N6.1, oddCrossB4P8N7.1, oddCrossB4P8N8.1,
    oddCrossB4P8N9.1, oddCrossB4P8N10.1, oddCrossB4P8N11.1,
    oddCrossB4P8N12.1, oddCrossB4P8N13.1, oddCrossB4P8N14.1,
    oddCrossB4P8N15.1, oddCrossB4P8N16.1, oddCrossB4P8N17.1,
    oddCrossB4P8N18.1, oddCrossB4P8N19.1, oddCrossB4P8N20.1,
    oddCrossB4P8N21.1, oddCrossB4P8N22.1, oddCrossB4P8N23.1,
    oddCrossB4P8N24.1, oddCrossB4P8N25.1, oddCrossB4P8N26.1,
    oddCrossB4P8N27.1, oddCrossB4P8N28.1, oddCrossB4P8N29.1,
    oddCrossB4P8N30.1, oddCrossB4P8N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
