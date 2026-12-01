/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P38A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P38B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P38A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P38B

/-!
# The kernel of the cross pairs of the block `2` on panel `38`

## Motivation

What do the `32` nodes of panel `38` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `10` to `14`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB2P38`, `oddCrossAbsB2P38` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB2P38`, `oddCrossPanelB2P38` (one example): the literal is
  `oddCrossPanelSum 2 38` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B2P38A.lean` and `B2P38B.lean`. `B2Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `38` the output of `oddCrossOut 2` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB2P38 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 2 38 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB2P38N0, oddCrossFlagB2P38N1, oddCrossFlagB2P38N2,
    oddCrossFlagB2P38N3, oddCrossFlagB2P38N4, oddCrossFlagB2P38N5,
    oddCrossFlagB2P38N6, oddCrossFlagB2P38N7, oddCrossFlagB2P38N8,
    oddCrossFlagB2P38N9, oddCrossFlagB2P38N10, oddCrossFlagB2P38N11,
    oddCrossFlagB2P38N12, oddCrossFlagB2P38N13, oddCrossFlagB2P38N14,
    oddCrossFlagB2P38N15, oddCrossFlagB2P38N16, oddCrossFlagB2P38N17,
    oddCrossFlagB2P38N18, oddCrossFlagB2P38N19, oddCrossFlagB2P38N20,
    oddCrossFlagB2P38N21, oddCrossFlagB2P38N22, oddCrossFlagB2P38N23,
    oddCrossFlagB2P38N24, oddCrossFlagB2P38N25, oddCrossFlagB2P38N26,
    oddCrossFlagB2P38N27, oddCrossFlagB2P38N28, oddCrossFlagB2P38N29,
    oddCrossFlagB2P38N30, oddCrossFlagB2P38N31]

/-- At all `32` nodes of panel `38` the sums of the coefficients of the table rows of the five
stored fields of the block `2` pass their test. -/
theorem oddCrossAbsB2P38 : ∀ i < 32, oddCrossAbsOk 2 38 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB2P38N0.2, oddCrossB2P38N1.2, oddCrossB2P38N2.2,
    oddCrossB2P38N3.2, oddCrossB2P38N4.2, oddCrossB2P38N5.2,
    oddCrossB2P38N6.2, oddCrossB2P38N7.2, oddCrossB2P38N8.2,
    oddCrossB2P38N9.2, oddCrossB2P38N10.2, oddCrossB2P38N11.2,
    oddCrossB2P38N12.2, oddCrossB2P38N13.2, oddCrossB2P38N14.2,
    oddCrossB2P38N15.2, oddCrossB2P38N16.2, oddCrossB2P38N17.2,
    oddCrossB2P38N18.2, oddCrossB2P38N19.2, oddCrossB2P38N20.2,
    oddCrossB2P38N21.2, oddCrossB2P38N22.2, oddCrossB2P38N23.2,
    oddCrossB2P38N24.2, oddCrossB2P38N25.2, oddCrossB2P38N26.2,
    oddCrossB2P38N27.2, oddCrossB2P38N28.2, oddCrossB2P38N29.2,
    oddCrossB2P38N30.2, oddCrossB2P38N31.2]

/-- The pair rows of the `32` nodes of panel `38` of the block `2` with the node weights, plus
the bias. -/
def oddCrossPanelLitB2P38 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 38 0 : ℤ) * pairsWide 930 oddCrossLitB2P38N0 +
      (gramNodeWeight 38 1 : ℤ) * pairsWide 930 oddCrossLitB2P38N1 +
      (gramNodeWeight 38 2 : ℤ) * pairsWide 930 oddCrossLitB2P38N2 +
      (gramNodeWeight 38 3 : ℤ) * pairsWide 930 oddCrossLitB2P38N3 +
      (gramNodeWeight 38 4 : ℤ) * pairsWide 930 oddCrossLitB2P38N4 +
      (gramNodeWeight 38 5 : ℤ) * pairsWide 930 oddCrossLitB2P38N5 +
      (gramNodeWeight 38 6 : ℤ) * pairsWide 930 oddCrossLitB2P38N6 +
      (gramNodeWeight 38 7 : ℤ) * pairsWide 930 oddCrossLitB2P38N7 +
      (gramNodeWeight 38 8 : ℤ) * pairsWide 930 oddCrossLitB2P38N8 +
      (gramNodeWeight 38 9 : ℤ) * pairsWide 930 oddCrossLitB2P38N9 +
      (gramNodeWeight 38 10 : ℤ) * pairsWide 930 oddCrossLitB2P38N10 +
      (gramNodeWeight 38 11 : ℤ) * pairsWide 930 oddCrossLitB2P38N11 +
      (gramNodeWeight 38 12 : ℤ) * pairsWide 930 oddCrossLitB2P38N12 +
      (gramNodeWeight 38 13 : ℤ) * pairsWide 930 oddCrossLitB2P38N13 +
      (gramNodeWeight 38 14 : ℤ) * pairsWide 930 oddCrossLitB2P38N14 +
      (gramNodeWeight 38 15 : ℤ) * pairsWide 930 oddCrossLitB2P38N15 +
      (gramNodeWeight 38 16 : ℤ) * pairsWide 930 oddCrossLitB2P38N16 +
      (gramNodeWeight 38 17 : ℤ) * pairsWide 930 oddCrossLitB2P38N17 +
      (gramNodeWeight 38 18 : ℤ) * pairsWide 930 oddCrossLitB2P38N18 +
      (gramNodeWeight 38 19 : ℤ) * pairsWide 930 oddCrossLitB2P38N19 +
      (gramNodeWeight 38 20 : ℤ) * pairsWide 930 oddCrossLitB2P38N20 +
      (gramNodeWeight 38 21 : ℤ) * pairsWide 930 oddCrossLitB2P38N21 +
      (gramNodeWeight 38 22 : ℤ) * pairsWide 930 oddCrossLitB2P38N22 +
      (gramNodeWeight 38 23 : ℤ) * pairsWide 930 oddCrossLitB2P38N23 +
      (gramNodeWeight 38 24 : ℤ) * pairsWide 930 oddCrossLitB2P38N24 +
      (gramNodeWeight 38 25 : ℤ) * pairsWide 930 oddCrossLitB2P38N25 +
      (gramNodeWeight 38 26 : ℤ) * pairsWide 930 oddCrossLitB2P38N26 +
      (gramNodeWeight 38 27 : ℤ) * pairsWide 930 oddCrossLitB2P38N27 +
      (gramNodeWeight 38 28 : ℤ) * pairsWide 930 oddCrossLitB2P38N28 +
      (gramNodeWeight 38 29 : ℤ) * pairsWide 930 oddCrossLitB2P38N29 +
      (gramNodeWeight 38 30 : ℤ) * pairsWide 930 oddCrossLitB2P38N30 +
      (gramNodeWeight 38 31 : ℤ) * pairsWide 930 oddCrossLitB2P38N31 +
      zBias 256 930))

/-- The literal of panel `38` of the block `2` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB2P38 :
    (oddCrossPanelLitB2P38 : ℤ) = oddCrossPanelSum 2 38 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB2P38 : ℤ) =
      (gramNodeWeight 38 0 : ℤ) * pairsWide 930 oddCrossLitB2P38N0 +
      (gramNodeWeight 38 1 : ℤ) * pairsWide 930 oddCrossLitB2P38N1 +
      (gramNodeWeight 38 2 : ℤ) * pairsWide 930 oddCrossLitB2P38N2 +
      (gramNodeWeight 38 3 : ℤ) * pairsWide 930 oddCrossLitB2P38N3 +
      (gramNodeWeight 38 4 : ℤ) * pairsWide 930 oddCrossLitB2P38N4 +
      (gramNodeWeight 38 5 : ℤ) * pairsWide 930 oddCrossLitB2P38N5 +
      (gramNodeWeight 38 6 : ℤ) * pairsWide 930 oddCrossLitB2P38N6 +
      (gramNodeWeight 38 7 : ℤ) * pairsWide 930 oddCrossLitB2P38N7 +
      (gramNodeWeight 38 8 : ℤ) * pairsWide 930 oddCrossLitB2P38N8 +
      (gramNodeWeight 38 9 : ℤ) * pairsWide 930 oddCrossLitB2P38N9 +
      (gramNodeWeight 38 10 : ℤ) * pairsWide 930 oddCrossLitB2P38N10 +
      (gramNodeWeight 38 11 : ℤ) * pairsWide 930 oddCrossLitB2P38N11 +
      (gramNodeWeight 38 12 : ℤ) * pairsWide 930 oddCrossLitB2P38N12 +
      (gramNodeWeight 38 13 : ℤ) * pairsWide 930 oddCrossLitB2P38N13 +
      (gramNodeWeight 38 14 : ℤ) * pairsWide 930 oddCrossLitB2P38N14 +
      (gramNodeWeight 38 15 : ℤ) * pairsWide 930 oddCrossLitB2P38N15 +
      (gramNodeWeight 38 16 : ℤ) * pairsWide 930 oddCrossLitB2P38N16 +
      (gramNodeWeight 38 17 : ℤ) * pairsWide 930 oddCrossLitB2P38N17 +
      (gramNodeWeight 38 18 : ℤ) * pairsWide 930 oddCrossLitB2P38N18 +
      (gramNodeWeight 38 19 : ℤ) * pairsWide 930 oddCrossLitB2P38N19 +
      (gramNodeWeight 38 20 : ℤ) * pairsWide 930 oddCrossLitB2P38N20 +
      (gramNodeWeight 38 21 : ℤ) * pairsWide 930 oddCrossLitB2P38N21 +
      (gramNodeWeight 38 22 : ℤ) * pairsWide 930 oddCrossLitB2P38N22 +
      (gramNodeWeight 38 23 : ℤ) * pairsWide 930 oddCrossLitB2P38N23 +
      (gramNodeWeight 38 24 : ℤ) * pairsWide 930 oddCrossLitB2P38N24 +
      (gramNodeWeight 38 25 : ℤ) * pairsWide 930 oddCrossLitB2P38N25 +
      (gramNodeWeight 38 26 : ℤ) * pairsWide 930 oddCrossLitB2P38N26 +
      (gramNodeWeight 38 27 : ℤ) * pairsWide 930 oddCrossLitB2P38N27 +
      (gramNodeWeight 38 28 : ℤ) * pairsWide 930 oddCrossLitB2P38N28 +
      (gramNodeWeight 38 29 : ℤ) * pairsWide 930 oddCrossLitB2P38N29 +
      (gramNodeWeight 38 30 : ℤ) * pairsWide 930 oddCrossLitB2P38N30 +
      (gramNodeWeight 38 31 : ℤ) * pairsWide 930 oddCrossLitB2P38N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB2P38 : ℤ) =
          (gramNodeWeight 38 0 : ℤ) * pairsWide 930 oddCrossLitB2P38N0 +
          (gramNodeWeight 38 1 : ℤ) * pairsWide 930 oddCrossLitB2P38N1 +
          (gramNodeWeight 38 2 : ℤ) * pairsWide 930 oddCrossLitB2P38N2 +
          (gramNodeWeight 38 3 : ℤ) * pairsWide 930 oddCrossLitB2P38N3 +
          (gramNodeWeight 38 4 : ℤ) * pairsWide 930 oddCrossLitB2P38N4 +
          (gramNodeWeight 38 5 : ℤ) * pairsWide 930 oddCrossLitB2P38N5 +
          (gramNodeWeight 38 6 : ℤ) * pairsWide 930 oddCrossLitB2P38N6 +
          (gramNodeWeight 38 7 : ℤ) * pairsWide 930 oddCrossLitB2P38N7 +
          (gramNodeWeight 38 8 : ℤ) * pairsWide 930 oddCrossLitB2P38N8 +
          (gramNodeWeight 38 9 : ℤ) * pairsWide 930 oddCrossLitB2P38N9 +
          (gramNodeWeight 38 10 : ℤ) * pairsWide 930 oddCrossLitB2P38N10 +
          (gramNodeWeight 38 11 : ℤ) * pairsWide 930 oddCrossLitB2P38N11 +
          (gramNodeWeight 38 12 : ℤ) * pairsWide 930 oddCrossLitB2P38N12 +
          (gramNodeWeight 38 13 : ℤ) * pairsWide 930 oddCrossLitB2P38N13 +
          (gramNodeWeight 38 14 : ℤ) * pairsWide 930 oddCrossLitB2P38N14 +
          (gramNodeWeight 38 15 : ℤ) * pairsWide 930 oddCrossLitB2P38N15 +
          (gramNodeWeight 38 16 : ℤ) * pairsWide 930 oddCrossLitB2P38N16 +
          (gramNodeWeight 38 17 : ℤ) * pairsWide 930 oddCrossLitB2P38N17 +
          (gramNodeWeight 38 18 : ℤ) * pairsWide 930 oddCrossLitB2P38N18 +
          (gramNodeWeight 38 19 : ℤ) * pairsWide 930 oddCrossLitB2P38N19 +
          (gramNodeWeight 38 20 : ℤ) * pairsWide 930 oddCrossLitB2P38N20 +
          (gramNodeWeight 38 21 : ℤ) * pairsWide 930 oddCrossLitB2P38N21 +
          (gramNodeWeight 38 22 : ℤ) * pairsWide 930 oddCrossLitB2P38N22 +
          (gramNodeWeight 38 23 : ℤ) * pairsWide 930 oddCrossLitB2P38N23 +
          (gramNodeWeight 38 24 : ℤ) * pairsWide 930 oddCrossLitB2P38N24 +
          (gramNodeWeight 38 25 : ℤ) * pairsWide 930 oddCrossLitB2P38N25 +
          (gramNodeWeight 38 26 : ℤ) * pairsWide 930 oddCrossLitB2P38N26 +
          (gramNodeWeight 38 27 : ℤ) * pairsWide 930 oddCrossLitB2P38N27 +
          (gramNodeWeight 38 28 : ℤ) * pairsWide 930 oddCrossLitB2P38N28 +
          (gramNodeWeight 38 29 : ℤ) * pairsWide 930 oddCrossLitB2P38N29 +
          (gramNodeWeight 38 30 : ℤ) * pairsWide 930 oddCrossLitB2P38N30 +
          (gramNodeWeight 38 31 : ℤ) * pairsWide 930 oddCrossLitB2P38N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB2P38N0.1, oddCrossB2P38N1.1, oddCrossB2P38N2.1,
    oddCrossB2P38N3.1, oddCrossB2P38N4.1, oddCrossB2P38N5.1,
    oddCrossB2P38N6.1, oddCrossB2P38N7.1, oddCrossB2P38N8.1,
    oddCrossB2P38N9.1, oddCrossB2P38N10.1, oddCrossB2P38N11.1,
    oddCrossB2P38N12.1, oddCrossB2P38N13.1, oddCrossB2P38N14.1,
    oddCrossB2P38N15.1, oddCrossB2P38N16.1, oddCrossB2P38N17.1,
    oddCrossB2P38N18.1, oddCrossB2P38N19.1, oddCrossB2P38N20.1,
    oddCrossB2P38N21.1, oddCrossB2P38N22.1, oddCrossB2P38N23.1,
    oddCrossB2P38N24.1, oddCrossB2P38N25.1, oddCrossB2P38N26.1,
    oddCrossB2P38N27.1, oddCrossB2P38N28.1, oddCrossB2P38N29.1,
    oddCrossB2P38N30.1, oddCrossB2P38N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
