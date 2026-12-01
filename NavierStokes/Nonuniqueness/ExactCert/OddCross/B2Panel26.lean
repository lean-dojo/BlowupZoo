/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P26A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P26B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P26A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P26B

/-!
# The kernel of the cross pairs of the block `2` on panel `26`

## Motivation

What do the `32` nodes of panel `26` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `10` to `14`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB2P26`, `oddCrossAbsB2P26` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB2P26`, `oddCrossPanelB2P26` (one example): the literal is
  `oddCrossPanelSum 2 26` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B2P26A.lean` and `B2P26B.lean`. `B2Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `26` the output of `oddCrossOut 2` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB2P26 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 2 26 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB2P26N0, oddCrossFlagB2P26N1, oddCrossFlagB2P26N2,
    oddCrossFlagB2P26N3, oddCrossFlagB2P26N4, oddCrossFlagB2P26N5,
    oddCrossFlagB2P26N6, oddCrossFlagB2P26N7, oddCrossFlagB2P26N8,
    oddCrossFlagB2P26N9, oddCrossFlagB2P26N10, oddCrossFlagB2P26N11,
    oddCrossFlagB2P26N12, oddCrossFlagB2P26N13, oddCrossFlagB2P26N14,
    oddCrossFlagB2P26N15, oddCrossFlagB2P26N16, oddCrossFlagB2P26N17,
    oddCrossFlagB2P26N18, oddCrossFlagB2P26N19, oddCrossFlagB2P26N20,
    oddCrossFlagB2P26N21, oddCrossFlagB2P26N22, oddCrossFlagB2P26N23,
    oddCrossFlagB2P26N24, oddCrossFlagB2P26N25, oddCrossFlagB2P26N26,
    oddCrossFlagB2P26N27, oddCrossFlagB2P26N28, oddCrossFlagB2P26N29,
    oddCrossFlagB2P26N30, oddCrossFlagB2P26N31]

/-- At all `32` nodes of panel `26` the sums of the coefficients of the table rows of the five
stored fields of the block `2` pass their test. -/
theorem oddCrossAbsB2P26 : ∀ i < 32, oddCrossAbsOk 2 26 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB2P26N0.2, oddCrossB2P26N1.2, oddCrossB2P26N2.2,
    oddCrossB2P26N3.2, oddCrossB2P26N4.2, oddCrossB2P26N5.2,
    oddCrossB2P26N6.2, oddCrossB2P26N7.2, oddCrossB2P26N8.2,
    oddCrossB2P26N9.2, oddCrossB2P26N10.2, oddCrossB2P26N11.2,
    oddCrossB2P26N12.2, oddCrossB2P26N13.2, oddCrossB2P26N14.2,
    oddCrossB2P26N15.2, oddCrossB2P26N16.2, oddCrossB2P26N17.2,
    oddCrossB2P26N18.2, oddCrossB2P26N19.2, oddCrossB2P26N20.2,
    oddCrossB2P26N21.2, oddCrossB2P26N22.2, oddCrossB2P26N23.2,
    oddCrossB2P26N24.2, oddCrossB2P26N25.2, oddCrossB2P26N26.2,
    oddCrossB2P26N27.2, oddCrossB2P26N28.2, oddCrossB2P26N29.2,
    oddCrossB2P26N30.2, oddCrossB2P26N31.2]

/-- The pair rows of the `32` nodes of panel `26` of the block `2` with the node weights, plus
the bias. -/
def oddCrossPanelLitB2P26 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 26 0 : ℤ) * pairsWide 930 oddCrossLitB2P26N0 +
      (gramNodeWeight 26 1 : ℤ) * pairsWide 930 oddCrossLitB2P26N1 +
      (gramNodeWeight 26 2 : ℤ) * pairsWide 930 oddCrossLitB2P26N2 +
      (gramNodeWeight 26 3 : ℤ) * pairsWide 930 oddCrossLitB2P26N3 +
      (gramNodeWeight 26 4 : ℤ) * pairsWide 930 oddCrossLitB2P26N4 +
      (gramNodeWeight 26 5 : ℤ) * pairsWide 930 oddCrossLitB2P26N5 +
      (gramNodeWeight 26 6 : ℤ) * pairsWide 930 oddCrossLitB2P26N6 +
      (gramNodeWeight 26 7 : ℤ) * pairsWide 930 oddCrossLitB2P26N7 +
      (gramNodeWeight 26 8 : ℤ) * pairsWide 930 oddCrossLitB2P26N8 +
      (gramNodeWeight 26 9 : ℤ) * pairsWide 930 oddCrossLitB2P26N9 +
      (gramNodeWeight 26 10 : ℤ) * pairsWide 930 oddCrossLitB2P26N10 +
      (gramNodeWeight 26 11 : ℤ) * pairsWide 930 oddCrossLitB2P26N11 +
      (gramNodeWeight 26 12 : ℤ) * pairsWide 930 oddCrossLitB2P26N12 +
      (gramNodeWeight 26 13 : ℤ) * pairsWide 930 oddCrossLitB2P26N13 +
      (gramNodeWeight 26 14 : ℤ) * pairsWide 930 oddCrossLitB2P26N14 +
      (gramNodeWeight 26 15 : ℤ) * pairsWide 930 oddCrossLitB2P26N15 +
      (gramNodeWeight 26 16 : ℤ) * pairsWide 930 oddCrossLitB2P26N16 +
      (gramNodeWeight 26 17 : ℤ) * pairsWide 930 oddCrossLitB2P26N17 +
      (gramNodeWeight 26 18 : ℤ) * pairsWide 930 oddCrossLitB2P26N18 +
      (gramNodeWeight 26 19 : ℤ) * pairsWide 930 oddCrossLitB2P26N19 +
      (gramNodeWeight 26 20 : ℤ) * pairsWide 930 oddCrossLitB2P26N20 +
      (gramNodeWeight 26 21 : ℤ) * pairsWide 930 oddCrossLitB2P26N21 +
      (gramNodeWeight 26 22 : ℤ) * pairsWide 930 oddCrossLitB2P26N22 +
      (gramNodeWeight 26 23 : ℤ) * pairsWide 930 oddCrossLitB2P26N23 +
      (gramNodeWeight 26 24 : ℤ) * pairsWide 930 oddCrossLitB2P26N24 +
      (gramNodeWeight 26 25 : ℤ) * pairsWide 930 oddCrossLitB2P26N25 +
      (gramNodeWeight 26 26 : ℤ) * pairsWide 930 oddCrossLitB2P26N26 +
      (gramNodeWeight 26 27 : ℤ) * pairsWide 930 oddCrossLitB2P26N27 +
      (gramNodeWeight 26 28 : ℤ) * pairsWide 930 oddCrossLitB2P26N28 +
      (gramNodeWeight 26 29 : ℤ) * pairsWide 930 oddCrossLitB2P26N29 +
      (gramNodeWeight 26 30 : ℤ) * pairsWide 930 oddCrossLitB2P26N30 +
      (gramNodeWeight 26 31 : ℤ) * pairsWide 930 oddCrossLitB2P26N31 +
      zBias 256 930))

/-- The literal of panel `26` of the block `2` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB2P26 :
    (oddCrossPanelLitB2P26 : ℤ) = oddCrossPanelSum 2 26 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB2P26 : ℤ) =
      (gramNodeWeight 26 0 : ℤ) * pairsWide 930 oddCrossLitB2P26N0 +
      (gramNodeWeight 26 1 : ℤ) * pairsWide 930 oddCrossLitB2P26N1 +
      (gramNodeWeight 26 2 : ℤ) * pairsWide 930 oddCrossLitB2P26N2 +
      (gramNodeWeight 26 3 : ℤ) * pairsWide 930 oddCrossLitB2P26N3 +
      (gramNodeWeight 26 4 : ℤ) * pairsWide 930 oddCrossLitB2P26N4 +
      (gramNodeWeight 26 5 : ℤ) * pairsWide 930 oddCrossLitB2P26N5 +
      (gramNodeWeight 26 6 : ℤ) * pairsWide 930 oddCrossLitB2P26N6 +
      (gramNodeWeight 26 7 : ℤ) * pairsWide 930 oddCrossLitB2P26N7 +
      (gramNodeWeight 26 8 : ℤ) * pairsWide 930 oddCrossLitB2P26N8 +
      (gramNodeWeight 26 9 : ℤ) * pairsWide 930 oddCrossLitB2P26N9 +
      (gramNodeWeight 26 10 : ℤ) * pairsWide 930 oddCrossLitB2P26N10 +
      (gramNodeWeight 26 11 : ℤ) * pairsWide 930 oddCrossLitB2P26N11 +
      (gramNodeWeight 26 12 : ℤ) * pairsWide 930 oddCrossLitB2P26N12 +
      (gramNodeWeight 26 13 : ℤ) * pairsWide 930 oddCrossLitB2P26N13 +
      (gramNodeWeight 26 14 : ℤ) * pairsWide 930 oddCrossLitB2P26N14 +
      (gramNodeWeight 26 15 : ℤ) * pairsWide 930 oddCrossLitB2P26N15 +
      (gramNodeWeight 26 16 : ℤ) * pairsWide 930 oddCrossLitB2P26N16 +
      (gramNodeWeight 26 17 : ℤ) * pairsWide 930 oddCrossLitB2P26N17 +
      (gramNodeWeight 26 18 : ℤ) * pairsWide 930 oddCrossLitB2P26N18 +
      (gramNodeWeight 26 19 : ℤ) * pairsWide 930 oddCrossLitB2P26N19 +
      (gramNodeWeight 26 20 : ℤ) * pairsWide 930 oddCrossLitB2P26N20 +
      (gramNodeWeight 26 21 : ℤ) * pairsWide 930 oddCrossLitB2P26N21 +
      (gramNodeWeight 26 22 : ℤ) * pairsWide 930 oddCrossLitB2P26N22 +
      (gramNodeWeight 26 23 : ℤ) * pairsWide 930 oddCrossLitB2P26N23 +
      (gramNodeWeight 26 24 : ℤ) * pairsWide 930 oddCrossLitB2P26N24 +
      (gramNodeWeight 26 25 : ℤ) * pairsWide 930 oddCrossLitB2P26N25 +
      (gramNodeWeight 26 26 : ℤ) * pairsWide 930 oddCrossLitB2P26N26 +
      (gramNodeWeight 26 27 : ℤ) * pairsWide 930 oddCrossLitB2P26N27 +
      (gramNodeWeight 26 28 : ℤ) * pairsWide 930 oddCrossLitB2P26N28 +
      (gramNodeWeight 26 29 : ℤ) * pairsWide 930 oddCrossLitB2P26N29 +
      (gramNodeWeight 26 30 : ℤ) * pairsWide 930 oddCrossLitB2P26N30 +
      (gramNodeWeight 26 31 : ℤ) * pairsWide 930 oddCrossLitB2P26N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB2P26 : ℤ) =
          (gramNodeWeight 26 0 : ℤ) * pairsWide 930 oddCrossLitB2P26N0 +
          (gramNodeWeight 26 1 : ℤ) * pairsWide 930 oddCrossLitB2P26N1 +
          (gramNodeWeight 26 2 : ℤ) * pairsWide 930 oddCrossLitB2P26N2 +
          (gramNodeWeight 26 3 : ℤ) * pairsWide 930 oddCrossLitB2P26N3 +
          (gramNodeWeight 26 4 : ℤ) * pairsWide 930 oddCrossLitB2P26N4 +
          (gramNodeWeight 26 5 : ℤ) * pairsWide 930 oddCrossLitB2P26N5 +
          (gramNodeWeight 26 6 : ℤ) * pairsWide 930 oddCrossLitB2P26N6 +
          (gramNodeWeight 26 7 : ℤ) * pairsWide 930 oddCrossLitB2P26N7 +
          (gramNodeWeight 26 8 : ℤ) * pairsWide 930 oddCrossLitB2P26N8 +
          (gramNodeWeight 26 9 : ℤ) * pairsWide 930 oddCrossLitB2P26N9 +
          (gramNodeWeight 26 10 : ℤ) * pairsWide 930 oddCrossLitB2P26N10 +
          (gramNodeWeight 26 11 : ℤ) * pairsWide 930 oddCrossLitB2P26N11 +
          (gramNodeWeight 26 12 : ℤ) * pairsWide 930 oddCrossLitB2P26N12 +
          (gramNodeWeight 26 13 : ℤ) * pairsWide 930 oddCrossLitB2P26N13 +
          (gramNodeWeight 26 14 : ℤ) * pairsWide 930 oddCrossLitB2P26N14 +
          (gramNodeWeight 26 15 : ℤ) * pairsWide 930 oddCrossLitB2P26N15 +
          (gramNodeWeight 26 16 : ℤ) * pairsWide 930 oddCrossLitB2P26N16 +
          (gramNodeWeight 26 17 : ℤ) * pairsWide 930 oddCrossLitB2P26N17 +
          (gramNodeWeight 26 18 : ℤ) * pairsWide 930 oddCrossLitB2P26N18 +
          (gramNodeWeight 26 19 : ℤ) * pairsWide 930 oddCrossLitB2P26N19 +
          (gramNodeWeight 26 20 : ℤ) * pairsWide 930 oddCrossLitB2P26N20 +
          (gramNodeWeight 26 21 : ℤ) * pairsWide 930 oddCrossLitB2P26N21 +
          (gramNodeWeight 26 22 : ℤ) * pairsWide 930 oddCrossLitB2P26N22 +
          (gramNodeWeight 26 23 : ℤ) * pairsWide 930 oddCrossLitB2P26N23 +
          (gramNodeWeight 26 24 : ℤ) * pairsWide 930 oddCrossLitB2P26N24 +
          (gramNodeWeight 26 25 : ℤ) * pairsWide 930 oddCrossLitB2P26N25 +
          (gramNodeWeight 26 26 : ℤ) * pairsWide 930 oddCrossLitB2P26N26 +
          (gramNodeWeight 26 27 : ℤ) * pairsWide 930 oddCrossLitB2P26N27 +
          (gramNodeWeight 26 28 : ℤ) * pairsWide 930 oddCrossLitB2P26N28 +
          (gramNodeWeight 26 29 : ℤ) * pairsWide 930 oddCrossLitB2P26N29 +
          (gramNodeWeight 26 30 : ℤ) * pairsWide 930 oddCrossLitB2P26N30 +
          (gramNodeWeight 26 31 : ℤ) * pairsWide 930 oddCrossLitB2P26N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB2P26N0.1, oddCrossB2P26N1.1, oddCrossB2P26N2.1,
    oddCrossB2P26N3.1, oddCrossB2P26N4.1, oddCrossB2P26N5.1,
    oddCrossB2P26N6.1, oddCrossB2P26N7.1, oddCrossB2P26N8.1,
    oddCrossB2P26N9.1, oddCrossB2P26N10.1, oddCrossB2P26N11.1,
    oddCrossB2P26N12.1, oddCrossB2P26N13.1, oddCrossB2P26N14.1,
    oddCrossB2P26N15.1, oddCrossB2P26N16.1, oddCrossB2P26N17.1,
    oddCrossB2P26N18.1, oddCrossB2P26N19.1, oddCrossB2P26N20.1,
    oddCrossB2P26N21.1, oddCrossB2P26N22.1, oddCrossB2P26N23.1,
    oddCrossB2P26N24.1, oddCrossB2P26N25.1, oddCrossB2P26N26.1,
    oddCrossB2P26N27.1, oddCrossB2P26N28.1, oddCrossB2P26N29.1,
    oddCrossB2P26N30.1, oddCrossB2P26N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
