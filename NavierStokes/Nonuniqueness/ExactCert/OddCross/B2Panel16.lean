/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P16A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P16B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P16A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P16B

/-!
# The kernel of the cross pairs of the block `2` on panel `16`

## Motivation

What do the `32` nodes of panel `16` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `10` to `14`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB2P16`, `oddCrossAbsB2P16` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB2P16`, `oddCrossPanelB2P16` (one example): the literal is
  `oddCrossPanelSum 2 16` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B2P16A.lean` and `B2P16B.lean`. `B2Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `16` the output of `oddCrossOut 2` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB2P16 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 2 16 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB2P16N0, oddCrossFlagB2P16N1, oddCrossFlagB2P16N2,
    oddCrossFlagB2P16N3, oddCrossFlagB2P16N4, oddCrossFlagB2P16N5,
    oddCrossFlagB2P16N6, oddCrossFlagB2P16N7, oddCrossFlagB2P16N8,
    oddCrossFlagB2P16N9, oddCrossFlagB2P16N10, oddCrossFlagB2P16N11,
    oddCrossFlagB2P16N12, oddCrossFlagB2P16N13, oddCrossFlagB2P16N14,
    oddCrossFlagB2P16N15, oddCrossFlagB2P16N16, oddCrossFlagB2P16N17,
    oddCrossFlagB2P16N18, oddCrossFlagB2P16N19, oddCrossFlagB2P16N20,
    oddCrossFlagB2P16N21, oddCrossFlagB2P16N22, oddCrossFlagB2P16N23,
    oddCrossFlagB2P16N24, oddCrossFlagB2P16N25, oddCrossFlagB2P16N26,
    oddCrossFlagB2P16N27, oddCrossFlagB2P16N28, oddCrossFlagB2P16N29,
    oddCrossFlagB2P16N30, oddCrossFlagB2P16N31]

/-- At all `32` nodes of panel `16` the sums of the coefficients of the table rows of the five
stored fields of the block `2` pass their test. -/
theorem oddCrossAbsB2P16 : ∀ i < 32, oddCrossAbsOk 2 16 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB2P16N0.2, oddCrossB2P16N1.2, oddCrossB2P16N2.2,
    oddCrossB2P16N3.2, oddCrossB2P16N4.2, oddCrossB2P16N5.2,
    oddCrossB2P16N6.2, oddCrossB2P16N7.2, oddCrossB2P16N8.2,
    oddCrossB2P16N9.2, oddCrossB2P16N10.2, oddCrossB2P16N11.2,
    oddCrossB2P16N12.2, oddCrossB2P16N13.2, oddCrossB2P16N14.2,
    oddCrossB2P16N15.2, oddCrossB2P16N16.2, oddCrossB2P16N17.2,
    oddCrossB2P16N18.2, oddCrossB2P16N19.2, oddCrossB2P16N20.2,
    oddCrossB2P16N21.2, oddCrossB2P16N22.2, oddCrossB2P16N23.2,
    oddCrossB2P16N24.2, oddCrossB2P16N25.2, oddCrossB2P16N26.2,
    oddCrossB2P16N27.2, oddCrossB2P16N28.2, oddCrossB2P16N29.2,
    oddCrossB2P16N30.2, oddCrossB2P16N31.2]

/-- The pair rows of the `32` nodes of panel `16` of the block `2` with the node weights, plus
the bias. -/
def oddCrossPanelLitB2P16 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 16 0 : ℤ) * pairsWide 930 oddCrossLitB2P16N0 +
      (gramNodeWeight 16 1 : ℤ) * pairsWide 930 oddCrossLitB2P16N1 +
      (gramNodeWeight 16 2 : ℤ) * pairsWide 930 oddCrossLitB2P16N2 +
      (gramNodeWeight 16 3 : ℤ) * pairsWide 930 oddCrossLitB2P16N3 +
      (gramNodeWeight 16 4 : ℤ) * pairsWide 930 oddCrossLitB2P16N4 +
      (gramNodeWeight 16 5 : ℤ) * pairsWide 930 oddCrossLitB2P16N5 +
      (gramNodeWeight 16 6 : ℤ) * pairsWide 930 oddCrossLitB2P16N6 +
      (gramNodeWeight 16 7 : ℤ) * pairsWide 930 oddCrossLitB2P16N7 +
      (gramNodeWeight 16 8 : ℤ) * pairsWide 930 oddCrossLitB2P16N8 +
      (gramNodeWeight 16 9 : ℤ) * pairsWide 930 oddCrossLitB2P16N9 +
      (gramNodeWeight 16 10 : ℤ) * pairsWide 930 oddCrossLitB2P16N10 +
      (gramNodeWeight 16 11 : ℤ) * pairsWide 930 oddCrossLitB2P16N11 +
      (gramNodeWeight 16 12 : ℤ) * pairsWide 930 oddCrossLitB2P16N12 +
      (gramNodeWeight 16 13 : ℤ) * pairsWide 930 oddCrossLitB2P16N13 +
      (gramNodeWeight 16 14 : ℤ) * pairsWide 930 oddCrossLitB2P16N14 +
      (gramNodeWeight 16 15 : ℤ) * pairsWide 930 oddCrossLitB2P16N15 +
      (gramNodeWeight 16 16 : ℤ) * pairsWide 930 oddCrossLitB2P16N16 +
      (gramNodeWeight 16 17 : ℤ) * pairsWide 930 oddCrossLitB2P16N17 +
      (gramNodeWeight 16 18 : ℤ) * pairsWide 930 oddCrossLitB2P16N18 +
      (gramNodeWeight 16 19 : ℤ) * pairsWide 930 oddCrossLitB2P16N19 +
      (gramNodeWeight 16 20 : ℤ) * pairsWide 930 oddCrossLitB2P16N20 +
      (gramNodeWeight 16 21 : ℤ) * pairsWide 930 oddCrossLitB2P16N21 +
      (gramNodeWeight 16 22 : ℤ) * pairsWide 930 oddCrossLitB2P16N22 +
      (gramNodeWeight 16 23 : ℤ) * pairsWide 930 oddCrossLitB2P16N23 +
      (gramNodeWeight 16 24 : ℤ) * pairsWide 930 oddCrossLitB2P16N24 +
      (gramNodeWeight 16 25 : ℤ) * pairsWide 930 oddCrossLitB2P16N25 +
      (gramNodeWeight 16 26 : ℤ) * pairsWide 930 oddCrossLitB2P16N26 +
      (gramNodeWeight 16 27 : ℤ) * pairsWide 930 oddCrossLitB2P16N27 +
      (gramNodeWeight 16 28 : ℤ) * pairsWide 930 oddCrossLitB2P16N28 +
      (gramNodeWeight 16 29 : ℤ) * pairsWide 930 oddCrossLitB2P16N29 +
      (gramNodeWeight 16 30 : ℤ) * pairsWide 930 oddCrossLitB2P16N30 +
      (gramNodeWeight 16 31 : ℤ) * pairsWide 930 oddCrossLitB2P16N31 +
      zBias 256 930))

/-- The literal of panel `16` of the block `2` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB2P16 :
    (oddCrossPanelLitB2P16 : ℤ) = oddCrossPanelSum 2 16 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB2P16 : ℤ) =
      (gramNodeWeight 16 0 : ℤ) * pairsWide 930 oddCrossLitB2P16N0 +
      (gramNodeWeight 16 1 : ℤ) * pairsWide 930 oddCrossLitB2P16N1 +
      (gramNodeWeight 16 2 : ℤ) * pairsWide 930 oddCrossLitB2P16N2 +
      (gramNodeWeight 16 3 : ℤ) * pairsWide 930 oddCrossLitB2P16N3 +
      (gramNodeWeight 16 4 : ℤ) * pairsWide 930 oddCrossLitB2P16N4 +
      (gramNodeWeight 16 5 : ℤ) * pairsWide 930 oddCrossLitB2P16N5 +
      (gramNodeWeight 16 6 : ℤ) * pairsWide 930 oddCrossLitB2P16N6 +
      (gramNodeWeight 16 7 : ℤ) * pairsWide 930 oddCrossLitB2P16N7 +
      (gramNodeWeight 16 8 : ℤ) * pairsWide 930 oddCrossLitB2P16N8 +
      (gramNodeWeight 16 9 : ℤ) * pairsWide 930 oddCrossLitB2P16N9 +
      (gramNodeWeight 16 10 : ℤ) * pairsWide 930 oddCrossLitB2P16N10 +
      (gramNodeWeight 16 11 : ℤ) * pairsWide 930 oddCrossLitB2P16N11 +
      (gramNodeWeight 16 12 : ℤ) * pairsWide 930 oddCrossLitB2P16N12 +
      (gramNodeWeight 16 13 : ℤ) * pairsWide 930 oddCrossLitB2P16N13 +
      (gramNodeWeight 16 14 : ℤ) * pairsWide 930 oddCrossLitB2P16N14 +
      (gramNodeWeight 16 15 : ℤ) * pairsWide 930 oddCrossLitB2P16N15 +
      (gramNodeWeight 16 16 : ℤ) * pairsWide 930 oddCrossLitB2P16N16 +
      (gramNodeWeight 16 17 : ℤ) * pairsWide 930 oddCrossLitB2P16N17 +
      (gramNodeWeight 16 18 : ℤ) * pairsWide 930 oddCrossLitB2P16N18 +
      (gramNodeWeight 16 19 : ℤ) * pairsWide 930 oddCrossLitB2P16N19 +
      (gramNodeWeight 16 20 : ℤ) * pairsWide 930 oddCrossLitB2P16N20 +
      (gramNodeWeight 16 21 : ℤ) * pairsWide 930 oddCrossLitB2P16N21 +
      (gramNodeWeight 16 22 : ℤ) * pairsWide 930 oddCrossLitB2P16N22 +
      (gramNodeWeight 16 23 : ℤ) * pairsWide 930 oddCrossLitB2P16N23 +
      (gramNodeWeight 16 24 : ℤ) * pairsWide 930 oddCrossLitB2P16N24 +
      (gramNodeWeight 16 25 : ℤ) * pairsWide 930 oddCrossLitB2P16N25 +
      (gramNodeWeight 16 26 : ℤ) * pairsWide 930 oddCrossLitB2P16N26 +
      (gramNodeWeight 16 27 : ℤ) * pairsWide 930 oddCrossLitB2P16N27 +
      (gramNodeWeight 16 28 : ℤ) * pairsWide 930 oddCrossLitB2P16N28 +
      (gramNodeWeight 16 29 : ℤ) * pairsWide 930 oddCrossLitB2P16N29 +
      (gramNodeWeight 16 30 : ℤ) * pairsWide 930 oddCrossLitB2P16N30 +
      (gramNodeWeight 16 31 : ℤ) * pairsWide 930 oddCrossLitB2P16N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB2P16 : ℤ) =
          (gramNodeWeight 16 0 : ℤ) * pairsWide 930 oddCrossLitB2P16N0 +
          (gramNodeWeight 16 1 : ℤ) * pairsWide 930 oddCrossLitB2P16N1 +
          (gramNodeWeight 16 2 : ℤ) * pairsWide 930 oddCrossLitB2P16N2 +
          (gramNodeWeight 16 3 : ℤ) * pairsWide 930 oddCrossLitB2P16N3 +
          (gramNodeWeight 16 4 : ℤ) * pairsWide 930 oddCrossLitB2P16N4 +
          (gramNodeWeight 16 5 : ℤ) * pairsWide 930 oddCrossLitB2P16N5 +
          (gramNodeWeight 16 6 : ℤ) * pairsWide 930 oddCrossLitB2P16N6 +
          (gramNodeWeight 16 7 : ℤ) * pairsWide 930 oddCrossLitB2P16N7 +
          (gramNodeWeight 16 8 : ℤ) * pairsWide 930 oddCrossLitB2P16N8 +
          (gramNodeWeight 16 9 : ℤ) * pairsWide 930 oddCrossLitB2P16N9 +
          (gramNodeWeight 16 10 : ℤ) * pairsWide 930 oddCrossLitB2P16N10 +
          (gramNodeWeight 16 11 : ℤ) * pairsWide 930 oddCrossLitB2P16N11 +
          (gramNodeWeight 16 12 : ℤ) * pairsWide 930 oddCrossLitB2P16N12 +
          (gramNodeWeight 16 13 : ℤ) * pairsWide 930 oddCrossLitB2P16N13 +
          (gramNodeWeight 16 14 : ℤ) * pairsWide 930 oddCrossLitB2P16N14 +
          (gramNodeWeight 16 15 : ℤ) * pairsWide 930 oddCrossLitB2P16N15 +
          (gramNodeWeight 16 16 : ℤ) * pairsWide 930 oddCrossLitB2P16N16 +
          (gramNodeWeight 16 17 : ℤ) * pairsWide 930 oddCrossLitB2P16N17 +
          (gramNodeWeight 16 18 : ℤ) * pairsWide 930 oddCrossLitB2P16N18 +
          (gramNodeWeight 16 19 : ℤ) * pairsWide 930 oddCrossLitB2P16N19 +
          (gramNodeWeight 16 20 : ℤ) * pairsWide 930 oddCrossLitB2P16N20 +
          (gramNodeWeight 16 21 : ℤ) * pairsWide 930 oddCrossLitB2P16N21 +
          (gramNodeWeight 16 22 : ℤ) * pairsWide 930 oddCrossLitB2P16N22 +
          (gramNodeWeight 16 23 : ℤ) * pairsWide 930 oddCrossLitB2P16N23 +
          (gramNodeWeight 16 24 : ℤ) * pairsWide 930 oddCrossLitB2P16N24 +
          (gramNodeWeight 16 25 : ℤ) * pairsWide 930 oddCrossLitB2P16N25 +
          (gramNodeWeight 16 26 : ℤ) * pairsWide 930 oddCrossLitB2P16N26 +
          (gramNodeWeight 16 27 : ℤ) * pairsWide 930 oddCrossLitB2P16N27 +
          (gramNodeWeight 16 28 : ℤ) * pairsWide 930 oddCrossLitB2P16N28 +
          (gramNodeWeight 16 29 : ℤ) * pairsWide 930 oddCrossLitB2P16N29 +
          (gramNodeWeight 16 30 : ℤ) * pairsWide 930 oddCrossLitB2P16N30 +
          (gramNodeWeight 16 31 : ℤ) * pairsWide 930 oddCrossLitB2P16N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB2P16N0.1, oddCrossB2P16N1.1, oddCrossB2P16N2.1,
    oddCrossB2P16N3.1, oddCrossB2P16N4.1, oddCrossB2P16N5.1,
    oddCrossB2P16N6.1, oddCrossB2P16N7.1, oddCrossB2P16N8.1,
    oddCrossB2P16N9.1, oddCrossB2P16N10.1, oddCrossB2P16N11.1,
    oddCrossB2P16N12.1, oddCrossB2P16N13.1, oddCrossB2P16N14.1,
    oddCrossB2P16N15.1, oddCrossB2P16N16.1, oddCrossB2P16N17.1,
    oddCrossB2P16N18.1, oddCrossB2P16N19.1, oddCrossB2P16N20.1,
    oddCrossB2P16N21.1, oddCrossB2P16N22.1, oddCrossB2P16N23.1,
    oddCrossB2P16N24.1, oddCrossB2P16N25.1, oddCrossB2P16N26.1,
    oddCrossB2P16N27.1, oddCrossB2P16N28.1, oddCrossB2P16N29.1,
    oddCrossB2P16N30.1, oddCrossB2P16N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
