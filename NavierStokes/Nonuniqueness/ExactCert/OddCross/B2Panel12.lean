/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P12A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P12B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P12A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P12B

/-!
# The kernel of the cross pairs of the block `2` on panel `12`

## Motivation

What do the `32` nodes of panel `12` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `10` to `14`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB2P12`, `oddCrossAbsB2P12` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB2P12`, `oddCrossPanelB2P12` (one example): the literal is
  `oddCrossPanelSum 2 12` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B2P12A.lean` and `B2P12B.lean`. `B2Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `12` the output of `oddCrossOut 2` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB2P12 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 2 12 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB2P12N0, oddCrossFlagB2P12N1, oddCrossFlagB2P12N2,
    oddCrossFlagB2P12N3, oddCrossFlagB2P12N4, oddCrossFlagB2P12N5,
    oddCrossFlagB2P12N6, oddCrossFlagB2P12N7, oddCrossFlagB2P12N8,
    oddCrossFlagB2P12N9, oddCrossFlagB2P12N10, oddCrossFlagB2P12N11,
    oddCrossFlagB2P12N12, oddCrossFlagB2P12N13, oddCrossFlagB2P12N14,
    oddCrossFlagB2P12N15, oddCrossFlagB2P12N16, oddCrossFlagB2P12N17,
    oddCrossFlagB2P12N18, oddCrossFlagB2P12N19, oddCrossFlagB2P12N20,
    oddCrossFlagB2P12N21, oddCrossFlagB2P12N22, oddCrossFlagB2P12N23,
    oddCrossFlagB2P12N24, oddCrossFlagB2P12N25, oddCrossFlagB2P12N26,
    oddCrossFlagB2P12N27, oddCrossFlagB2P12N28, oddCrossFlagB2P12N29,
    oddCrossFlagB2P12N30, oddCrossFlagB2P12N31]

/-- At all `32` nodes of panel `12` the sums of the coefficients of the table rows of the five
stored fields of the block `2` pass their test. -/
theorem oddCrossAbsB2P12 : ∀ i < 32, oddCrossAbsOk 2 12 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB2P12N0.2, oddCrossB2P12N1.2, oddCrossB2P12N2.2,
    oddCrossB2P12N3.2, oddCrossB2P12N4.2, oddCrossB2P12N5.2,
    oddCrossB2P12N6.2, oddCrossB2P12N7.2, oddCrossB2P12N8.2,
    oddCrossB2P12N9.2, oddCrossB2P12N10.2, oddCrossB2P12N11.2,
    oddCrossB2P12N12.2, oddCrossB2P12N13.2, oddCrossB2P12N14.2,
    oddCrossB2P12N15.2, oddCrossB2P12N16.2, oddCrossB2P12N17.2,
    oddCrossB2P12N18.2, oddCrossB2P12N19.2, oddCrossB2P12N20.2,
    oddCrossB2P12N21.2, oddCrossB2P12N22.2, oddCrossB2P12N23.2,
    oddCrossB2P12N24.2, oddCrossB2P12N25.2, oddCrossB2P12N26.2,
    oddCrossB2P12N27.2, oddCrossB2P12N28.2, oddCrossB2P12N29.2,
    oddCrossB2P12N30.2, oddCrossB2P12N31.2]

/-- The pair rows of the `32` nodes of panel `12` of the block `2` with the node weights, plus
the bias. -/
def oddCrossPanelLitB2P12 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 12 0 : ℤ) * pairsWide 930 oddCrossLitB2P12N0 +
      (gramNodeWeight 12 1 : ℤ) * pairsWide 930 oddCrossLitB2P12N1 +
      (gramNodeWeight 12 2 : ℤ) * pairsWide 930 oddCrossLitB2P12N2 +
      (gramNodeWeight 12 3 : ℤ) * pairsWide 930 oddCrossLitB2P12N3 +
      (gramNodeWeight 12 4 : ℤ) * pairsWide 930 oddCrossLitB2P12N4 +
      (gramNodeWeight 12 5 : ℤ) * pairsWide 930 oddCrossLitB2P12N5 +
      (gramNodeWeight 12 6 : ℤ) * pairsWide 930 oddCrossLitB2P12N6 +
      (gramNodeWeight 12 7 : ℤ) * pairsWide 930 oddCrossLitB2P12N7 +
      (gramNodeWeight 12 8 : ℤ) * pairsWide 930 oddCrossLitB2P12N8 +
      (gramNodeWeight 12 9 : ℤ) * pairsWide 930 oddCrossLitB2P12N9 +
      (gramNodeWeight 12 10 : ℤ) * pairsWide 930 oddCrossLitB2P12N10 +
      (gramNodeWeight 12 11 : ℤ) * pairsWide 930 oddCrossLitB2P12N11 +
      (gramNodeWeight 12 12 : ℤ) * pairsWide 930 oddCrossLitB2P12N12 +
      (gramNodeWeight 12 13 : ℤ) * pairsWide 930 oddCrossLitB2P12N13 +
      (gramNodeWeight 12 14 : ℤ) * pairsWide 930 oddCrossLitB2P12N14 +
      (gramNodeWeight 12 15 : ℤ) * pairsWide 930 oddCrossLitB2P12N15 +
      (gramNodeWeight 12 16 : ℤ) * pairsWide 930 oddCrossLitB2P12N16 +
      (gramNodeWeight 12 17 : ℤ) * pairsWide 930 oddCrossLitB2P12N17 +
      (gramNodeWeight 12 18 : ℤ) * pairsWide 930 oddCrossLitB2P12N18 +
      (gramNodeWeight 12 19 : ℤ) * pairsWide 930 oddCrossLitB2P12N19 +
      (gramNodeWeight 12 20 : ℤ) * pairsWide 930 oddCrossLitB2P12N20 +
      (gramNodeWeight 12 21 : ℤ) * pairsWide 930 oddCrossLitB2P12N21 +
      (gramNodeWeight 12 22 : ℤ) * pairsWide 930 oddCrossLitB2P12N22 +
      (gramNodeWeight 12 23 : ℤ) * pairsWide 930 oddCrossLitB2P12N23 +
      (gramNodeWeight 12 24 : ℤ) * pairsWide 930 oddCrossLitB2P12N24 +
      (gramNodeWeight 12 25 : ℤ) * pairsWide 930 oddCrossLitB2P12N25 +
      (gramNodeWeight 12 26 : ℤ) * pairsWide 930 oddCrossLitB2P12N26 +
      (gramNodeWeight 12 27 : ℤ) * pairsWide 930 oddCrossLitB2P12N27 +
      (gramNodeWeight 12 28 : ℤ) * pairsWide 930 oddCrossLitB2P12N28 +
      (gramNodeWeight 12 29 : ℤ) * pairsWide 930 oddCrossLitB2P12N29 +
      (gramNodeWeight 12 30 : ℤ) * pairsWide 930 oddCrossLitB2P12N30 +
      (gramNodeWeight 12 31 : ℤ) * pairsWide 930 oddCrossLitB2P12N31 +
      zBias 256 930))

/-- The literal of panel `12` of the block `2` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB2P12 :
    (oddCrossPanelLitB2P12 : ℤ) = oddCrossPanelSum 2 12 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB2P12 : ℤ) =
      (gramNodeWeight 12 0 : ℤ) * pairsWide 930 oddCrossLitB2P12N0 +
      (gramNodeWeight 12 1 : ℤ) * pairsWide 930 oddCrossLitB2P12N1 +
      (gramNodeWeight 12 2 : ℤ) * pairsWide 930 oddCrossLitB2P12N2 +
      (gramNodeWeight 12 3 : ℤ) * pairsWide 930 oddCrossLitB2P12N3 +
      (gramNodeWeight 12 4 : ℤ) * pairsWide 930 oddCrossLitB2P12N4 +
      (gramNodeWeight 12 5 : ℤ) * pairsWide 930 oddCrossLitB2P12N5 +
      (gramNodeWeight 12 6 : ℤ) * pairsWide 930 oddCrossLitB2P12N6 +
      (gramNodeWeight 12 7 : ℤ) * pairsWide 930 oddCrossLitB2P12N7 +
      (gramNodeWeight 12 8 : ℤ) * pairsWide 930 oddCrossLitB2P12N8 +
      (gramNodeWeight 12 9 : ℤ) * pairsWide 930 oddCrossLitB2P12N9 +
      (gramNodeWeight 12 10 : ℤ) * pairsWide 930 oddCrossLitB2P12N10 +
      (gramNodeWeight 12 11 : ℤ) * pairsWide 930 oddCrossLitB2P12N11 +
      (gramNodeWeight 12 12 : ℤ) * pairsWide 930 oddCrossLitB2P12N12 +
      (gramNodeWeight 12 13 : ℤ) * pairsWide 930 oddCrossLitB2P12N13 +
      (gramNodeWeight 12 14 : ℤ) * pairsWide 930 oddCrossLitB2P12N14 +
      (gramNodeWeight 12 15 : ℤ) * pairsWide 930 oddCrossLitB2P12N15 +
      (gramNodeWeight 12 16 : ℤ) * pairsWide 930 oddCrossLitB2P12N16 +
      (gramNodeWeight 12 17 : ℤ) * pairsWide 930 oddCrossLitB2P12N17 +
      (gramNodeWeight 12 18 : ℤ) * pairsWide 930 oddCrossLitB2P12N18 +
      (gramNodeWeight 12 19 : ℤ) * pairsWide 930 oddCrossLitB2P12N19 +
      (gramNodeWeight 12 20 : ℤ) * pairsWide 930 oddCrossLitB2P12N20 +
      (gramNodeWeight 12 21 : ℤ) * pairsWide 930 oddCrossLitB2P12N21 +
      (gramNodeWeight 12 22 : ℤ) * pairsWide 930 oddCrossLitB2P12N22 +
      (gramNodeWeight 12 23 : ℤ) * pairsWide 930 oddCrossLitB2P12N23 +
      (gramNodeWeight 12 24 : ℤ) * pairsWide 930 oddCrossLitB2P12N24 +
      (gramNodeWeight 12 25 : ℤ) * pairsWide 930 oddCrossLitB2P12N25 +
      (gramNodeWeight 12 26 : ℤ) * pairsWide 930 oddCrossLitB2P12N26 +
      (gramNodeWeight 12 27 : ℤ) * pairsWide 930 oddCrossLitB2P12N27 +
      (gramNodeWeight 12 28 : ℤ) * pairsWide 930 oddCrossLitB2P12N28 +
      (gramNodeWeight 12 29 : ℤ) * pairsWide 930 oddCrossLitB2P12N29 +
      (gramNodeWeight 12 30 : ℤ) * pairsWide 930 oddCrossLitB2P12N30 +
      (gramNodeWeight 12 31 : ℤ) * pairsWide 930 oddCrossLitB2P12N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB2P12 : ℤ) =
          (gramNodeWeight 12 0 : ℤ) * pairsWide 930 oddCrossLitB2P12N0 +
          (gramNodeWeight 12 1 : ℤ) * pairsWide 930 oddCrossLitB2P12N1 +
          (gramNodeWeight 12 2 : ℤ) * pairsWide 930 oddCrossLitB2P12N2 +
          (gramNodeWeight 12 3 : ℤ) * pairsWide 930 oddCrossLitB2P12N3 +
          (gramNodeWeight 12 4 : ℤ) * pairsWide 930 oddCrossLitB2P12N4 +
          (gramNodeWeight 12 5 : ℤ) * pairsWide 930 oddCrossLitB2P12N5 +
          (gramNodeWeight 12 6 : ℤ) * pairsWide 930 oddCrossLitB2P12N6 +
          (gramNodeWeight 12 7 : ℤ) * pairsWide 930 oddCrossLitB2P12N7 +
          (gramNodeWeight 12 8 : ℤ) * pairsWide 930 oddCrossLitB2P12N8 +
          (gramNodeWeight 12 9 : ℤ) * pairsWide 930 oddCrossLitB2P12N9 +
          (gramNodeWeight 12 10 : ℤ) * pairsWide 930 oddCrossLitB2P12N10 +
          (gramNodeWeight 12 11 : ℤ) * pairsWide 930 oddCrossLitB2P12N11 +
          (gramNodeWeight 12 12 : ℤ) * pairsWide 930 oddCrossLitB2P12N12 +
          (gramNodeWeight 12 13 : ℤ) * pairsWide 930 oddCrossLitB2P12N13 +
          (gramNodeWeight 12 14 : ℤ) * pairsWide 930 oddCrossLitB2P12N14 +
          (gramNodeWeight 12 15 : ℤ) * pairsWide 930 oddCrossLitB2P12N15 +
          (gramNodeWeight 12 16 : ℤ) * pairsWide 930 oddCrossLitB2P12N16 +
          (gramNodeWeight 12 17 : ℤ) * pairsWide 930 oddCrossLitB2P12N17 +
          (gramNodeWeight 12 18 : ℤ) * pairsWide 930 oddCrossLitB2P12N18 +
          (gramNodeWeight 12 19 : ℤ) * pairsWide 930 oddCrossLitB2P12N19 +
          (gramNodeWeight 12 20 : ℤ) * pairsWide 930 oddCrossLitB2P12N20 +
          (gramNodeWeight 12 21 : ℤ) * pairsWide 930 oddCrossLitB2P12N21 +
          (gramNodeWeight 12 22 : ℤ) * pairsWide 930 oddCrossLitB2P12N22 +
          (gramNodeWeight 12 23 : ℤ) * pairsWide 930 oddCrossLitB2P12N23 +
          (gramNodeWeight 12 24 : ℤ) * pairsWide 930 oddCrossLitB2P12N24 +
          (gramNodeWeight 12 25 : ℤ) * pairsWide 930 oddCrossLitB2P12N25 +
          (gramNodeWeight 12 26 : ℤ) * pairsWide 930 oddCrossLitB2P12N26 +
          (gramNodeWeight 12 27 : ℤ) * pairsWide 930 oddCrossLitB2P12N27 +
          (gramNodeWeight 12 28 : ℤ) * pairsWide 930 oddCrossLitB2P12N28 +
          (gramNodeWeight 12 29 : ℤ) * pairsWide 930 oddCrossLitB2P12N29 +
          (gramNodeWeight 12 30 : ℤ) * pairsWide 930 oddCrossLitB2P12N30 +
          (gramNodeWeight 12 31 : ℤ) * pairsWide 930 oddCrossLitB2P12N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB2P12N0.1, oddCrossB2P12N1.1, oddCrossB2P12N2.1,
    oddCrossB2P12N3.1, oddCrossB2P12N4.1, oddCrossB2P12N5.1,
    oddCrossB2P12N6.1, oddCrossB2P12N7.1, oddCrossB2P12N8.1,
    oddCrossB2P12N9.1, oddCrossB2P12N10.1, oddCrossB2P12N11.1,
    oddCrossB2P12N12.1, oddCrossB2P12N13.1, oddCrossB2P12N14.1,
    oddCrossB2P12N15.1, oddCrossB2P12N16.1, oddCrossB2P12N17.1,
    oddCrossB2P12N18.1, oddCrossB2P12N19.1, oddCrossB2P12N20.1,
    oddCrossB2P12N21.1, oddCrossB2P12N22.1, oddCrossB2P12N23.1,
    oddCrossB2P12N24.1, oddCrossB2P12N25.1, oddCrossB2P12N26.1,
    oddCrossB2P12N27.1, oddCrossB2P12N28.1, oddCrossB2P12N29.1,
    oddCrossB2P12N30.1, oddCrossB2P12N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
