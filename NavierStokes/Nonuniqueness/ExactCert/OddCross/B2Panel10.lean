/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P10A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P10B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P10A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P10B

/-!
# The kernel of the cross pairs of the block `2` on panel `10`

## Motivation

What do the `32` nodes of panel `10` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `10` to `14`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB2P10`, `oddCrossAbsB2P10` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB2P10`, `oddCrossPanelB2P10` (one example): the literal is
  `oddCrossPanelSum 2 10` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B2P10A.lean` and `B2P10B.lean`. `B2Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `10` the output of `oddCrossOut 2` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB2P10 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 2 10 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB2P10N0, oddCrossFlagB2P10N1, oddCrossFlagB2P10N2,
    oddCrossFlagB2P10N3, oddCrossFlagB2P10N4, oddCrossFlagB2P10N5,
    oddCrossFlagB2P10N6, oddCrossFlagB2P10N7, oddCrossFlagB2P10N8,
    oddCrossFlagB2P10N9, oddCrossFlagB2P10N10, oddCrossFlagB2P10N11,
    oddCrossFlagB2P10N12, oddCrossFlagB2P10N13, oddCrossFlagB2P10N14,
    oddCrossFlagB2P10N15, oddCrossFlagB2P10N16, oddCrossFlagB2P10N17,
    oddCrossFlagB2P10N18, oddCrossFlagB2P10N19, oddCrossFlagB2P10N20,
    oddCrossFlagB2P10N21, oddCrossFlagB2P10N22, oddCrossFlagB2P10N23,
    oddCrossFlagB2P10N24, oddCrossFlagB2P10N25, oddCrossFlagB2P10N26,
    oddCrossFlagB2P10N27, oddCrossFlagB2P10N28, oddCrossFlagB2P10N29,
    oddCrossFlagB2P10N30, oddCrossFlagB2P10N31]

/-- At all `32` nodes of panel `10` the sums of the coefficients of the table rows of the five
stored fields of the block `2` pass their test. -/
theorem oddCrossAbsB2P10 : ∀ i < 32, oddCrossAbsOk 2 10 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB2P10N0.2, oddCrossB2P10N1.2, oddCrossB2P10N2.2,
    oddCrossB2P10N3.2, oddCrossB2P10N4.2, oddCrossB2P10N5.2,
    oddCrossB2P10N6.2, oddCrossB2P10N7.2, oddCrossB2P10N8.2,
    oddCrossB2P10N9.2, oddCrossB2P10N10.2, oddCrossB2P10N11.2,
    oddCrossB2P10N12.2, oddCrossB2P10N13.2, oddCrossB2P10N14.2,
    oddCrossB2P10N15.2, oddCrossB2P10N16.2, oddCrossB2P10N17.2,
    oddCrossB2P10N18.2, oddCrossB2P10N19.2, oddCrossB2P10N20.2,
    oddCrossB2P10N21.2, oddCrossB2P10N22.2, oddCrossB2P10N23.2,
    oddCrossB2P10N24.2, oddCrossB2P10N25.2, oddCrossB2P10N26.2,
    oddCrossB2P10N27.2, oddCrossB2P10N28.2, oddCrossB2P10N29.2,
    oddCrossB2P10N30.2, oddCrossB2P10N31.2]

/-- The pair rows of the `32` nodes of panel `10` of the block `2` with the node weights, plus
the bias. -/
def oddCrossPanelLitB2P10 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 10 0 : ℤ) * pairsWide 930 oddCrossLitB2P10N0 +
      (gramNodeWeight 10 1 : ℤ) * pairsWide 930 oddCrossLitB2P10N1 +
      (gramNodeWeight 10 2 : ℤ) * pairsWide 930 oddCrossLitB2P10N2 +
      (gramNodeWeight 10 3 : ℤ) * pairsWide 930 oddCrossLitB2P10N3 +
      (gramNodeWeight 10 4 : ℤ) * pairsWide 930 oddCrossLitB2P10N4 +
      (gramNodeWeight 10 5 : ℤ) * pairsWide 930 oddCrossLitB2P10N5 +
      (gramNodeWeight 10 6 : ℤ) * pairsWide 930 oddCrossLitB2P10N6 +
      (gramNodeWeight 10 7 : ℤ) * pairsWide 930 oddCrossLitB2P10N7 +
      (gramNodeWeight 10 8 : ℤ) * pairsWide 930 oddCrossLitB2P10N8 +
      (gramNodeWeight 10 9 : ℤ) * pairsWide 930 oddCrossLitB2P10N9 +
      (gramNodeWeight 10 10 : ℤ) * pairsWide 930 oddCrossLitB2P10N10 +
      (gramNodeWeight 10 11 : ℤ) * pairsWide 930 oddCrossLitB2P10N11 +
      (gramNodeWeight 10 12 : ℤ) * pairsWide 930 oddCrossLitB2P10N12 +
      (gramNodeWeight 10 13 : ℤ) * pairsWide 930 oddCrossLitB2P10N13 +
      (gramNodeWeight 10 14 : ℤ) * pairsWide 930 oddCrossLitB2P10N14 +
      (gramNodeWeight 10 15 : ℤ) * pairsWide 930 oddCrossLitB2P10N15 +
      (gramNodeWeight 10 16 : ℤ) * pairsWide 930 oddCrossLitB2P10N16 +
      (gramNodeWeight 10 17 : ℤ) * pairsWide 930 oddCrossLitB2P10N17 +
      (gramNodeWeight 10 18 : ℤ) * pairsWide 930 oddCrossLitB2P10N18 +
      (gramNodeWeight 10 19 : ℤ) * pairsWide 930 oddCrossLitB2P10N19 +
      (gramNodeWeight 10 20 : ℤ) * pairsWide 930 oddCrossLitB2P10N20 +
      (gramNodeWeight 10 21 : ℤ) * pairsWide 930 oddCrossLitB2P10N21 +
      (gramNodeWeight 10 22 : ℤ) * pairsWide 930 oddCrossLitB2P10N22 +
      (gramNodeWeight 10 23 : ℤ) * pairsWide 930 oddCrossLitB2P10N23 +
      (gramNodeWeight 10 24 : ℤ) * pairsWide 930 oddCrossLitB2P10N24 +
      (gramNodeWeight 10 25 : ℤ) * pairsWide 930 oddCrossLitB2P10N25 +
      (gramNodeWeight 10 26 : ℤ) * pairsWide 930 oddCrossLitB2P10N26 +
      (gramNodeWeight 10 27 : ℤ) * pairsWide 930 oddCrossLitB2P10N27 +
      (gramNodeWeight 10 28 : ℤ) * pairsWide 930 oddCrossLitB2P10N28 +
      (gramNodeWeight 10 29 : ℤ) * pairsWide 930 oddCrossLitB2P10N29 +
      (gramNodeWeight 10 30 : ℤ) * pairsWide 930 oddCrossLitB2P10N30 +
      (gramNodeWeight 10 31 : ℤ) * pairsWide 930 oddCrossLitB2P10N31 +
      zBias 256 930))

/-- The literal of panel `10` of the block `2` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB2P10 :
    (oddCrossPanelLitB2P10 : ℤ) = oddCrossPanelSum 2 10 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB2P10 : ℤ) =
      (gramNodeWeight 10 0 : ℤ) * pairsWide 930 oddCrossLitB2P10N0 +
      (gramNodeWeight 10 1 : ℤ) * pairsWide 930 oddCrossLitB2P10N1 +
      (gramNodeWeight 10 2 : ℤ) * pairsWide 930 oddCrossLitB2P10N2 +
      (gramNodeWeight 10 3 : ℤ) * pairsWide 930 oddCrossLitB2P10N3 +
      (gramNodeWeight 10 4 : ℤ) * pairsWide 930 oddCrossLitB2P10N4 +
      (gramNodeWeight 10 5 : ℤ) * pairsWide 930 oddCrossLitB2P10N5 +
      (gramNodeWeight 10 6 : ℤ) * pairsWide 930 oddCrossLitB2P10N6 +
      (gramNodeWeight 10 7 : ℤ) * pairsWide 930 oddCrossLitB2P10N7 +
      (gramNodeWeight 10 8 : ℤ) * pairsWide 930 oddCrossLitB2P10N8 +
      (gramNodeWeight 10 9 : ℤ) * pairsWide 930 oddCrossLitB2P10N9 +
      (gramNodeWeight 10 10 : ℤ) * pairsWide 930 oddCrossLitB2P10N10 +
      (gramNodeWeight 10 11 : ℤ) * pairsWide 930 oddCrossLitB2P10N11 +
      (gramNodeWeight 10 12 : ℤ) * pairsWide 930 oddCrossLitB2P10N12 +
      (gramNodeWeight 10 13 : ℤ) * pairsWide 930 oddCrossLitB2P10N13 +
      (gramNodeWeight 10 14 : ℤ) * pairsWide 930 oddCrossLitB2P10N14 +
      (gramNodeWeight 10 15 : ℤ) * pairsWide 930 oddCrossLitB2P10N15 +
      (gramNodeWeight 10 16 : ℤ) * pairsWide 930 oddCrossLitB2P10N16 +
      (gramNodeWeight 10 17 : ℤ) * pairsWide 930 oddCrossLitB2P10N17 +
      (gramNodeWeight 10 18 : ℤ) * pairsWide 930 oddCrossLitB2P10N18 +
      (gramNodeWeight 10 19 : ℤ) * pairsWide 930 oddCrossLitB2P10N19 +
      (gramNodeWeight 10 20 : ℤ) * pairsWide 930 oddCrossLitB2P10N20 +
      (gramNodeWeight 10 21 : ℤ) * pairsWide 930 oddCrossLitB2P10N21 +
      (gramNodeWeight 10 22 : ℤ) * pairsWide 930 oddCrossLitB2P10N22 +
      (gramNodeWeight 10 23 : ℤ) * pairsWide 930 oddCrossLitB2P10N23 +
      (gramNodeWeight 10 24 : ℤ) * pairsWide 930 oddCrossLitB2P10N24 +
      (gramNodeWeight 10 25 : ℤ) * pairsWide 930 oddCrossLitB2P10N25 +
      (gramNodeWeight 10 26 : ℤ) * pairsWide 930 oddCrossLitB2P10N26 +
      (gramNodeWeight 10 27 : ℤ) * pairsWide 930 oddCrossLitB2P10N27 +
      (gramNodeWeight 10 28 : ℤ) * pairsWide 930 oddCrossLitB2P10N28 +
      (gramNodeWeight 10 29 : ℤ) * pairsWide 930 oddCrossLitB2P10N29 +
      (gramNodeWeight 10 30 : ℤ) * pairsWide 930 oddCrossLitB2P10N30 +
      (gramNodeWeight 10 31 : ℤ) * pairsWide 930 oddCrossLitB2P10N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB2P10 : ℤ) =
          (gramNodeWeight 10 0 : ℤ) * pairsWide 930 oddCrossLitB2P10N0 +
          (gramNodeWeight 10 1 : ℤ) * pairsWide 930 oddCrossLitB2P10N1 +
          (gramNodeWeight 10 2 : ℤ) * pairsWide 930 oddCrossLitB2P10N2 +
          (gramNodeWeight 10 3 : ℤ) * pairsWide 930 oddCrossLitB2P10N3 +
          (gramNodeWeight 10 4 : ℤ) * pairsWide 930 oddCrossLitB2P10N4 +
          (gramNodeWeight 10 5 : ℤ) * pairsWide 930 oddCrossLitB2P10N5 +
          (gramNodeWeight 10 6 : ℤ) * pairsWide 930 oddCrossLitB2P10N6 +
          (gramNodeWeight 10 7 : ℤ) * pairsWide 930 oddCrossLitB2P10N7 +
          (gramNodeWeight 10 8 : ℤ) * pairsWide 930 oddCrossLitB2P10N8 +
          (gramNodeWeight 10 9 : ℤ) * pairsWide 930 oddCrossLitB2P10N9 +
          (gramNodeWeight 10 10 : ℤ) * pairsWide 930 oddCrossLitB2P10N10 +
          (gramNodeWeight 10 11 : ℤ) * pairsWide 930 oddCrossLitB2P10N11 +
          (gramNodeWeight 10 12 : ℤ) * pairsWide 930 oddCrossLitB2P10N12 +
          (gramNodeWeight 10 13 : ℤ) * pairsWide 930 oddCrossLitB2P10N13 +
          (gramNodeWeight 10 14 : ℤ) * pairsWide 930 oddCrossLitB2P10N14 +
          (gramNodeWeight 10 15 : ℤ) * pairsWide 930 oddCrossLitB2P10N15 +
          (gramNodeWeight 10 16 : ℤ) * pairsWide 930 oddCrossLitB2P10N16 +
          (gramNodeWeight 10 17 : ℤ) * pairsWide 930 oddCrossLitB2P10N17 +
          (gramNodeWeight 10 18 : ℤ) * pairsWide 930 oddCrossLitB2P10N18 +
          (gramNodeWeight 10 19 : ℤ) * pairsWide 930 oddCrossLitB2P10N19 +
          (gramNodeWeight 10 20 : ℤ) * pairsWide 930 oddCrossLitB2P10N20 +
          (gramNodeWeight 10 21 : ℤ) * pairsWide 930 oddCrossLitB2P10N21 +
          (gramNodeWeight 10 22 : ℤ) * pairsWide 930 oddCrossLitB2P10N22 +
          (gramNodeWeight 10 23 : ℤ) * pairsWide 930 oddCrossLitB2P10N23 +
          (gramNodeWeight 10 24 : ℤ) * pairsWide 930 oddCrossLitB2P10N24 +
          (gramNodeWeight 10 25 : ℤ) * pairsWide 930 oddCrossLitB2P10N25 +
          (gramNodeWeight 10 26 : ℤ) * pairsWide 930 oddCrossLitB2P10N26 +
          (gramNodeWeight 10 27 : ℤ) * pairsWide 930 oddCrossLitB2P10N27 +
          (gramNodeWeight 10 28 : ℤ) * pairsWide 930 oddCrossLitB2P10N28 +
          (gramNodeWeight 10 29 : ℤ) * pairsWide 930 oddCrossLitB2P10N29 +
          (gramNodeWeight 10 30 : ℤ) * pairsWide 930 oddCrossLitB2P10N30 +
          (gramNodeWeight 10 31 : ℤ) * pairsWide 930 oddCrossLitB2P10N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB2P10N0.1, oddCrossB2P10N1.1, oddCrossB2P10N2.1,
    oddCrossB2P10N3.1, oddCrossB2P10N4.1, oddCrossB2P10N5.1,
    oddCrossB2P10N6.1, oddCrossB2P10N7.1, oddCrossB2P10N8.1,
    oddCrossB2P10N9.1, oddCrossB2P10N10.1, oddCrossB2P10N11.1,
    oddCrossB2P10N12.1, oddCrossB2P10N13.1, oddCrossB2P10N14.1,
    oddCrossB2P10N15.1, oddCrossB2P10N16.1, oddCrossB2P10N17.1,
    oddCrossB2P10N18.1, oddCrossB2P10N19.1, oddCrossB2P10N20.1,
    oddCrossB2P10N21.1, oddCrossB2P10N22.1, oddCrossB2P10N23.1,
    oddCrossB2P10N24.1, oddCrossB2P10N25.1, oddCrossB2P10N26.1,
    oddCrossB2P10N27.1, oddCrossB2P10N28.1, oddCrossB2P10N29.1,
    oddCrossB2P10N30.1, oddCrossB2P10N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
