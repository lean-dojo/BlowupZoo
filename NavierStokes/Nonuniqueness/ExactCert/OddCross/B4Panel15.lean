/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P15A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P15B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P15A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B4P15B

/-!
# The kernel of the cross pairs of the block `4` on panel `15`

## Motivation

What do the `32` nodes of panel `15` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `20` to `24`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB4P15`, `oddCrossAbsB4P15` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB4P15`, `oddCrossPanelB4P15` (one example): the literal is
  `oddCrossPanelSum 4 15` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B4P15A.lean` and `B4P15B.lean`. `B4Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `15` the output of `oddCrossOut 4` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB4P15 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 4 15 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB4P15N0, oddCrossFlagB4P15N1, oddCrossFlagB4P15N2,
    oddCrossFlagB4P15N3, oddCrossFlagB4P15N4, oddCrossFlagB4P15N5,
    oddCrossFlagB4P15N6, oddCrossFlagB4P15N7, oddCrossFlagB4P15N8,
    oddCrossFlagB4P15N9, oddCrossFlagB4P15N10, oddCrossFlagB4P15N11,
    oddCrossFlagB4P15N12, oddCrossFlagB4P15N13, oddCrossFlagB4P15N14,
    oddCrossFlagB4P15N15, oddCrossFlagB4P15N16, oddCrossFlagB4P15N17,
    oddCrossFlagB4P15N18, oddCrossFlagB4P15N19, oddCrossFlagB4P15N20,
    oddCrossFlagB4P15N21, oddCrossFlagB4P15N22, oddCrossFlagB4P15N23,
    oddCrossFlagB4P15N24, oddCrossFlagB4P15N25, oddCrossFlagB4P15N26,
    oddCrossFlagB4P15N27, oddCrossFlagB4P15N28, oddCrossFlagB4P15N29,
    oddCrossFlagB4P15N30, oddCrossFlagB4P15N31]

/-- At all `32` nodes of panel `15` the sums of the coefficients of the table rows of the five
stored fields of the block `4` pass their test. -/
theorem oddCrossAbsB4P15 : ∀ i < 32, oddCrossAbsOk 4 15 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB4P15N0.2, oddCrossB4P15N1.2, oddCrossB4P15N2.2,
    oddCrossB4P15N3.2, oddCrossB4P15N4.2, oddCrossB4P15N5.2,
    oddCrossB4P15N6.2, oddCrossB4P15N7.2, oddCrossB4P15N8.2,
    oddCrossB4P15N9.2, oddCrossB4P15N10.2, oddCrossB4P15N11.2,
    oddCrossB4P15N12.2, oddCrossB4P15N13.2, oddCrossB4P15N14.2,
    oddCrossB4P15N15.2, oddCrossB4P15N16.2, oddCrossB4P15N17.2,
    oddCrossB4P15N18.2, oddCrossB4P15N19.2, oddCrossB4P15N20.2,
    oddCrossB4P15N21.2, oddCrossB4P15N22.2, oddCrossB4P15N23.2,
    oddCrossB4P15N24.2, oddCrossB4P15N25.2, oddCrossB4P15N26.2,
    oddCrossB4P15N27.2, oddCrossB4P15N28.2, oddCrossB4P15N29.2,
    oddCrossB4P15N30.2, oddCrossB4P15N31.2]

/-- The pair rows of the `32` nodes of panel `15` of the block `4` with the node weights, plus
the bias. -/
def oddCrossPanelLitB4P15 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 15 0 : ℤ) * pairsWide 930 oddCrossLitB4P15N0 +
      (gramNodeWeight 15 1 : ℤ) * pairsWide 930 oddCrossLitB4P15N1 +
      (gramNodeWeight 15 2 : ℤ) * pairsWide 930 oddCrossLitB4P15N2 +
      (gramNodeWeight 15 3 : ℤ) * pairsWide 930 oddCrossLitB4P15N3 +
      (gramNodeWeight 15 4 : ℤ) * pairsWide 930 oddCrossLitB4P15N4 +
      (gramNodeWeight 15 5 : ℤ) * pairsWide 930 oddCrossLitB4P15N5 +
      (gramNodeWeight 15 6 : ℤ) * pairsWide 930 oddCrossLitB4P15N6 +
      (gramNodeWeight 15 7 : ℤ) * pairsWide 930 oddCrossLitB4P15N7 +
      (gramNodeWeight 15 8 : ℤ) * pairsWide 930 oddCrossLitB4P15N8 +
      (gramNodeWeight 15 9 : ℤ) * pairsWide 930 oddCrossLitB4P15N9 +
      (gramNodeWeight 15 10 : ℤ) * pairsWide 930 oddCrossLitB4P15N10 +
      (gramNodeWeight 15 11 : ℤ) * pairsWide 930 oddCrossLitB4P15N11 +
      (gramNodeWeight 15 12 : ℤ) * pairsWide 930 oddCrossLitB4P15N12 +
      (gramNodeWeight 15 13 : ℤ) * pairsWide 930 oddCrossLitB4P15N13 +
      (gramNodeWeight 15 14 : ℤ) * pairsWide 930 oddCrossLitB4P15N14 +
      (gramNodeWeight 15 15 : ℤ) * pairsWide 930 oddCrossLitB4P15N15 +
      (gramNodeWeight 15 16 : ℤ) * pairsWide 930 oddCrossLitB4P15N16 +
      (gramNodeWeight 15 17 : ℤ) * pairsWide 930 oddCrossLitB4P15N17 +
      (gramNodeWeight 15 18 : ℤ) * pairsWide 930 oddCrossLitB4P15N18 +
      (gramNodeWeight 15 19 : ℤ) * pairsWide 930 oddCrossLitB4P15N19 +
      (gramNodeWeight 15 20 : ℤ) * pairsWide 930 oddCrossLitB4P15N20 +
      (gramNodeWeight 15 21 : ℤ) * pairsWide 930 oddCrossLitB4P15N21 +
      (gramNodeWeight 15 22 : ℤ) * pairsWide 930 oddCrossLitB4P15N22 +
      (gramNodeWeight 15 23 : ℤ) * pairsWide 930 oddCrossLitB4P15N23 +
      (gramNodeWeight 15 24 : ℤ) * pairsWide 930 oddCrossLitB4P15N24 +
      (gramNodeWeight 15 25 : ℤ) * pairsWide 930 oddCrossLitB4P15N25 +
      (gramNodeWeight 15 26 : ℤ) * pairsWide 930 oddCrossLitB4P15N26 +
      (gramNodeWeight 15 27 : ℤ) * pairsWide 930 oddCrossLitB4P15N27 +
      (gramNodeWeight 15 28 : ℤ) * pairsWide 930 oddCrossLitB4P15N28 +
      (gramNodeWeight 15 29 : ℤ) * pairsWide 930 oddCrossLitB4P15N29 +
      (gramNodeWeight 15 30 : ℤ) * pairsWide 930 oddCrossLitB4P15N30 +
      (gramNodeWeight 15 31 : ℤ) * pairsWide 930 oddCrossLitB4P15N31 +
      zBias 256 930))

/-- The literal of panel `15` of the block `4` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB4P15 :
    (oddCrossPanelLitB4P15 : ℤ) = oddCrossPanelSum 4 15 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB4P15 : ℤ) =
      (gramNodeWeight 15 0 : ℤ) * pairsWide 930 oddCrossLitB4P15N0 +
      (gramNodeWeight 15 1 : ℤ) * pairsWide 930 oddCrossLitB4P15N1 +
      (gramNodeWeight 15 2 : ℤ) * pairsWide 930 oddCrossLitB4P15N2 +
      (gramNodeWeight 15 3 : ℤ) * pairsWide 930 oddCrossLitB4P15N3 +
      (gramNodeWeight 15 4 : ℤ) * pairsWide 930 oddCrossLitB4P15N4 +
      (gramNodeWeight 15 5 : ℤ) * pairsWide 930 oddCrossLitB4P15N5 +
      (gramNodeWeight 15 6 : ℤ) * pairsWide 930 oddCrossLitB4P15N6 +
      (gramNodeWeight 15 7 : ℤ) * pairsWide 930 oddCrossLitB4P15N7 +
      (gramNodeWeight 15 8 : ℤ) * pairsWide 930 oddCrossLitB4P15N8 +
      (gramNodeWeight 15 9 : ℤ) * pairsWide 930 oddCrossLitB4P15N9 +
      (gramNodeWeight 15 10 : ℤ) * pairsWide 930 oddCrossLitB4P15N10 +
      (gramNodeWeight 15 11 : ℤ) * pairsWide 930 oddCrossLitB4P15N11 +
      (gramNodeWeight 15 12 : ℤ) * pairsWide 930 oddCrossLitB4P15N12 +
      (gramNodeWeight 15 13 : ℤ) * pairsWide 930 oddCrossLitB4P15N13 +
      (gramNodeWeight 15 14 : ℤ) * pairsWide 930 oddCrossLitB4P15N14 +
      (gramNodeWeight 15 15 : ℤ) * pairsWide 930 oddCrossLitB4P15N15 +
      (gramNodeWeight 15 16 : ℤ) * pairsWide 930 oddCrossLitB4P15N16 +
      (gramNodeWeight 15 17 : ℤ) * pairsWide 930 oddCrossLitB4P15N17 +
      (gramNodeWeight 15 18 : ℤ) * pairsWide 930 oddCrossLitB4P15N18 +
      (gramNodeWeight 15 19 : ℤ) * pairsWide 930 oddCrossLitB4P15N19 +
      (gramNodeWeight 15 20 : ℤ) * pairsWide 930 oddCrossLitB4P15N20 +
      (gramNodeWeight 15 21 : ℤ) * pairsWide 930 oddCrossLitB4P15N21 +
      (gramNodeWeight 15 22 : ℤ) * pairsWide 930 oddCrossLitB4P15N22 +
      (gramNodeWeight 15 23 : ℤ) * pairsWide 930 oddCrossLitB4P15N23 +
      (gramNodeWeight 15 24 : ℤ) * pairsWide 930 oddCrossLitB4P15N24 +
      (gramNodeWeight 15 25 : ℤ) * pairsWide 930 oddCrossLitB4P15N25 +
      (gramNodeWeight 15 26 : ℤ) * pairsWide 930 oddCrossLitB4P15N26 +
      (gramNodeWeight 15 27 : ℤ) * pairsWide 930 oddCrossLitB4P15N27 +
      (gramNodeWeight 15 28 : ℤ) * pairsWide 930 oddCrossLitB4P15N28 +
      (gramNodeWeight 15 29 : ℤ) * pairsWide 930 oddCrossLitB4P15N29 +
      (gramNodeWeight 15 30 : ℤ) * pairsWide 930 oddCrossLitB4P15N30 +
      (gramNodeWeight 15 31 : ℤ) * pairsWide 930 oddCrossLitB4P15N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB4P15 : ℤ) =
          (gramNodeWeight 15 0 : ℤ) * pairsWide 930 oddCrossLitB4P15N0 +
          (gramNodeWeight 15 1 : ℤ) * pairsWide 930 oddCrossLitB4P15N1 +
          (gramNodeWeight 15 2 : ℤ) * pairsWide 930 oddCrossLitB4P15N2 +
          (gramNodeWeight 15 3 : ℤ) * pairsWide 930 oddCrossLitB4P15N3 +
          (gramNodeWeight 15 4 : ℤ) * pairsWide 930 oddCrossLitB4P15N4 +
          (gramNodeWeight 15 5 : ℤ) * pairsWide 930 oddCrossLitB4P15N5 +
          (gramNodeWeight 15 6 : ℤ) * pairsWide 930 oddCrossLitB4P15N6 +
          (gramNodeWeight 15 7 : ℤ) * pairsWide 930 oddCrossLitB4P15N7 +
          (gramNodeWeight 15 8 : ℤ) * pairsWide 930 oddCrossLitB4P15N8 +
          (gramNodeWeight 15 9 : ℤ) * pairsWide 930 oddCrossLitB4P15N9 +
          (gramNodeWeight 15 10 : ℤ) * pairsWide 930 oddCrossLitB4P15N10 +
          (gramNodeWeight 15 11 : ℤ) * pairsWide 930 oddCrossLitB4P15N11 +
          (gramNodeWeight 15 12 : ℤ) * pairsWide 930 oddCrossLitB4P15N12 +
          (gramNodeWeight 15 13 : ℤ) * pairsWide 930 oddCrossLitB4P15N13 +
          (gramNodeWeight 15 14 : ℤ) * pairsWide 930 oddCrossLitB4P15N14 +
          (gramNodeWeight 15 15 : ℤ) * pairsWide 930 oddCrossLitB4P15N15 +
          (gramNodeWeight 15 16 : ℤ) * pairsWide 930 oddCrossLitB4P15N16 +
          (gramNodeWeight 15 17 : ℤ) * pairsWide 930 oddCrossLitB4P15N17 +
          (gramNodeWeight 15 18 : ℤ) * pairsWide 930 oddCrossLitB4P15N18 +
          (gramNodeWeight 15 19 : ℤ) * pairsWide 930 oddCrossLitB4P15N19 +
          (gramNodeWeight 15 20 : ℤ) * pairsWide 930 oddCrossLitB4P15N20 +
          (gramNodeWeight 15 21 : ℤ) * pairsWide 930 oddCrossLitB4P15N21 +
          (gramNodeWeight 15 22 : ℤ) * pairsWide 930 oddCrossLitB4P15N22 +
          (gramNodeWeight 15 23 : ℤ) * pairsWide 930 oddCrossLitB4P15N23 +
          (gramNodeWeight 15 24 : ℤ) * pairsWide 930 oddCrossLitB4P15N24 +
          (gramNodeWeight 15 25 : ℤ) * pairsWide 930 oddCrossLitB4P15N25 +
          (gramNodeWeight 15 26 : ℤ) * pairsWide 930 oddCrossLitB4P15N26 +
          (gramNodeWeight 15 27 : ℤ) * pairsWide 930 oddCrossLitB4P15N27 +
          (gramNodeWeight 15 28 : ℤ) * pairsWide 930 oddCrossLitB4P15N28 +
          (gramNodeWeight 15 29 : ℤ) * pairsWide 930 oddCrossLitB4P15N29 +
          (gramNodeWeight 15 30 : ℤ) * pairsWide 930 oddCrossLitB4P15N30 +
          (gramNodeWeight 15 31 : ℤ) * pairsWide 930 oddCrossLitB4P15N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB4P15N0.1, oddCrossB4P15N1.1, oddCrossB4P15N2.1,
    oddCrossB4P15N3.1, oddCrossB4P15N4.1, oddCrossB4P15N5.1,
    oddCrossB4P15N6.1, oddCrossB4P15N7.1, oddCrossB4P15N8.1,
    oddCrossB4P15N9.1, oddCrossB4P15N10.1, oddCrossB4P15N11.1,
    oddCrossB4P15N12.1, oddCrossB4P15N13.1, oddCrossB4P15N14.1,
    oddCrossB4P15N15.1, oddCrossB4P15N16.1, oddCrossB4P15N17.1,
    oddCrossB4P15N18.1, oddCrossB4P15N19.1, oddCrossB4P15N20.1,
    oddCrossB4P15N21.1, oddCrossB4P15N22.1, oddCrossB4P15N23.1,
    oddCrossB4P15N24.1, oddCrossB4P15N25.1, oddCrossB4P15N26.1,
    oddCrossB4P15N27.1, oddCrossB4P15N28.1, oddCrossB4P15N29.1,
    oddCrossB4P15N30.1, oddCrossB4P15N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
