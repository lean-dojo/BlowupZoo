/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0P21A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0P21B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0P21A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B0P21B

/-!
# The kernel of the cross pairs of the block `0` on panel `21`

## Motivation

What do the `32` nodes of panel `21` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `0` to `4`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB0P21`, `oddCrossAbsB0P21` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB0P21`, `oddCrossPanelB0P21` (one example): the literal is
  `oddCrossPanelSum 0 21` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B0P21A.lean` and `B0P21B.lean`. `B0Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `21` the output of `oddCrossOut 0` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB0P21 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 0 21 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB0P21N0, oddCrossFlagB0P21N1, oddCrossFlagB0P21N2,
    oddCrossFlagB0P21N3, oddCrossFlagB0P21N4, oddCrossFlagB0P21N5,
    oddCrossFlagB0P21N6, oddCrossFlagB0P21N7, oddCrossFlagB0P21N8,
    oddCrossFlagB0P21N9, oddCrossFlagB0P21N10, oddCrossFlagB0P21N11,
    oddCrossFlagB0P21N12, oddCrossFlagB0P21N13, oddCrossFlagB0P21N14,
    oddCrossFlagB0P21N15, oddCrossFlagB0P21N16, oddCrossFlagB0P21N17,
    oddCrossFlagB0P21N18, oddCrossFlagB0P21N19, oddCrossFlagB0P21N20,
    oddCrossFlagB0P21N21, oddCrossFlagB0P21N22, oddCrossFlagB0P21N23,
    oddCrossFlagB0P21N24, oddCrossFlagB0P21N25, oddCrossFlagB0P21N26,
    oddCrossFlagB0P21N27, oddCrossFlagB0P21N28, oddCrossFlagB0P21N29,
    oddCrossFlagB0P21N30, oddCrossFlagB0P21N31]

/-- At all `32` nodes of panel `21` the sums of the coefficients of the table rows of the five
stored fields of the block `0` pass their test. -/
theorem oddCrossAbsB0P21 : ∀ i < 32, oddCrossAbsOk 0 21 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB0P21N0.2, oddCrossB0P21N1.2, oddCrossB0P21N2.2,
    oddCrossB0P21N3.2, oddCrossB0P21N4.2, oddCrossB0P21N5.2,
    oddCrossB0P21N6.2, oddCrossB0P21N7.2, oddCrossB0P21N8.2,
    oddCrossB0P21N9.2, oddCrossB0P21N10.2, oddCrossB0P21N11.2,
    oddCrossB0P21N12.2, oddCrossB0P21N13.2, oddCrossB0P21N14.2,
    oddCrossB0P21N15.2, oddCrossB0P21N16.2, oddCrossB0P21N17.2,
    oddCrossB0P21N18.2, oddCrossB0P21N19.2, oddCrossB0P21N20.2,
    oddCrossB0P21N21.2, oddCrossB0P21N22.2, oddCrossB0P21N23.2,
    oddCrossB0P21N24.2, oddCrossB0P21N25.2, oddCrossB0P21N26.2,
    oddCrossB0P21N27.2, oddCrossB0P21N28.2, oddCrossB0P21N29.2,
    oddCrossB0P21N30.2, oddCrossB0P21N31.2]

/-- The pair rows of the `32` nodes of panel `21` of the block `0` with the node weights, plus
the bias. -/
def oddCrossPanelLitB0P21 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 21 0 : ℤ) * pairsWide 930 oddCrossLitB0P21N0 +
      (gramNodeWeight 21 1 : ℤ) * pairsWide 930 oddCrossLitB0P21N1 +
      (gramNodeWeight 21 2 : ℤ) * pairsWide 930 oddCrossLitB0P21N2 +
      (gramNodeWeight 21 3 : ℤ) * pairsWide 930 oddCrossLitB0P21N3 +
      (gramNodeWeight 21 4 : ℤ) * pairsWide 930 oddCrossLitB0P21N4 +
      (gramNodeWeight 21 5 : ℤ) * pairsWide 930 oddCrossLitB0P21N5 +
      (gramNodeWeight 21 6 : ℤ) * pairsWide 930 oddCrossLitB0P21N6 +
      (gramNodeWeight 21 7 : ℤ) * pairsWide 930 oddCrossLitB0P21N7 +
      (gramNodeWeight 21 8 : ℤ) * pairsWide 930 oddCrossLitB0P21N8 +
      (gramNodeWeight 21 9 : ℤ) * pairsWide 930 oddCrossLitB0P21N9 +
      (gramNodeWeight 21 10 : ℤ) * pairsWide 930 oddCrossLitB0P21N10 +
      (gramNodeWeight 21 11 : ℤ) * pairsWide 930 oddCrossLitB0P21N11 +
      (gramNodeWeight 21 12 : ℤ) * pairsWide 930 oddCrossLitB0P21N12 +
      (gramNodeWeight 21 13 : ℤ) * pairsWide 930 oddCrossLitB0P21N13 +
      (gramNodeWeight 21 14 : ℤ) * pairsWide 930 oddCrossLitB0P21N14 +
      (gramNodeWeight 21 15 : ℤ) * pairsWide 930 oddCrossLitB0P21N15 +
      (gramNodeWeight 21 16 : ℤ) * pairsWide 930 oddCrossLitB0P21N16 +
      (gramNodeWeight 21 17 : ℤ) * pairsWide 930 oddCrossLitB0P21N17 +
      (gramNodeWeight 21 18 : ℤ) * pairsWide 930 oddCrossLitB0P21N18 +
      (gramNodeWeight 21 19 : ℤ) * pairsWide 930 oddCrossLitB0P21N19 +
      (gramNodeWeight 21 20 : ℤ) * pairsWide 930 oddCrossLitB0P21N20 +
      (gramNodeWeight 21 21 : ℤ) * pairsWide 930 oddCrossLitB0P21N21 +
      (gramNodeWeight 21 22 : ℤ) * pairsWide 930 oddCrossLitB0P21N22 +
      (gramNodeWeight 21 23 : ℤ) * pairsWide 930 oddCrossLitB0P21N23 +
      (gramNodeWeight 21 24 : ℤ) * pairsWide 930 oddCrossLitB0P21N24 +
      (gramNodeWeight 21 25 : ℤ) * pairsWide 930 oddCrossLitB0P21N25 +
      (gramNodeWeight 21 26 : ℤ) * pairsWide 930 oddCrossLitB0P21N26 +
      (gramNodeWeight 21 27 : ℤ) * pairsWide 930 oddCrossLitB0P21N27 +
      (gramNodeWeight 21 28 : ℤ) * pairsWide 930 oddCrossLitB0P21N28 +
      (gramNodeWeight 21 29 : ℤ) * pairsWide 930 oddCrossLitB0P21N29 +
      (gramNodeWeight 21 30 : ℤ) * pairsWide 930 oddCrossLitB0P21N30 +
      (gramNodeWeight 21 31 : ℤ) * pairsWide 930 oddCrossLitB0P21N31 +
      zBias 256 930))

/-- The literal of panel `21` of the block `0` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB0P21 :
    (oddCrossPanelLitB0P21 : ℤ) = oddCrossPanelSum 0 21 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB0P21 : ℤ) =
      (gramNodeWeight 21 0 : ℤ) * pairsWide 930 oddCrossLitB0P21N0 +
      (gramNodeWeight 21 1 : ℤ) * pairsWide 930 oddCrossLitB0P21N1 +
      (gramNodeWeight 21 2 : ℤ) * pairsWide 930 oddCrossLitB0P21N2 +
      (gramNodeWeight 21 3 : ℤ) * pairsWide 930 oddCrossLitB0P21N3 +
      (gramNodeWeight 21 4 : ℤ) * pairsWide 930 oddCrossLitB0P21N4 +
      (gramNodeWeight 21 5 : ℤ) * pairsWide 930 oddCrossLitB0P21N5 +
      (gramNodeWeight 21 6 : ℤ) * pairsWide 930 oddCrossLitB0P21N6 +
      (gramNodeWeight 21 7 : ℤ) * pairsWide 930 oddCrossLitB0P21N7 +
      (gramNodeWeight 21 8 : ℤ) * pairsWide 930 oddCrossLitB0P21N8 +
      (gramNodeWeight 21 9 : ℤ) * pairsWide 930 oddCrossLitB0P21N9 +
      (gramNodeWeight 21 10 : ℤ) * pairsWide 930 oddCrossLitB0P21N10 +
      (gramNodeWeight 21 11 : ℤ) * pairsWide 930 oddCrossLitB0P21N11 +
      (gramNodeWeight 21 12 : ℤ) * pairsWide 930 oddCrossLitB0P21N12 +
      (gramNodeWeight 21 13 : ℤ) * pairsWide 930 oddCrossLitB0P21N13 +
      (gramNodeWeight 21 14 : ℤ) * pairsWide 930 oddCrossLitB0P21N14 +
      (gramNodeWeight 21 15 : ℤ) * pairsWide 930 oddCrossLitB0P21N15 +
      (gramNodeWeight 21 16 : ℤ) * pairsWide 930 oddCrossLitB0P21N16 +
      (gramNodeWeight 21 17 : ℤ) * pairsWide 930 oddCrossLitB0P21N17 +
      (gramNodeWeight 21 18 : ℤ) * pairsWide 930 oddCrossLitB0P21N18 +
      (gramNodeWeight 21 19 : ℤ) * pairsWide 930 oddCrossLitB0P21N19 +
      (gramNodeWeight 21 20 : ℤ) * pairsWide 930 oddCrossLitB0P21N20 +
      (gramNodeWeight 21 21 : ℤ) * pairsWide 930 oddCrossLitB0P21N21 +
      (gramNodeWeight 21 22 : ℤ) * pairsWide 930 oddCrossLitB0P21N22 +
      (gramNodeWeight 21 23 : ℤ) * pairsWide 930 oddCrossLitB0P21N23 +
      (gramNodeWeight 21 24 : ℤ) * pairsWide 930 oddCrossLitB0P21N24 +
      (gramNodeWeight 21 25 : ℤ) * pairsWide 930 oddCrossLitB0P21N25 +
      (gramNodeWeight 21 26 : ℤ) * pairsWide 930 oddCrossLitB0P21N26 +
      (gramNodeWeight 21 27 : ℤ) * pairsWide 930 oddCrossLitB0P21N27 +
      (gramNodeWeight 21 28 : ℤ) * pairsWide 930 oddCrossLitB0P21N28 +
      (gramNodeWeight 21 29 : ℤ) * pairsWide 930 oddCrossLitB0P21N29 +
      (gramNodeWeight 21 30 : ℤ) * pairsWide 930 oddCrossLitB0P21N30 +
      (gramNodeWeight 21 31 : ℤ) * pairsWide 930 oddCrossLitB0P21N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB0P21 : ℤ) =
          (gramNodeWeight 21 0 : ℤ) * pairsWide 930 oddCrossLitB0P21N0 +
          (gramNodeWeight 21 1 : ℤ) * pairsWide 930 oddCrossLitB0P21N1 +
          (gramNodeWeight 21 2 : ℤ) * pairsWide 930 oddCrossLitB0P21N2 +
          (gramNodeWeight 21 3 : ℤ) * pairsWide 930 oddCrossLitB0P21N3 +
          (gramNodeWeight 21 4 : ℤ) * pairsWide 930 oddCrossLitB0P21N4 +
          (gramNodeWeight 21 5 : ℤ) * pairsWide 930 oddCrossLitB0P21N5 +
          (gramNodeWeight 21 6 : ℤ) * pairsWide 930 oddCrossLitB0P21N6 +
          (gramNodeWeight 21 7 : ℤ) * pairsWide 930 oddCrossLitB0P21N7 +
          (gramNodeWeight 21 8 : ℤ) * pairsWide 930 oddCrossLitB0P21N8 +
          (gramNodeWeight 21 9 : ℤ) * pairsWide 930 oddCrossLitB0P21N9 +
          (gramNodeWeight 21 10 : ℤ) * pairsWide 930 oddCrossLitB0P21N10 +
          (gramNodeWeight 21 11 : ℤ) * pairsWide 930 oddCrossLitB0P21N11 +
          (gramNodeWeight 21 12 : ℤ) * pairsWide 930 oddCrossLitB0P21N12 +
          (gramNodeWeight 21 13 : ℤ) * pairsWide 930 oddCrossLitB0P21N13 +
          (gramNodeWeight 21 14 : ℤ) * pairsWide 930 oddCrossLitB0P21N14 +
          (gramNodeWeight 21 15 : ℤ) * pairsWide 930 oddCrossLitB0P21N15 +
          (gramNodeWeight 21 16 : ℤ) * pairsWide 930 oddCrossLitB0P21N16 +
          (gramNodeWeight 21 17 : ℤ) * pairsWide 930 oddCrossLitB0P21N17 +
          (gramNodeWeight 21 18 : ℤ) * pairsWide 930 oddCrossLitB0P21N18 +
          (gramNodeWeight 21 19 : ℤ) * pairsWide 930 oddCrossLitB0P21N19 +
          (gramNodeWeight 21 20 : ℤ) * pairsWide 930 oddCrossLitB0P21N20 +
          (gramNodeWeight 21 21 : ℤ) * pairsWide 930 oddCrossLitB0P21N21 +
          (gramNodeWeight 21 22 : ℤ) * pairsWide 930 oddCrossLitB0P21N22 +
          (gramNodeWeight 21 23 : ℤ) * pairsWide 930 oddCrossLitB0P21N23 +
          (gramNodeWeight 21 24 : ℤ) * pairsWide 930 oddCrossLitB0P21N24 +
          (gramNodeWeight 21 25 : ℤ) * pairsWide 930 oddCrossLitB0P21N25 +
          (gramNodeWeight 21 26 : ℤ) * pairsWide 930 oddCrossLitB0P21N26 +
          (gramNodeWeight 21 27 : ℤ) * pairsWide 930 oddCrossLitB0P21N27 +
          (gramNodeWeight 21 28 : ℤ) * pairsWide 930 oddCrossLitB0P21N28 +
          (gramNodeWeight 21 29 : ℤ) * pairsWide 930 oddCrossLitB0P21N29 +
          (gramNodeWeight 21 30 : ℤ) * pairsWide 930 oddCrossLitB0P21N30 +
          (gramNodeWeight 21 31 : ℤ) * pairsWide 930 oddCrossLitB0P21N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB0P21N0.1, oddCrossB0P21N1.1, oddCrossB0P21N2.1,
    oddCrossB0P21N3.1, oddCrossB0P21N4.1, oddCrossB0P21N5.1,
    oddCrossB0P21N6.1, oddCrossB0P21N7.1, oddCrossB0P21N8.1,
    oddCrossB0P21N9.1, oddCrossB0P21N10.1, oddCrossB0P21N11.1,
    oddCrossB0P21N12.1, oddCrossB0P21N13.1, oddCrossB0P21N14.1,
    oddCrossB0P21N15.1, oddCrossB0P21N16.1, oddCrossB0P21N17.1,
    oddCrossB0P21N18.1, oddCrossB0P21N19.1, oddCrossB0P21N20.1,
    oddCrossB0P21N21.1, oddCrossB0P21N22.1, oddCrossB0P21N23.1,
    oddCrossB0P21N24.1, oddCrossB0P21N25.1, oddCrossB0P21N26.1,
    oddCrossB0P21N27.1, oddCrossB0P21N28.1, oddCrossB0P21N29.1,
    oddCrossB0P21N30.1, oddCrossB0P21N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
