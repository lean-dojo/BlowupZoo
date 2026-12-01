/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1P14A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1P14B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1P14A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B1P14B

/-!
# The kernel of the cross pairs of the block `1` on panel `14`

## Motivation

What do the `32` nodes of panel `14` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `5` to `9`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB1P14`, `oddCrossAbsB1P14` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB1P14`, `oddCrossPanelB1P14` (one example): the literal is
  `oddCrossPanelSum 1 14` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B1P14A.lean` and `B1P14B.lean`. `B1Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `14` the output of `oddCrossOut 1` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB1P14 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 1 14 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB1P14N0, oddCrossFlagB1P14N1, oddCrossFlagB1P14N2,
    oddCrossFlagB1P14N3, oddCrossFlagB1P14N4, oddCrossFlagB1P14N5,
    oddCrossFlagB1P14N6, oddCrossFlagB1P14N7, oddCrossFlagB1P14N8,
    oddCrossFlagB1P14N9, oddCrossFlagB1P14N10, oddCrossFlagB1P14N11,
    oddCrossFlagB1P14N12, oddCrossFlagB1P14N13, oddCrossFlagB1P14N14,
    oddCrossFlagB1P14N15, oddCrossFlagB1P14N16, oddCrossFlagB1P14N17,
    oddCrossFlagB1P14N18, oddCrossFlagB1P14N19, oddCrossFlagB1P14N20,
    oddCrossFlagB1P14N21, oddCrossFlagB1P14N22, oddCrossFlagB1P14N23,
    oddCrossFlagB1P14N24, oddCrossFlagB1P14N25, oddCrossFlagB1P14N26,
    oddCrossFlagB1P14N27, oddCrossFlagB1P14N28, oddCrossFlagB1P14N29,
    oddCrossFlagB1P14N30, oddCrossFlagB1P14N31]

/-- At all `32` nodes of panel `14` the sums of the coefficients of the table rows of the five
stored fields of the block `1` pass their test. -/
theorem oddCrossAbsB1P14 : ∀ i < 32, oddCrossAbsOk 1 14 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB1P14N0.2, oddCrossB1P14N1.2, oddCrossB1P14N2.2,
    oddCrossB1P14N3.2, oddCrossB1P14N4.2, oddCrossB1P14N5.2,
    oddCrossB1P14N6.2, oddCrossB1P14N7.2, oddCrossB1P14N8.2,
    oddCrossB1P14N9.2, oddCrossB1P14N10.2, oddCrossB1P14N11.2,
    oddCrossB1P14N12.2, oddCrossB1P14N13.2, oddCrossB1P14N14.2,
    oddCrossB1P14N15.2, oddCrossB1P14N16.2, oddCrossB1P14N17.2,
    oddCrossB1P14N18.2, oddCrossB1P14N19.2, oddCrossB1P14N20.2,
    oddCrossB1P14N21.2, oddCrossB1P14N22.2, oddCrossB1P14N23.2,
    oddCrossB1P14N24.2, oddCrossB1P14N25.2, oddCrossB1P14N26.2,
    oddCrossB1P14N27.2, oddCrossB1P14N28.2, oddCrossB1P14N29.2,
    oddCrossB1P14N30.2, oddCrossB1P14N31.2]

/-- The pair rows of the `32` nodes of panel `14` of the block `1` with the node weights, plus
the bias. -/
def oddCrossPanelLitB1P14 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 14 0 : ℤ) * pairsWide 930 oddCrossLitB1P14N0 +
      (gramNodeWeight 14 1 : ℤ) * pairsWide 930 oddCrossLitB1P14N1 +
      (gramNodeWeight 14 2 : ℤ) * pairsWide 930 oddCrossLitB1P14N2 +
      (gramNodeWeight 14 3 : ℤ) * pairsWide 930 oddCrossLitB1P14N3 +
      (gramNodeWeight 14 4 : ℤ) * pairsWide 930 oddCrossLitB1P14N4 +
      (gramNodeWeight 14 5 : ℤ) * pairsWide 930 oddCrossLitB1P14N5 +
      (gramNodeWeight 14 6 : ℤ) * pairsWide 930 oddCrossLitB1P14N6 +
      (gramNodeWeight 14 7 : ℤ) * pairsWide 930 oddCrossLitB1P14N7 +
      (gramNodeWeight 14 8 : ℤ) * pairsWide 930 oddCrossLitB1P14N8 +
      (gramNodeWeight 14 9 : ℤ) * pairsWide 930 oddCrossLitB1P14N9 +
      (gramNodeWeight 14 10 : ℤ) * pairsWide 930 oddCrossLitB1P14N10 +
      (gramNodeWeight 14 11 : ℤ) * pairsWide 930 oddCrossLitB1P14N11 +
      (gramNodeWeight 14 12 : ℤ) * pairsWide 930 oddCrossLitB1P14N12 +
      (gramNodeWeight 14 13 : ℤ) * pairsWide 930 oddCrossLitB1P14N13 +
      (gramNodeWeight 14 14 : ℤ) * pairsWide 930 oddCrossLitB1P14N14 +
      (gramNodeWeight 14 15 : ℤ) * pairsWide 930 oddCrossLitB1P14N15 +
      (gramNodeWeight 14 16 : ℤ) * pairsWide 930 oddCrossLitB1P14N16 +
      (gramNodeWeight 14 17 : ℤ) * pairsWide 930 oddCrossLitB1P14N17 +
      (gramNodeWeight 14 18 : ℤ) * pairsWide 930 oddCrossLitB1P14N18 +
      (gramNodeWeight 14 19 : ℤ) * pairsWide 930 oddCrossLitB1P14N19 +
      (gramNodeWeight 14 20 : ℤ) * pairsWide 930 oddCrossLitB1P14N20 +
      (gramNodeWeight 14 21 : ℤ) * pairsWide 930 oddCrossLitB1P14N21 +
      (gramNodeWeight 14 22 : ℤ) * pairsWide 930 oddCrossLitB1P14N22 +
      (gramNodeWeight 14 23 : ℤ) * pairsWide 930 oddCrossLitB1P14N23 +
      (gramNodeWeight 14 24 : ℤ) * pairsWide 930 oddCrossLitB1P14N24 +
      (gramNodeWeight 14 25 : ℤ) * pairsWide 930 oddCrossLitB1P14N25 +
      (gramNodeWeight 14 26 : ℤ) * pairsWide 930 oddCrossLitB1P14N26 +
      (gramNodeWeight 14 27 : ℤ) * pairsWide 930 oddCrossLitB1P14N27 +
      (gramNodeWeight 14 28 : ℤ) * pairsWide 930 oddCrossLitB1P14N28 +
      (gramNodeWeight 14 29 : ℤ) * pairsWide 930 oddCrossLitB1P14N29 +
      (gramNodeWeight 14 30 : ℤ) * pairsWide 930 oddCrossLitB1P14N30 +
      (gramNodeWeight 14 31 : ℤ) * pairsWide 930 oddCrossLitB1P14N31 +
      zBias 256 930))

/-- The literal of panel `14` of the block `1` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB1P14 :
    (oddCrossPanelLitB1P14 : ℤ) = oddCrossPanelSum 1 14 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB1P14 : ℤ) =
      (gramNodeWeight 14 0 : ℤ) * pairsWide 930 oddCrossLitB1P14N0 +
      (gramNodeWeight 14 1 : ℤ) * pairsWide 930 oddCrossLitB1P14N1 +
      (gramNodeWeight 14 2 : ℤ) * pairsWide 930 oddCrossLitB1P14N2 +
      (gramNodeWeight 14 3 : ℤ) * pairsWide 930 oddCrossLitB1P14N3 +
      (gramNodeWeight 14 4 : ℤ) * pairsWide 930 oddCrossLitB1P14N4 +
      (gramNodeWeight 14 5 : ℤ) * pairsWide 930 oddCrossLitB1P14N5 +
      (gramNodeWeight 14 6 : ℤ) * pairsWide 930 oddCrossLitB1P14N6 +
      (gramNodeWeight 14 7 : ℤ) * pairsWide 930 oddCrossLitB1P14N7 +
      (gramNodeWeight 14 8 : ℤ) * pairsWide 930 oddCrossLitB1P14N8 +
      (gramNodeWeight 14 9 : ℤ) * pairsWide 930 oddCrossLitB1P14N9 +
      (gramNodeWeight 14 10 : ℤ) * pairsWide 930 oddCrossLitB1P14N10 +
      (gramNodeWeight 14 11 : ℤ) * pairsWide 930 oddCrossLitB1P14N11 +
      (gramNodeWeight 14 12 : ℤ) * pairsWide 930 oddCrossLitB1P14N12 +
      (gramNodeWeight 14 13 : ℤ) * pairsWide 930 oddCrossLitB1P14N13 +
      (gramNodeWeight 14 14 : ℤ) * pairsWide 930 oddCrossLitB1P14N14 +
      (gramNodeWeight 14 15 : ℤ) * pairsWide 930 oddCrossLitB1P14N15 +
      (gramNodeWeight 14 16 : ℤ) * pairsWide 930 oddCrossLitB1P14N16 +
      (gramNodeWeight 14 17 : ℤ) * pairsWide 930 oddCrossLitB1P14N17 +
      (gramNodeWeight 14 18 : ℤ) * pairsWide 930 oddCrossLitB1P14N18 +
      (gramNodeWeight 14 19 : ℤ) * pairsWide 930 oddCrossLitB1P14N19 +
      (gramNodeWeight 14 20 : ℤ) * pairsWide 930 oddCrossLitB1P14N20 +
      (gramNodeWeight 14 21 : ℤ) * pairsWide 930 oddCrossLitB1P14N21 +
      (gramNodeWeight 14 22 : ℤ) * pairsWide 930 oddCrossLitB1P14N22 +
      (gramNodeWeight 14 23 : ℤ) * pairsWide 930 oddCrossLitB1P14N23 +
      (gramNodeWeight 14 24 : ℤ) * pairsWide 930 oddCrossLitB1P14N24 +
      (gramNodeWeight 14 25 : ℤ) * pairsWide 930 oddCrossLitB1P14N25 +
      (gramNodeWeight 14 26 : ℤ) * pairsWide 930 oddCrossLitB1P14N26 +
      (gramNodeWeight 14 27 : ℤ) * pairsWide 930 oddCrossLitB1P14N27 +
      (gramNodeWeight 14 28 : ℤ) * pairsWide 930 oddCrossLitB1P14N28 +
      (gramNodeWeight 14 29 : ℤ) * pairsWide 930 oddCrossLitB1P14N29 +
      (gramNodeWeight 14 30 : ℤ) * pairsWide 930 oddCrossLitB1P14N30 +
      (gramNodeWeight 14 31 : ℤ) * pairsWide 930 oddCrossLitB1P14N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB1P14 : ℤ) =
          (gramNodeWeight 14 0 : ℤ) * pairsWide 930 oddCrossLitB1P14N0 +
          (gramNodeWeight 14 1 : ℤ) * pairsWide 930 oddCrossLitB1P14N1 +
          (gramNodeWeight 14 2 : ℤ) * pairsWide 930 oddCrossLitB1P14N2 +
          (gramNodeWeight 14 3 : ℤ) * pairsWide 930 oddCrossLitB1P14N3 +
          (gramNodeWeight 14 4 : ℤ) * pairsWide 930 oddCrossLitB1P14N4 +
          (gramNodeWeight 14 5 : ℤ) * pairsWide 930 oddCrossLitB1P14N5 +
          (gramNodeWeight 14 6 : ℤ) * pairsWide 930 oddCrossLitB1P14N6 +
          (gramNodeWeight 14 7 : ℤ) * pairsWide 930 oddCrossLitB1P14N7 +
          (gramNodeWeight 14 8 : ℤ) * pairsWide 930 oddCrossLitB1P14N8 +
          (gramNodeWeight 14 9 : ℤ) * pairsWide 930 oddCrossLitB1P14N9 +
          (gramNodeWeight 14 10 : ℤ) * pairsWide 930 oddCrossLitB1P14N10 +
          (gramNodeWeight 14 11 : ℤ) * pairsWide 930 oddCrossLitB1P14N11 +
          (gramNodeWeight 14 12 : ℤ) * pairsWide 930 oddCrossLitB1P14N12 +
          (gramNodeWeight 14 13 : ℤ) * pairsWide 930 oddCrossLitB1P14N13 +
          (gramNodeWeight 14 14 : ℤ) * pairsWide 930 oddCrossLitB1P14N14 +
          (gramNodeWeight 14 15 : ℤ) * pairsWide 930 oddCrossLitB1P14N15 +
          (gramNodeWeight 14 16 : ℤ) * pairsWide 930 oddCrossLitB1P14N16 +
          (gramNodeWeight 14 17 : ℤ) * pairsWide 930 oddCrossLitB1P14N17 +
          (gramNodeWeight 14 18 : ℤ) * pairsWide 930 oddCrossLitB1P14N18 +
          (gramNodeWeight 14 19 : ℤ) * pairsWide 930 oddCrossLitB1P14N19 +
          (gramNodeWeight 14 20 : ℤ) * pairsWide 930 oddCrossLitB1P14N20 +
          (gramNodeWeight 14 21 : ℤ) * pairsWide 930 oddCrossLitB1P14N21 +
          (gramNodeWeight 14 22 : ℤ) * pairsWide 930 oddCrossLitB1P14N22 +
          (gramNodeWeight 14 23 : ℤ) * pairsWide 930 oddCrossLitB1P14N23 +
          (gramNodeWeight 14 24 : ℤ) * pairsWide 930 oddCrossLitB1P14N24 +
          (gramNodeWeight 14 25 : ℤ) * pairsWide 930 oddCrossLitB1P14N25 +
          (gramNodeWeight 14 26 : ℤ) * pairsWide 930 oddCrossLitB1P14N26 +
          (gramNodeWeight 14 27 : ℤ) * pairsWide 930 oddCrossLitB1P14N27 +
          (gramNodeWeight 14 28 : ℤ) * pairsWide 930 oddCrossLitB1P14N28 +
          (gramNodeWeight 14 29 : ℤ) * pairsWide 930 oddCrossLitB1P14N29 +
          (gramNodeWeight 14 30 : ℤ) * pairsWide 930 oddCrossLitB1P14N30 +
          (gramNodeWeight 14 31 : ℤ) * pairsWide 930 oddCrossLitB1P14N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB1P14N0.1, oddCrossB1P14N1.1, oddCrossB1P14N2.1,
    oddCrossB1P14N3.1, oddCrossB1P14N4.1, oddCrossB1P14N5.1,
    oddCrossB1P14N6.1, oddCrossB1P14N7.1, oddCrossB1P14N8.1,
    oddCrossB1P14N9.1, oddCrossB1P14N10.1, oddCrossB1P14N11.1,
    oddCrossB1P14N12.1, oddCrossB1P14N13.1, oddCrossB1P14N14.1,
    oddCrossB1P14N15.1, oddCrossB1P14N16.1, oddCrossB1P14N17.1,
    oddCrossB1P14N18.1, oddCrossB1P14N19.1, oddCrossB1P14N20.1,
    oddCrossB1P14N21.1, oddCrossB1P14N22.1, oddCrossB1P14N23.1,
    oddCrossB1P14N24.1, oddCrossB1P14N25.1, oddCrossB1P14N26.1,
    oddCrossB1P14N27.1, oddCrossB1P14N28.1, oddCrossB1P14N29.1,
    oddCrossB1P14N30.1, oddCrossB1P14N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
