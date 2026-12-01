/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P18A
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P18B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P18A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCross.B2P18B

/-!
# The kernel of the cross pairs of the block `2` on panel `18`

## Motivation

What do the `32` nodes of panel `18` of the radial rule add to the pairings of the fields `Q ψ̄_i`
with the stored fields `10` to `14`, behind the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `oddCrossFlagsB2P18`, `oddCrossAbsB2P18` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `oddCrossPanelLitB2P18`, `oddCrossPanelB2P18` (one example): the literal is
  `oddCrossPanelSum 2 18` plus the bias.

## Relations

`oddCrossPanelSum`, `oddCrossOut`, `oddCrossAbsOk` (`Exact/OddFields/BallCrossPrograms.lean`),
`sectorQPanelSum` (`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and
`pairsWide`, the nodes of `B2P18A.lean` and `B2P18B.lean`. `B2Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `18` the output of `oddCrossOut 2` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem oddCrossFlagsB2P18 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut 2 18 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddCrossFlagB2P18N0, oddCrossFlagB2P18N1, oddCrossFlagB2P18N2,
    oddCrossFlagB2P18N3, oddCrossFlagB2P18N4, oddCrossFlagB2P18N5,
    oddCrossFlagB2P18N6, oddCrossFlagB2P18N7, oddCrossFlagB2P18N8,
    oddCrossFlagB2P18N9, oddCrossFlagB2P18N10, oddCrossFlagB2P18N11,
    oddCrossFlagB2P18N12, oddCrossFlagB2P18N13, oddCrossFlagB2P18N14,
    oddCrossFlagB2P18N15, oddCrossFlagB2P18N16, oddCrossFlagB2P18N17,
    oddCrossFlagB2P18N18, oddCrossFlagB2P18N19, oddCrossFlagB2P18N20,
    oddCrossFlagB2P18N21, oddCrossFlagB2P18N22, oddCrossFlagB2P18N23,
    oddCrossFlagB2P18N24, oddCrossFlagB2P18N25, oddCrossFlagB2P18N26,
    oddCrossFlagB2P18N27, oddCrossFlagB2P18N28, oddCrossFlagB2P18N29,
    oddCrossFlagB2P18N30, oddCrossFlagB2P18N31]

/-- At all `32` nodes of panel `18` the sums of the coefficients of the table rows of the five
stored fields of the block `2` pass their test. -/
theorem oddCrossAbsB2P18 : ∀ i < 32, oddCrossAbsOk 2 18 i = true := by
  intro i hi
  interval_cases i
  exacts [oddCrossB2P18N0.2, oddCrossB2P18N1.2, oddCrossB2P18N2.2,
    oddCrossB2P18N3.2, oddCrossB2P18N4.2, oddCrossB2P18N5.2,
    oddCrossB2P18N6.2, oddCrossB2P18N7.2, oddCrossB2P18N8.2,
    oddCrossB2P18N9.2, oddCrossB2P18N10.2, oddCrossB2P18N11.2,
    oddCrossB2P18N12.2, oddCrossB2P18N13.2, oddCrossB2P18N14.2,
    oddCrossB2P18N15.2, oddCrossB2P18N16.2, oddCrossB2P18N17.2,
    oddCrossB2P18N18.2, oddCrossB2P18N19.2, oddCrossB2P18N20.2,
    oddCrossB2P18N21.2, oddCrossB2P18N22.2, oddCrossB2P18N23.2,
    oddCrossB2P18N24.2, oddCrossB2P18N25.2, oddCrossB2P18N26.2,
    oddCrossB2P18N27.2, oddCrossB2P18N28.2, oddCrossB2P18N29.2,
    oddCrossB2P18N30.2, oddCrossB2P18N31.2]

/-- The pair rows of the `32` nodes of panel `18` of the block `2` with the node weights, plus
the bias. -/
def oddCrossPanelLitB2P18 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 18 0 : ℤ) * pairsWide 930 oddCrossLitB2P18N0 +
      (gramNodeWeight 18 1 : ℤ) * pairsWide 930 oddCrossLitB2P18N1 +
      (gramNodeWeight 18 2 : ℤ) * pairsWide 930 oddCrossLitB2P18N2 +
      (gramNodeWeight 18 3 : ℤ) * pairsWide 930 oddCrossLitB2P18N3 +
      (gramNodeWeight 18 4 : ℤ) * pairsWide 930 oddCrossLitB2P18N4 +
      (gramNodeWeight 18 5 : ℤ) * pairsWide 930 oddCrossLitB2P18N5 +
      (gramNodeWeight 18 6 : ℤ) * pairsWide 930 oddCrossLitB2P18N6 +
      (gramNodeWeight 18 7 : ℤ) * pairsWide 930 oddCrossLitB2P18N7 +
      (gramNodeWeight 18 8 : ℤ) * pairsWide 930 oddCrossLitB2P18N8 +
      (gramNodeWeight 18 9 : ℤ) * pairsWide 930 oddCrossLitB2P18N9 +
      (gramNodeWeight 18 10 : ℤ) * pairsWide 930 oddCrossLitB2P18N10 +
      (gramNodeWeight 18 11 : ℤ) * pairsWide 930 oddCrossLitB2P18N11 +
      (gramNodeWeight 18 12 : ℤ) * pairsWide 930 oddCrossLitB2P18N12 +
      (gramNodeWeight 18 13 : ℤ) * pairsWide 930 oddCrossLitB2P18N13 +
      (gramNodeWeight 18 14 : ℤ) * pairsWide 930 oddCrossLitB2P18N14 +
      (gramNodeWeight 18 15 : ℤ) * pairsWide 930 oddCrossLitB2P18N15 +
      (gramNodeWeight 18 16 : ℤ) * pairsWide 930 oddCrossLitB2P18N16 +
      (gramNodeWeight 18 17 : ℤ) * pairsWide 930 oddCrossLitB2P18N17 +
      (gramNodeWeight 18 18 : ℤ) * pairsWide 930 oddCrossLitB2P18N18 +
      (gramNodeWeight 18 19 : ℤ) * pairsWide 930 oddCrossLitB2P18N19 +
      (gramNodeWeight 18 20 : ℤ) * pairsWide 930 oddCrossLitB2P18N20 +
      (gramNodeWeight 18 21 : ℤ) * pairsWide 930 oddCrossLitB2P18N21 +
      (gramNodeWeight 18 22 : ℤ) * pairsWide 930 oddCrossLitB2P18N22 +
      (gramNodeWeight 18 23 : ℤ) * pairsWide 930 oddCrossLitB2P18N23 +
      (gramNodeWeight 18 24 : ℤ) * pairsWide 930 oddCrossLitB2P18N24 +
      (gramNodeWeight 18 25 : ℤ) * pairsWide 930 oddCrossLitB2P18N25 +
      (gramNodeWeight 18 26 : ℤ) * pairsWide 930 oddCrossLitB2P18N26 +
      (gramNodeWeight 18 27 : ℤ) * pairsWide 930 oddCrossLitB2P18N27 +
      (gramNodeWeight 18 28 : ℤ) * pairsWide 930 oddCrossLitB2P18N28 +
      (gramNodeWeight 18 29 : ℤ) * pairsWide 930 oddCrossLitB2P18N29 +
      (gramNodeWeight 18 30 : ℤ) * pairsWide 930 oddCrossLitB2P18N30 +
      (gramNodeWeight 18 31 : ℤ) * pairsWide 930 oddCrossLitB2P18N31 +
      zBias 256 930))

/-- The literal of panel `18` of the block `2` is the sum of the `32` pair rows of its nodes with
the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus
`zBias 256 930`. -/
theorem oddCrossPanelB2P18 :
    (oddCrossPanelLitB2P18 : ℤ) = oddCrossPanelSum 2 18 + zBias 256 930 := by
  have hlit : (oddCrossPanelLitB2P18 : ℤ) =
      (gramNodeWeight 18 0 : ℤ) * pairsWide 930 oddCrossLitB2P18N0 +
      (gramNodeWeight 18 1 : ℤ) * pairsWide 930 oddCrossLitB2P18N1 +
      (gramNodeWeight 18 2 : ℤ) * pairsWide 930 oddCrossLitB2P18N2 +
      (gramNodeWeight 18 3 : ℤ) * pairsWide 930 oddCrossLitB2P18N3 +
      (gramNodeWeight 18 4 : ℤ) * pairsWide 930 oddCrossLitB2P18N4 +
      (gramNodeWeight 18 5 : ℤ) * pairsWide 930 oddCrossLitB2P18N5 +
      (gramNodeWeight 18 6 : ℤ) * pairsWide 930 oddCrossLitB2P18N6 +
      (gramNodeWeight 18 7 : ℤ) * pairsWide 930 oddCrossLitB2P18N7 +
      (gramNodeWeight 18 8 : ℤ) * pairsWide 930 oddCrossLitB2P18N8 +
      (gramNodeWeight 18 9 : ℤ) * pairsWide 930 oddCrossLitB2P18N9 +
      (gramNodeWeight 18 10 : ℤ) * pairsWide 930 oddCrossLitB2P18N10 +
      (gramNodeWeight 18 11 : ℤ) * pairsWide 930 oddCrossLitB2P18N11 +
      (gramNodeWeight 18 12 : ℤ) * pairsWide 930 oddCrossLitB2P18N12 +
      (gramNodeWeight 18 13 : ℤ) * pairsWide 930 oddCrossLitB2P18N13 +
      (gramNodeWeight 18 14 : ℤ) * pairsWide 930 oddCrossLitB2P18N14 +
      (gramNodeWeight 18 15 : ℤ) * pairsWide 930 oddCrossLitB2P18N15 +
      (gramNodeWeight 18 16 : ℤ) * pairsWide 930 oddCrossLitB2P18N16 +
      (gramNodeWeight 18 17 : ℤ) * pairsWide 930 oddCrossLitB2P18N17 +
      (gramNodeWeight 18 18 : ℤ) * pairsWide 930 oddCrossLitB2P18N18 +
      (gramNodeWeight 18 19 : ℤ) * pairsWide 930 oddCrossLitB2P18N19 +
      (gramNodeWeight 18 20 : ℤ) * pairsWide 930 oddCrossLitB2P18N20 +
      (gramNodeWeight 18 21 : ℤ) * pairsWide 930 oddCrossLitB2P18N21 +
      (gramNodeWeight 18 22 : ℤ) * pairsWide 930 oddCrossLitB2P18N22 +
      (gramNodeWeight 18 23 : ℤ) * pairsWide 930 oddCrossLitB2P18N23 +
      (gramNodeWeight 18 24 : ℤ) * pairsWide 930 oddCrossLitB2P18N24 +
      (gramNodeWeight 18 25 : ℤ) * pairsWide 930 oddCrossLitB2P18N25 +
      (gramNodeWeight 18 26 : ℤ) * pairsWide 930 oddCrossLitB2P18N26 +
      (gramNodeWeight 18 27 : ℤ) * pairsWide 930 oddCrossLitB2P18N27 +
      (gramNodeWeight 18 28 : ℤ) * pairsWide 930 oddCrossLitB2P18N28 +
      (gramNodeWeight 18 29 : ℤ) * pairsWide 930 oddCrossLitB2P18N29 +
      (gramNodeWeight 18 30 : ℤ) * pairsWide 930 oddCrossLitB2P18N30 +
      (gramNodeWeight 18 31 : ℤ) * pairsWide 930 oddCrossLitB2P18N31 +
      zBias 256 930 := by
    have key : decide ((oddCrossPanelLitB2P18 : ℤ) =
          (gramNodeWeight 18 0 : ℤ) * pairsWide 930 oddCrossLitB2P18N0 +
          (gramNodeWeight 18 1 : ℤ) * pairsWide 930 oddCrossLitB2P18N1 +
          (gramNodeWeight 18 2 : ℤ) * pairsWide 930 oddCrossLitB2P18N2 +
          (gramNodeWeight 18 3 : ℤ) * pairsWide 930 oddCrossLitB2P18N3 +
          (gramNodeWeight 18 4 : ℤ) * pairsWide 930 oddCrossLitB2P18N4 +
          (gramNodeWeight 18 5 : ℤ) * pairsWide 930 oddCrossLitB2P18N5 +
          (gramNodeWeight 18 6 : ℤ) * pairsWide 930 oddCrossLitB2P18N6 +
          (gramNodeWeight 18 7 : ℤ) * pairsWide 930 oddCrossLitB2P18N7 +
          (gramNodeWeight 18 8 : ℤ) * pairsWide 930 oddCrossLitB2P18N8 +
          (gramNodeWeight 18 9 : ℤ) * pairsWide 930 oddCrossLitB2P18N9 +
          (gramNodeWeight 18 10 : ℤ) * pairsWide 930 oddCrossLitB2P18N10 +
          (gramNodeWeight 18 11 : ℤ) * pairsWide 930 oddCrossLitB2P18N11 +
          (gramNodeWeight 18 12 : ℤ) * pairsWide 930 oddCrossLitB2P18N12 +
          (gramNodeWeight 18 13 : ℤ) * pairsWide 930 oddCrossLitB2P18N13 +
          (gramNodeWeight 18 14 : ℤ) * pairsWide 930 oddCrossLitB2P18N14 +
          (gramNodeWeight 18 15 : ℤ) * pairsWide 930 oddCrossLitB2P18N15 +
          (gramNodeWeight 18 16 : ℤ) * pairsWide 930 oddCrossLitB2P18N16 +
          (gramNodeWeight 18 17 : ℤ) * pairsWide 930 oddCrossLitB2P18N17 +
          (gramNodeWeight 18 18 : ℤ) * pairsWide 930 oddCrossLitB2P18N18 +
          (gramNodeWeight 18 19 : ℤ) * pairsWide 930 oddCrossLitB2P18N19 +
          (gramNodeWeight 18 20 : ℤ) * pairsWide 930 oddCrossLitB2P18N20 +
          (gramNodeWeight 18 21 : ℤ) * pairsWide 930 oddCrossLitB2P18N21 +
          (gramNodeWeight 18 22 : ℤ) * pairsWide 930 oddCrossLitB2P18N22 +
          (gramNodeWeight 18 23 : ℤ) * pairsWide 930 oddCrossLitB2P18N23 +
          (gramNodeWeight 18 24 : ℤ) * pairsWide 930 oddCrossLitB2P18N24 +
          (gramNodeWeight 18 25 : ℤ) * pairsWide 930 oddCrossLitB2P18N25 +
          (gramNodeWeight 18 26 : ℤ) * pairsWide 930 oddCrossLitB2P18N26 +
          (gramNodeWeight 18 27 : ℤ) * pairsWide 930 oddCrossLitB2P18N27 +
          (gramNodeWeight 18 28 : ℤ) * pairsWide 930 oddCrossLitB2P18N28 +
          (gramNodeWeight 18 29 : ℤ) * pairsWide 930 oddCrossLitB2P18N29 +
          (gramNodeWeight 18 30 : ℤ) * pairsWide 930 oddCrossLitB2P18N30 +
          (gramNodeWeight 18 31 : ℤ) * pairsWide 930 oddCrossLitB2P18N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold oddCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddCrossB2P18N0.1, oddCrossB2P18N1.1, oddCrossB2P18N2.1,
    oddCrossB2P18N3.1, oddCrossB2P18N4.1, oddCrossB2P18N5.1,
    oddCrossB2P18N6.1, oddCrossB2P18N7.1, oddCrossB2P18N8.1,
    oddCrossB2P18N9.1, oddCrossB2P18N10.1, oddCrossB2P18N11.1,
    oddCrossB2P18N12.1, oddCrossB2P18N13.1, oddCrossB2P18N14.1,
    oddCrossB2P18N15.1, oddCrossB2P18N16.1, oddCrossB2P18N17.1,
    oddCrossB2P18N18.1, oddCrossB2P18N19.1, oddCrossB2P18N20.1,
    oddCrossB2P18N21.1, oddCrossB2P18N22.1, oddCrossB2P18N23.1,
    oddCrossB2P18N24.1, oddCrossB2P18N25.1, oddCrossB2P18N26.1,
    oddCrossB2P18N27.1, oddCrossB2P18N28.1, oddCrossB2P18N29.1,
    oddCrossB2P18N30.1, oddCrossB2P18N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
