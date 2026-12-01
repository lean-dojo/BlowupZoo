/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P19A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P19B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P19A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P19B

/-!
# The kernel of the block of the eigenfunction on panel `19`

## Motivation

What do the `32` nodes of panel `19` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP19`, `eigenCrossAbsP19` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP19`, `eigenCrossPanelP19` (one example): the literal is
  `eigenCrossPanelSum 19` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P19A.lean` and `P19B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `19` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP19 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 19 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP19N0, eigenCrossFlagP19N1, eigenCrossFlagP19N2,
    eigenCrossFlagP19N3, eigenCrossFlagP19N4, eigenCrossFlagP19N5,
    eigenCrossFlagP19N6, eigenCrossFlagP19N7, eigenCrossFlagP19N8,
    eigenCrossFlagP19N9, eigenCrossFlagP19N10, eigenCrossFlagP19N11,
    eigenCrossFlagP19N12, eigenCrossFlagP19N13, eigenCrossFlagP19N14,
    eigenCrossFlagP19N15, eigenCrossFlagP19N16, eigenCrossFlagP19N17,
    eigenCrossFlagP19N18, eigenCrossFlagP19N19, eigenCrossFlagP19N20,
    eigenCrossFlagP19N21, eigenCrossFlagP19N22, eigenCrossFlagP19N23,
    eigenCrossFlagP19N24, eigenCrossFlagP19N25, eigenCrossFlagP19N26,
    eigenCrossFlagP19N27, eigenCrossFlagP19N28, eigenCrossFlagP19N29,
    eigenCrossFlagP19N30, eigenCrossFlagP19N31]

/-- At all `32` nodes of panel `19` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP19 : ∀ i < 32, eigenCrossAbsOk 19 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP19N0.2, eigenCrossP19N1.2, eigenCrossP19N2.2,
    eigenCrossP19N3.2, eigenCrossP19N4.2, eigenCrossP19N5.2,
    eigenCrossP19N6.2, eigenCrossP19N7.2, eigenCrossP19N8.2,
    eigenCrossP19N9.2, eigenCrossP19N10.2, eigenCrossP19N11.2,
    eigenCrossP19N12.2, eigenCrossP19N13.2, eigenCrossP19N14.2,
    eigenCrossP19N15.2, eigenCrossP19N16.2, eigenCrossP19N17.2,
    eigenCrossP19N18.2, eigenCrossP19N19.2, eigenCrossP19N20.2,
    eigenCrossP19N21.2, eigenCrossP19N22.2, eigenCrossP19N23.2,
    eigenCrossP19N24.2, eigenCrossP19N25.2, eigenCrossP19N26.2,
    eigenCrossP19N27.2, eigenCrossP19N28.2, eigenCrossP19N29.2,
    eigenCrossP19N30.2, eigenCrossP19N31.2]

/-- The pair rows of the `32` nodes of panel `19` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP19 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 19 0 : ℤ) * pairsWide 930 eigenCrossLitP19N0 +
      (gramNodeWeight 19 1 : ℤ) * pairsWide 930 eigenCrossLitP19N1 +
      (gramNodeWeight 19 2 : ℤ) * pairsWide 930 eigenCrossLitP19N2 +
      (gramNodeWeight 19 3 : ℤ) * pairsWide 930 eigenCrossLitP19N3 +
      (gramNodeWeight 19 4 : ℤ) * pairsWide 930 eigenCrossLitP19N4 +
      (gramNodeWeight 19 5 : ℤ) * pairsWide 930 eigenCrossLitP19N5 +
      (gramNodeWeight 19 6 : ℤ) * pairsWide 930 eigenCrossLitP19N6 +
      (gramNodeWeight 19 7 : ℤ) * pairsWide 930 eigenCrossLitP19N7 +
      (gramNodeWeight 19 8 : ℤ) * pairsWide 930 eigenCrossLitP19N8 +
      (gramNodeWeight 19 9 : ℤ) * pairsWide 930 eigenCrossLitP19N9 +
      (gramNodeWeight 19 10 : ℤ) * pairsWide 930 eigenCrossLitP19N10 +
      (gramNodeWeight 19 11 : ℤ) * pairsWide 930 eigenCrossLitP19N11 +
      (gramNodeWeight 19 12 : ℤ) * pairsWide 930 eigenCrossLitP19N12 +
      (gramNodeWeight 19 13 : ℤ) * pairsWide 930 eigenCrossLitP19N13 +
      (gramNodeWeight 19 14 : ℤ) * pairsWide 930 eigenCrossLitP19N14 +
      (gramNodeWeight 19 15 : ℤ) * pairsWide 930 eigenCrossLitP19N15 +
      (gramNodeWeight 19 16 : ℤ) * pairsWide 930 eigenCrossLitP19N16 +
      (gramNodeWeight 19 17 : ℤ) * pairsWide 930 eigenCrossLitP19N17 +
      (gramNodeWeight 19 18 : ℤ) * pairsWide 930 eigenCrossLitP19N18 +
      (gramNodeWeight 19 19 : ℤ) * pairsWide 930 eigenCrossLitP19N19 +
      (gramNodeWeight 19 20 : ℤ) * pairsWide 930 eigenCrossLitP19N20 +
      (gramNodeWeight 19 21 : ℤ) * pairsWide 930 eigenCrossLitP19N21 +
      (gramNodeWeight 19 22 : ℤ) * pairsWide 930 eigenCrossLitP19N22 +
      (gramNodeWeight 19 23 : ℤ) * pairsWide 930 eigenCrossLitP19N23 +
      (gramNodeWeight 19 24 : ℤ) * pairsWide 930 eigenCrossLitP19N24 +
      (gramNodeWeight 19 25 : ℤ) * pairsWide 930 eigenCrossLitP19N25 +
      (gramNodeWeight 19 26 : ℤ) * pairsWide 930 eigenCrossLitP19N26 +
      (gramNodeWeight 19 27 : ℤ) * pairsWide 930 eigenCrossLitP19N27 +
      (gramNodeWeight 19 28 : ℤ) * pairsWide 930 eigenCrossLitP19N28 +
      (gramNodeWeight 19 29 : ℤ) * pairsWide 930 eigenCrossLitP19N29 +
      (gramNodeWeight 19 30 : ℤ) * pairsWide 930 eigenCrossLitP19N30 +
      (gramNodeWeight 19 31 : ℤ) * pairsWide 930 eigenCrossLitP19N31 +
      zBias 256 930))

/-- The literal of panel `19` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP19 :
    (eigenCrossPanelLitP19 : ℤ) = eigenCrossPanelSum 19 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP19 : ℤ) =
      (gramNodeWeight 19 0 : ℤ) * pairsWide 930 eigenCrossLitP19N0 +
      (gramNodeWeight 19 1 : ℤ) * pairsWide 930 eigenCrossLitP19N1 +
      (gramNodeWeight 19 2 : ℤ) * pairsWide 930 eigenCrossLitP19N2 +
      (gramNodeWeight 19 3 : ℤ) * pairsWide 930 eigenCrossLitP19N3 +
      (gramNodeWeight 19 4 : ℤ) * pairsWide 930 eigenCrossLitP19N4 +
      (gramNodeWeight 19 5 : ℤ) * pairsWide 930 eigenCrossLitP19N5 +
      (gramNodeWeight 19 6 : ℤ) * pairsWide 930 eigenCrossLitP19N6 +
      (gramNodeWeight 19 7 : ℤ) * pairsWide 930 eigenCrossLitP19N7 +
      (gramNodeWeight 19 8 : ℤ) * pairsWide 930 eigenCrossLitP19N8 +
      (gramNodeWeight 19 9 : ℤ) * pairsWide 930 eigenCrossLitP19N9 +
      (gramNodeWeight 19 10 : ℤ) * pairsWide 930 eigenCrossLitP19N10 +
      (gramNodeWeight 19 11 : ℤ) * pairsWide 930 eigenCrossLitP19N11 +
      (gramNodeWeight 19 12 : ℤ) * pairsWide 930 eigenCrossLitP19N12 +
      (gramNodeWeight 19 13 : ℤ) * pairsWide 930 eigenCrossLitP19N13 +
      (gramNodeWeight 19 14 : ℤ) * pairsWide 930 eigenCrossLitP19N14 +
      (gramNodeWeight 19 15 : ℤ) * pairsWide 930 eigenCrossLitP19N15 +
      (gramNodeWeight 19 16 : ℤ) * pairsWide 930 eigenCrossLitP19N16 +
      (gramNodeWeight 19 17 : ℤ) * pairsWide 930 eigenCrossLitP19N17 +
      (gramNodeWeight 19 18 : ℤ) * pairsWide 930 eigenCrossLitP19N18 +
      (gramNodeWeight 19 19 : ℤ) * pairsWide 930 eigenCrossLitP19N19 +
      (gramNodeWeight 19 20 : ℤ) * pairsWide 930 eigenCrossLitP19N20 +
      (gramNodeWeight 19 21 : ℤ) * pairsWide 930 eigenCrossLitP19N21 +
      (gramNodeWeight 19 22 : ℤ) * pairsWide 930 eigenCrossLitP19N22 +
      (gramNodeWeight 19 23 : ℤ) * pairsWide 930 eigenCrossLitP19N23 +
      (gramNodeWeight 19 24 : ℤ) * pairsWide 930 eigenCrossLitP19N24 +
      (gramNodeWeight 19 25 : ℤ) * pairsWide 930 eigenCrossLitP19N25 +
      (gramNodeWeight 19 26 : ℤ) * pairsWide 930 eigenCrossLitP19N26 +
      (gramNodeWeight 19 27 : ℤ) * pairsWide 930 eigenCrossLitP19N27 +
      (gramNodeWeight 19 28 : ℤ) * pairsWide 930 eigenCrossLitP19N28 +
      (gramNodeWeight 19 29 : ℤ) * pairsWide 930 eigenCrossLitP19N29 +
      (gramNodeWeight 19 30 : ℤ) * pairsWide 930 eigenCrossLitP19N30 +
      (gramNodeWeight 19 31 : ℤ) * pairsWide 930 eigenCrossLitP19N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP19 : ℤ) =
          (gramNodeWeight 19 0 : ℤ) * pairsWide 930 eigenCrossLitP19N0 +
          (gramNodeWeight 19 1 : ℤ) * pairsWide 930 eigenCrossLitP19N1 +
          (gramNodeWeight 19 2 : ℤ) * pairsWide 930 eigenCrossLitP19N2 +
          (gramNodeWeight 19 3 : ℤ) * pairsWide 930 eigenCrossLitP19N3 +
          (gramNodeWeight 19 4 : ℤ) * pairsWide 930 eigenCrossLitP19N4 +
          (gramNodeWeight 19 5 : ℤ) * pairsWide 930 eigenCrossLitP19N5 +
          (gramNodeWeight 19 6 : ℤ) * pairsWide 930 eigenCrossLitP19N6 +
          (gramNodeWeight 19 7 : ℤ) * pairsWide 930 eigenCrossLitP19N7 +
          (gramNodeWeight 19 8 : ℤ) * pairsWide 930 eigenCrossLitP19N8 +
          (gramNodeWeight 19 9 : ℤ) * pairsWide 930 eigenCrossLitP19N9 +
          (gramNodeWeight 19 10 : ℤ) * pairsWide 930 eigenCrossLitP19N10 +
          (gramNodeWeight 19 11 : ℤ) * pairsWide 930 eigenCrossLitP19N11 +
          (gramNodeWeight 19 12 : ℤ) * pairsWide 930 eigenCrossLitP19N12 +
          (gramNodeWeight 19 13 : ℤ) * pairsWide 930 eigenCrossLitP19N13 +
          (gramNodeWeight 19 14 : ℤ) * pairsWide 930 eigenCrossLitP19N14 +
          (gramNodeWeight 19 15 : ℤ) * pairsWide 930 eigenCrossLitP19N15 +
          (gramNodeWeight 19 16 : ℤ) * pairsWide 930 eigenCrossLitP19N16 +
          (gramNodeWeight 19 17 : ℤ) * pairsWide 930 eigenCrossLitP19N17 +
          (gramNodeWeight 19 18 : ℤ) * pairsWide 930 eigenCrossLitP19N18 +
          (gramNodeWeight 19 19 : ℤ) * pairsWide 930 eigenCrossLitP19N19 +
          (gramNodeWeight 19 20 : ℤ) * pairsWide 930 eigenCrossLitP19N20 +
          (gramNodeWeight 19 21 : ℤ) * pairsWide 930 eigenCrossLitP19N21 +
          (gramNodeWeight 19 22 : ℤ) * pairsWide 930 eigenCrossLitP19N22 +
          (gramNodeWeight 19 23 : ℤ) * pairsWide 930 eigenCrossLitP19N23 +
          (gramNodeWeight 19 24 : ℤ) * pairsWide 930 eigenCrossLitP19N24 +
          (gramNodeWeight 19 25 : ℤ) * pairsWide 930 eigenCrossLitP19N25 +
          (gramNodeWeight 19 26 : ℤ) * pairsWide 930 eigenCrossLitP19N26 +
          (gramNodeWeight 19 27 : ℤ) * pairsWide 930 eigenCrossLitP19N27 +
          (gramNodeWeight 19 28 : ℤ) * pairsWide 930 eigenCrossLitP19N28 +
          (gramNodeWeight 19 29 : ℤ) * pairsWide 930 eigenCrossLitP19N29 +
          (gramNodeWeight 19 30 : ℤ) * pairsWide 930 eigenCrossLitP19N30 +
          (gramNodeWeight 19 31 : ℤ) * pairsWide 930 eigenCrossLitP19N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP19N0.1, eigenCrossP19N1.1, eigenCrossP19N2.1,
    eigenCrossP19N3.1, eigenCrossP19N4.1, eigenCrossP19N5.1,
    eigenCrossP19N6.1, eigenCrossP19N7.1, eigenCrossP19N8.1,
    eigenCrossP19N9.1, eigenCrossP19N10.1, eigenCrossP19N11.1,
    eigenCrossP19N12.1, eigenCrossP19N13.1, eigenCrossP19N14.1,
    eigenCrossP19N15.1, eigenCrossP19N16.1, eigenCrossP19N17.1,
    eigenCrossP19N18.1, eigenCrossP19N19.1, eigenCrossP19N20.1,
    eigenCrossP19N21.1, eigenCrossP19N22.1, eigenCrossP19N23.1,
    eigenCrossP19N24.1, eigenCrossP19N25.1, eigenCrossP19N26.1,
    eigenCrossP19N27.1, eigenCrossP19N28.1, eigenCrossP19N29.1,
    eigenCrossP19N30.1, eigenCrossP19N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
