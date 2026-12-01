/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P27A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P27B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P27A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P27B

/-!
# The kernel of the block of the eigenfunction on panel `27`

## Motivation

What do the `32` nodes of panel `27` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP27`, `eigenCrossAbsP27` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP27`, `eigenCrossPanelP27` (one example): the literal is
  `eigenCrossPanelSum 27` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P27A.lean` and `P27B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `27` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP27 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 27 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP27N0, eigenCrossFlagP27N1, eigenCrossFlagP27N2,
    eigenCrossFlagP27N3, eigenCrossFlagP27N4, eigenCrossFlagP27N5,
    eigenCrossFlagP27N6, eigenCrossFlagP27N7, eigenCrossFlagP27N8,
    eigenCrossFlagP27N9, eigenCrossFlagP27N10, eigenCrossFlagP27N11,
    eigenCrossFlagP27N12, eigenCrossFlagP27N13, eigenCrossFlagP27N14,
    eigenCrossFlagP27N15, eigenCrossFlagP27N16, eigenCrossFlagP27N17,
    eigenCrossFlagP27N18, eigenCrossFlagP27N19, eigenCrossFlagP27N20,
    eigenCrossFlagP27N21, eigenCrossFlagP27N22, eigenCrossFlagP27N23,
    eigenCrossFlagP27N24, eigenCrossFlagP27N25, eigenCrossFlagP27N26,
    eigenCrossFlagP27N27, eigenCrossFlagP27N28, eigenCrossFlagP27N29,
    eigenCrossFlagP27N30, eigenCrossFlagP27N31]

/-- At all `32` nodes of panel `27` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP27 : ∀ i < 32, eigenCrossAbsOk 27 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP27N0.2, eigenCrossP27N1.2, eigenCrossP27N2.2,
    eigenCrossP27N3.2, eigenCrossP27N4.2, eigenCrossP27N5.2,
    eigenCrossP27N6.2, eigenCrossP27N7.2, eigenCrossP27N8.2,
    eigenCrossP27N9.2, eigenCrossP27N10.2, eigenCrossP27N11.2,
    eigenCrossP27N12.2, eigenCrossP27N13.2, eigenCrossP27N14.2,
    eigenCrossP27N15.2, eigenCrossP27N16.2, eigenCrossP27N17.2,
    eigenCrossP27N18.2, eigenCrossP27N19.2, eigenCrossP27N20.2,
    eigenCrossP27N21.2, eigenCrossP27N22.2, eigenCrossP27N23.2,
    eigenCrossP27N24.2, eigenCrossP27N25.2, eigenCrossP27N26.2,
    eigenCrossP27N27.2, eigenCrossP27N28.2, eigenCrossP27N29.2,
    eigenCrossP27N30.2, eigenCrossP27N31.2]

/-- The pair rows of the `32` nodes of panel `27` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP27 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 27 0 : ℤ) * pairsWide 930 eigenCrossLitP27N0 +
      (gramNodeWeight 27 1 : ℤ) * pairsWide 930 eigenCrossLitP27N1 +
      (gramNodeWeight 27 2 : ℤ) * pairsWide 930 eigenCrossLitP27N2 +
      (gramNodeWeight 27 3 : ℤ) * pairsWide 930 eigenCrossLitP27N3 +
      (gramNodeWeight 27 4 : ℤ) * pairsWide 930 eigenCrossLitP27N4 +
      (gramNodeWeight 27 5 : ℤ) * pairsWide 930 eigenCrossLitP27N5 +
      (gramNodeWeight 27 6 : ℤ) * pairsWide 930 eigenCrossLitP27N6 +
      (gramNodeWeight 27 7 : ℤ) * pairsWide 930 eigenCrossLitP27N7 +
      (gramNodeWeight 27 8 : ℤ) * pairsWide 930 eigenCrossLitP27N8 +
      (gramNodeWeight 27 9 : ℤ) * pairsWide 930 eigenCrossLitP27N9 +
      (gramNodeWeight 27 10 : ℤ) * pairsWide 930 eigenCrossLitP27N10 +
      (gramNodeWeight 27 11 : ℤ) * pairsWide 930 eigenCrossLitP27N11 +
      (gramNodeWeight 27 12 : ℤ) * pairsWide 930 eigenCrossLitP27N12 +
      (gramNodeWeight 27 13 : ℤ) * pairsWide 930 eigenCrossLitP27N13 +
      (gramNodeWeight 27 14 : ℤ) * pairsWide 930 eigenCrossLitP27N14 +
      (gramNodeWeight 27 15 : ℤ) * pairsWide 930 eigenCrossLitP27N15 +
      (gramNodeWeight 27 16 : ℤ) * pairsWide 930 eigenCrossLitP27N16 +
      (gramNodeWeight 27 17 : ℤ) * pairsWide 930 eigenCrossLitP27N17 +
      (gramNodeWeight 27 18 : ℤ) * pairsWide 930 eigenCrossLitP27N18 +
      (gramNodeWeight 27 19 : ℤ) * pairsWide 930 eigenCrossLitP27N19 +
      (gramNodeWeight 27 20 : ℤ) * pairsWide 930 eigenCrossLitP27N20 +
      (gramNodeWeight 27 21 : ℤ) * pairsWide 930 eigenCrossLitP27N21 +
      (gramNodeWeight 27 22 : ℤ) * pairsWide 930 eigenCrossLitP27N22 +
      (gramNodeWeight 27 23 : ℤ) * pairsWide 930 eigenCrossLitP27N23 +
      (gramNodeWeight 27 24 : ℤ) * pairsWide 930 eigenCrossLitP27N24 +
      (gramNodeWeight 27 25 : ℤ) * pairsWide 930 eigenCrossLitP27N25 +
      (gramNodeWeight 27 26 : ℤ) * pairsWide 930 eigenCrossLitP27N26 +
      (gramNodeWeight 27 27 : ℤ) * pairsWide 930 eigenCrossLitP27N27 +
      (gramNodeWeight 27 28 : ℤ) * pairsWide 930 eigenCrossLitP27N28 +
      (gramNodeWeight 27 29 : ℤ) * pairsWide 930 eigenCrossLitP27N29 +
      (gramNodeWeight 27 30 : ℤ) * pairsWide 930 eigenCrossLitP27N30 +
      (gramNodeWeight 27 31 : ℤ) * pairsWide 930 eigenCrossLitP27N31 +
      zBias 256 930))

/-- The literal of panel `27` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP27 :
    (eigenCrossPanelLitP27 : ℤ) = eigenCrossPanelSum 27 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP27 : ℤ) =
      (gramNodeWeight 27 0 : ℤ) * pairsWide 930 eigenCrossLitP27N0 +
      (gramNodeWeight 27 1 : ℤ) * pairsWide 930 eigenCrossLitP27N1 +
      (gramNodeWeight 27 2 : ℤ) * pairsWide 930 eigenCrossLitP27N2 +
      (gramNodeWeight 27 3 : ℤ) * pairsWide 930 eigenCrossLitP27N3 +
      (gramNodeWeight 27 4 : ℤ) * pairsWide 930 eigenCrossLitP27N4 +
      (gramNodeWeight 27 5 : ℤ) * pairsWide 930 eigenCrossLitP27N5 +
      (gramNodeWeight 27 6 : ℤ) * pairsWide 930 eigenCrossLitP27N6 +
      (gramNodeWeight 27 7 : ℤ) * pairsWide 930 eigenCrossLitP27N7 +
      (gramNodeWeight 27 8 : ℤ) * pairsWide 930 eigenCrossLitP27N8 +
      (gramNodeWeight 27 9 : ℤ) * pairsWide 930 eigenCrossLitP27N9 +
      (gramNodeWeight 27 10 : ℤ) * pairsWide 930 eigenCrossLitP27N10 +
      (gramNodeWeight 27 11 : ℤ) * pairsWide 930 eigenCrossLitP27N11 +
      (gramNodeWeight 27 12 : ℤ) * pairsWide 930 eigenCrossLitP27N12 +
      (gramNodeWeight 27 13 : ℤ) * pairsWide 930 eigenCrossLitP27N13 +
      (gramNodeWeight 27 14 : ℤ) * pairsWide 930 eigenCrossLitP27N14 +
      (gramNodeWeight 27 15 : ℤ) * pairsWide 930 eigenCrossLitP27N15 +
      (gramNodeWeight 27 16 : ℤ) * pairsWide 930 eigenCrossLitP27N16 +
      (gramNodeWeight 27 17 : ℤ) * pairsWide 930 eigenCrossLitP27N17 +
      (gramNodeWeight 27 18 : ℤ) * pairsWide 930 eigenCrossLitP27N18 +
      (gramNodeWeight 27 19 : ℤ) * pairsWide 930 eigenCrossLitP27N19 +
      (gramNodeWeight 27 20 : ℤ) * pairsWide 930 eigenCrossLitP27N20 +
      (gramNodeWeight 27 21 : ℤ) * pairsWide 930 eigenCrossLitP27N21 +
      (gramNodeWeight 27 22 : ℤ) * pairsWide 930 eigenCrossLitP27N22 +
      (gramNodeWeight 27 23 : ℤ) * pairsWide 930 eigenCrossLitP27N23 +
      (gramNodeWeight 27 24 : ℤ) * pairsWide 930 eigenCrossLitP27N24 +
      (gramNodeWeight 27 25 : ℤ) * pairsWide 930 eigenCrossLitP27N25 +
      (gramNodeWeight 27 26 : ℤ) * pairsWide 930 eigenCrossLitP27N26 +
      (gramNodeWeight 27 27 : ℤ) * pairsWide 930 eigenCrossLitP27N27 +
      (gramNodeWeight 27 28 : ℤ) * pairsWide 930 eigenCrossLitP27N28 +
      (gramNodeWeight 27 29 : ℤ) * pairsWide 930 eigenCrossLitP27N29 +
      (gramNodeWeight 27 30 : ℤ) * pairsWide 930 eigenCrossLitP27N30 +
      (gramNodeWeight 27 31 : ℤ) * pairsWide 930 eigenCrossLitP27N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP27 : ℤ) =
          (gramNodeWeight 27 0 : ℤ) * pairsWide 930 eigenCrossLitP27N0 +
          (gramNodeWeight 27 1 : ℤ) * pairsWide 930 eigenCrossLitP27N1 +
          (gramNodeWeight 27 2 : ℤ) * pairsWide 930 eigenCrossLitP27N2 +
          (gramNodeWeight 27 3 : ℤ) * pairsWide 930 eigenCrossLitP27N3 +
          (gramNodeWeight 27 4 : ℤ) * pairsWide 930 eigenCrossLitP27N4 +
          (gramNodeWeight 27 5 : ℤ) * pairsWide 930 eigenCrossLitP27N5 +
          (gramNodeWeight 27 6 : ℤ) * pairsWide 930 eigenCrossLitP27N6 +
          (gramNodeWeight 27 7 : ℤ) * pairsWide 930 eigenCrossLitP27N7 +
          (gramNodeWeight 27 8 : ℤ) * pairsWide 930 eigenCrossLitP27N8 +
          (gramNodeWeight 27 9 : ℤ) * pairsWide 930 eigenCrossLitP27N9 +
          (gramNodeWeight 27 10 : ℤ) * pairsWide 930 eigenCrossLitP27N10 +
          (gramNodeWeight 27 11 : ℤ) * pairsWide 930 eigenCrossLitP27N11 +
          (gramNodeWeight 27 12 : ℤ) * pairsWide 930 eigenCrossLitP27N12 +
          (gramNodeWeight 27 13 : ℤ) * pairsWide 930 eigenCrossLitP27N13 +
          (gramNodeWeight 27 14 : ℤ) * pairsWide 930 eigenCrossLitP27N14 +
          (gramNodeWeight 27 15 : ℤ) * pairsWide 930 eigenCrossLitP27N15 +
          (gramNodeWeight 27 16 : ℤ) * pairsWide 930 eigenCrossLitP27N16 +
          (gramNodeWeight 27 17 : ℤ) * pairsWide 930 eigenCrossLitP27N17 +
          (gramNodeWeight 27 18 : ℤ) * pairsWide 930 eigenCrossLitP27N18 +
          (gramNodeWeight 27 19 : ℤ) * pairsWide 930 eigenCrossLitP27N19 +
          (gramNodeWeight 27 20 : ℤ) * pairsWide 930 eigenCrossLitP27N20 +
          (gramNodeWeight 27 21 : ℤ) * pairsWide 930 eigenCrossLitP27N21 +
          (gramNodeWeight 27 22 : ℤ) * pairsWide 930 eigenCrossLitP27N22 +
          (gramNodeWeight 27 23 : ℤ) * pairsWide 930 eigenCrossLitP27N23 +
          (gramNodeWeight 27 24 : ℤ) * pairsWide 930 eigenCrossLitP27N24 +
          (gramNodeWeight 27 25 : ℤ) * pairsWide 930 eigenCrossLitP27N25 +
          (gramNodeWeight 27 26 : ℤ) * pairsWide 930 eigenCrossLitP27N26 +
          (gramNodeWeight 27 27 : ℤ) * pairsWide 930 eigenCrossLitP27N27 +
          (gramNodeWeight 27 28 : ℤ) * pairsWide 930 eigenCrossLitP27N28 +
          (gramNodeWeight 27 29 : ℤ) * pairsWide 930 eigenCrossLitP27N29 +
          (gramNodeWeight 27 30 : ℤ) * pairsWide 930 eigenCrossLitP27N30 +
          (gramNodeWeight 27 31 : ℤ) * pairsWide 930 eigenCrossLitP27N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP27N0.1, eigenCrossP27N1.1, eigenCrossP27N2.1,
    eigenCrossP27N3.1, eigenCrossP27N4.1, eigenCrossP27N5.1,
    eigenCrossP27N6.1, eigenCrossP27N7.1, eigenCrossP27N8.1,
    eigenCrossP27N9.1, eigenCrossP27N10.1, eigenCrossP27N11.1,
    eigenCrossP27N12.1, eigenCrossP27N13.1, eigenCrossP27N14.1,
    eigenCrossP27N15.1, eigenCrossP27N16.1, eigenCrossP27N17.1,
    eigenCrossP27N18.1, eigenCrossP27N19.1, eigenCrossP27N20.1,
    eigenCrossP27N21.1, eigenCrossP27N22.1, eigenCrossP27N23.1,
    eigenCrossP27N24.1, eigenCrossP27N25.1, eigenCrossP27N26.1,
    eigenCrossP27N27.1, eigenCrossP27N28.1, eigenCrossP27N29.1,
    eigenCrossP27N30.1, eigenCrossP27N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
