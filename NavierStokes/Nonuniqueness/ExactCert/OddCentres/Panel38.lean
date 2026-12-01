/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P38A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P38B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P38A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P38B

/-!
# The kernel of the block of the eigenfunction on panel `38`

## Motivation

What do the `32` nodes of panel `38` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP38`, `eigenCrossAbsP38` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP38`, `eigenCrossPanelP38` (one example): the literal is
  `eigenCrossPanelSum 38` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P38A.lean` and `P38B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `38` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP38 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 38 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP38N0, eigenCrossFlagP38N1, eigenCrossFlagP38N2,
    eigenCrossFlagP38N3, eigenCrossFlagP38N4, eigenCrossFlagP38N5,
    eigenCrossFlagP38N6, eigenCrossFlagP38N7, eigenCrossFlagP38N8,
    eigenCrossFlagP38N9, eigenCrossFlagP38N10, eigenCrossFlagP38N11,
    eigenCrossFlagP38N12, eigenCrossFlagP38N13, eigenCrossFlagP38N14,
    eigenCrossFlagP38N15, eigenCrossFlagP38N16, eigenCrossFlagP38N17,
    eigenCrossFlagP38N18, eigenCrossFlagP38N19, eigenCrossFlagP38N20,
    eigenCrossFlagP38N21, eigenCrossFlagP38N22, eigenCrossFlagP38N23,
    eigenCrossFlagP38N24, eigenCrossFlagP38N25, eigenCrossFlagP38N26,
    eigenCrossFlagP38N27, eigenCrossFlagP38N28, eigenCrossFlagP38N29,
    eigenCrossFlagP38N30, eigenCrossFlagP38N31]

/-- At all `32` nodes of panel `38` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP38 : ∀ i < 32, eigenCrossAbsOk 38 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP38N0.2, eigenCrossP38N1.2, eigenCrossP38N2.2,
    eigenCrossP38N3.2, eigenCrossP38N4.2, eigenCrossP38N5.2,
    eigenCrossP38N6.2, eigenCrossP38N7.2, eigenCrossP38N8.2,
    eigenCrossP38N9.2, eigenCrossP38N10.2, eigenCrossP38N11.2,
    eigenCrossP38N12.2, eigenCrossP38N13.2, eigenCrossP38N14.2,
    eigenCrossP38N15.2, eigenCrossP38N16.2, eigenCrossP38N17.2,
    eigenCrossP38N18.2, eigenCrossP38N19.2, eigenCrossP38N20.2,
    eigenCrossP38N21.2, eigenCrossP38N22.2, eigenCrossP38N23.2,
    eigenCrossP38N24.2, eigenCrossP38N25.2, eigenCrossP38N26.2,
    eigenCrossP38N27.2, eigenCrossP38N28.2, eigenCrossP38N29.2,
    eigenCrossP38N30.2, eigenCrossP38N31.2]

/-- The pair rows of the `32` nodes of panel `38` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP38 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 38 0 : ℤ) * pairsWide 930 eigenCrossLitP38N0 +
      (gramNodeWeight 38 1 : ℤ) * pairsWide 930 eigenCrossLitP38N1 +
      (gramNodeWeight 38 2 : ℤ) * pairsWide 930 eigenCrossLitP38N2 +
      (gramNodeWeight 38 3 : ℤ) * pairsWide 930 eigenCrossLitP38N3 +
      (gramNodeWeight 38 4 : ℤ) * pairsWide 930 eigenCrossLitP38N4 +
      (gramNodeWeight 38 5 : ℤ) * pairsWide 930 eigenCrossLitP38N5 +
      (gramNodeWeight 38 6 : ℤ) * pairsWide 930 eigenCrossLitP38N6 +
      (gramNodeWeight 38 7 : ℤ) * pairsWide 930 eigenCrossLitP38N7 +
      (gramNodeWeight 38 8 : ℤ) * pairsWide 930 eigenCrossLitP38N8 +
      (gramNodeWeight 38 9 : ℤ) * pairsWide 930 eigenCrossLitP38N9 +
      (gramNodeWeight 38 10 : ℤ) * pairsWide 930 eigenCrossLitP38N10 +
      (gramNodeWeight 38 11 : ℤ) * pairsWide 930 eigenCrossLitP38N11 +
      (gramNodeWeight 38 12 : ℤ) * pairsWide 930 eigenCrossLitP38N12 +
      (gramNodeWeight 38 13 : ℤ) * pairsWide 930 eigenCrossLitP38N13 +
      (gramNodeWeight 38 14 : ℤ) * pairsWide 930 eigenCrossLitP38N14 +
      (gramNodeWeight 38 15 : ℤ) * pairsWide 930 eigenCrossLitP38N15 +
      (gramNodeWeight 38 16 : ℤ) * pairsWide 930 eigenCrossLitP38N16 +
      (gramNodeWeight 38 17 : ℤ) * pairsWide 930 eigenCrossLitP38N17 +
      (gramNodeWeight 38 18 : ℤ) * pairsWide 930 eigenCrossLitP38N18 +
      (gramNodeWeight 38 19 : ℤ) * pairsWide 930 eigenCrossLitP38N19 +
      (gramNodeWeight 38 20 : ℤ) * pairsWide 930 eigenCrossLitP38N20 +
      (gramNodeWeight 38 21 : ℤ) * pairsWide 930 eigenCrossLitP38N21 +
      (gramNodeWeight 38 22 : ℤ) * pairsWide 930 eigenCrossLitP38N22 +
      (gramNodeWeight 38 23 : ℤ) * pairsWide 930 eigenCrossLitP38N23 +
      (gramNodeWeight 38 24 : ℤ) * pairsWide 930 eigenCrossLitP38N24 +
      (gramNodeWeight 38 25 : ℤ) * pairsWide 930 eigenCrossLitP38N25 +
      (gramNodeWeight 38 26 : ℤ) * pairsWide 930 eigenCrossLitP38N26 +
      (gramNodeWeight 38 27 : ℤ) * pairsWide 930 eigenCrossLitP38N27 +
      (gramNodeWeight 38 28 : ℤ) * pairsWide 930 eigenCrossLitP38N28 +
      (gramNodeWeight 38 29 : ℤ) * pairsWide 930 eigenCrossLitP38N29 +
      (gramNodeWeight 38 30 : ℤ) * pairsWide 930 eigenCrossLitP38N30 +
      (gramNodeWeight 38 31 : ℤ) * pairsWide 930 eigenCrossLitP38N31 +
      zBias 256 930))

/-- The literal of panel `38` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP38 :
    (eigenCrossPanelLitP38 : ℤ) = eigenCrossPanelSum 38 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP38 : ℤ) =
      (gramNodeWeight 38 0 : ℤ) * pairsWide 930 eigenCrossLitP38N0 +
      (gramNodeWeight 38 1 : ℤ) * pairsWide 930 eigenCrossLitP38N1 +
      (gramNodeWeight 38 2 : ℤ) * pairsWide 930 eigenCrossLitP38N2 +
      (gramNodeWeight 38 3 : ℤ) * pairsWide 930 eigenCrossLitP38N3 +
      (gramNodeWeight 38 4 : ℤ) * pairsWide 930 eigenCrossLitP38N4 +
      (gramNodeWeight 38 5 : ℤ) * pairsWide 930 eigenCrossLitP38N5 +
      (gramNodeWeight 38 6 : ℤ) * pairsWide 930 eigenCrossLitP38N6 +
      (gramNodeWeight 38 7 : ℤ) * pairsWide 930 eigenCrossLitP38N7 +
      (gramNodeWeight 38 8 : ℤ) * pairsWide 930 eigenCrossLitP38N8 +
      (gramNodeWeight 38 9 : ℤ) * pairsWide 930 eigenCrossLitP38N9 +
      (gramNodeWeight 38 10 : ℤ) * pairsWide 930 eigenCrossLitP38N10 +
      (gramNodeWeight 38 11 : ℤ) * pairsWide 930 eigenCrossLitP38N11 +
      (gramNodeWeight 38 12 : ℤ) * pairsWide 930 eigenCrossLitP38N12 +
      (gramNodeWeight 38 13 : ℤ) * pairsWide 930 eigenCrossLitP38N13 +
      (gramNodeWeight 38 14 : ℤ) * pairsWide 930 eigenCrossLitP38N14 +
      (gramNodeWeight 38 15 : ℤ) * pairsWide 930 eigenCrossLitP38N15 +
      (gramNodeWeight 38 16 : ℤ) * pairsWide 930 eigenCrossLitP38N16 +
      (gramNodeWeight 38 17 : ℤ) * pairsWide 930 eigenCrossLitP38N17 +
      (gramNodeWeight 38 18 : ℤ) * pairsWide 930 eigenCrossLitP38N18 +
      (gramNodeWeight 38 19 : ℤ) * pairsWide 930 eigenCrossLitP38N19 +
      (gramNodeWeight 38 20 : ℤ) * pairsWide 930 eigenCrossLitP38N20 +
      (gramNodeWeight 38 21 : ℤ) * pairsWide 930 eigenCrossLitP38N21 +
      (gramNodeWeight 38 22 : ℤ) * pairsWide 930 eigenCrossLitP38N22 +
      (gramNodeWeight 38 23 : ℤ) * pairsWide 930 eigenCrossLitP38N23 +
      (gramNodeWeight 38 24 : ℤ) * pairsWide 930 eigenCrossLitP38N24 +
      (gramNodeWeight 38 25 : ℤ) * pairsWide 930 eigenCrossLitP38N25 +
      (gramNodeWeight 38 26 : ℤ) * pairsWide 930 eigenCrossLitP38N26 +
      (gramNodeWeight 38 27 : ℤ) * pairsWide 930 eigenCrossLitP38N27 +
      (gramNodeWeight 38 28 : ℤ) * pairsWide 930 eigenCrossLitP38N28 +
      (gramNodeWeight 38 29 : ℤ) * pairsWide 930 eigenCrossLitP38N29 +
      (gramNodeWeight 38 30 : ℤ) * pairsWide 930 eigenCrossLitP38N30 +
      (gramNodeWeight 38 31 : ℤ) * pairsWide 930 eigenCrossLitP38N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP38 : ℤ) =
          (gramNodeWeight 38 0 : ℤ) * pairsWide 930 eigenCrossLitP38N0 +
          (gramNodeWeight 38 1 : ℤ) * pairsWide 930 eigenCrossLitP38N1 +
          (gramNodeWeight 38 2 : ℤ) * pairsWide 930 eigenCrossLitP38N2 +
          (gramNodeWeight 38 3 : ℤ) * pairsWide 930 eigenCrossLitP38N3 +
          (gramNodeWeight 38 4 : ℤ) * pairsWide 930 eigenCrossLitP38N4 +
          (gramNodeWeight 38 5 : ℤ) * pairsWide 930 eigenCrossLitP38N5 +
          (gramNodeWeight 38 6 : ℤ) * pairsWide 930 eigenCrossLitP38N6 +
          (gramNodeWeight 38 7 : ℤ) * pairsWide 930 eigenCrossLitP38N7 +
          (gramNodeWeight 38 8 : ℤ) * pairsWide 930 eigenCrossLitP38N8 +
          (gramNodeWeight 38 9 : ℤ) * pairsWide 930 eigenCrossLitP38N9 +
          (gramNodeWeight 38 10 : ℤ) * pairsWide 930 eigenCrossLitP38N10 +
          (gramNodeWeight 38 11 : ℤ) * pairsWide 930 eigenCrossLitP38N11 +
          (gramNodeWeight 38 12 : ℤ) * pairsWide 930 eigenCrossLitP38N12 +
          (gramNodeWeight 38 13 : ℤ) * pairsWide 930 eigenCrossLitP38N13 +
          (gramNodeWeight 38 14 : ℤ) * pairsWide 930 eigenCrossLitP38N14 +
          (gramNodeWeight 38 15 : ℤ) * pairsWide 930 eigenCrossLitP38N15 +
          (gramNodeWeight 38 16 : ℤ) * pairsWide 930 eigenCrossLitP38N16 +
          (gramNodeWeight 38 17 : ℤ) * pairsWide 930 eigenCrossLitP38N17 +
          (gramNodeWeight 38 18 : ℤ) * pairsWide 930 eigenCrossLitP38N18 +
          (gramNodeWeight 38 19 : ℤ) * pairsWide 930 eigenCrossLitP38N19 +
          (gramNodeWeight 38 20 : ℤ) * pairsWide 930 eigenCrossLitP38N20 +
          (gramNodeWeight 38 21 : ℤ) * pairsWide 930 eigenCrossLitP38N21 +
          (gramNodeWeight 38 22 : ℤ) * pairsWide 930 eigenCrossLitP38N22 +
          (gramNodeWeight 38 23 : ℤ) * pairsWide 930 eigenCrossLitP38N23 +
          (gramNodeWeight 38 24 : ℤ) * pairsWide 930 eigenCrossLitP38N24 +
          (gramNodeWeight 38 25 : ℤ) * pairsWide 930 eigenCrossLitP38N25 +
          (gramNodeWeight 38 26 : ℤ) * pairsWide 930 eigenCrossLitP38N26 +
          (gramNodeWeight 38 27 : ℤ) * pairsWide 930 eigenCrossLitP38N27 +
          (gramNodeWeight 38 28 : ℤ) * pairsWide 930 eigenCrossLitP38N28 +
          (gramNodeWeight 38 29 : ℤ) * pairsWide 930 eigenCrossLitP38N29 +
          (gramNodeWeight 38 30 : ℤ) * pairsWide 930 eigenCrossLitP38N30 +
          (gramNodeWeight 38 31 : ℤ) * pairsWide 930 eigenCrossLitP38N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP38N0.1, eigenCrossP38N1.1, eigenCrossP38N2.1,
    eigenCrossP38N3.1, eigenCrossP38N4.1, eigenCrossP38N5.1,
    eigenCrossP38N6.1, eigenCrossP38N7.1, eigenCrossP38N8.1,
    eigenCrossP38N9.1, eigenCrossP38N10.1, eigenCrossP38N11.1,
    eigenCrossP38N12.1, eigenCrossP38N13.1, eigenCrossP38N14.1,
    eigenCrossP38N15.1, eigenCrossP38N16.1, eigenCrossP38N17.1,
    eigenCrossP38N18.1, eigenCrossP38N19.1, eigenCrossP38N20.1,
    eigenCrossP38N21.1, eigenCrossP38N22.1, eigenCrossP38N23.1,
    eigenCrossP38N24.1, eigenCrossP38N25.1, eigenCrossP38N26.1,
    eigenCrossP38N27.1, eigenCrossP38N28.1, eigenCrossP38N29.1,
    eigenCrossP38N30.1, eigenCrossP38N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
