/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P32A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P32B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P32A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P32B

/-!
# The kernel of the block of the eigenfunction on panel `32`

## Motivation

What do the `32` nodes of panel `32` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP32`, `eigenCrossAbsP32` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP32`, `eigenCrossPanelP32` (one example): the literal is
  `eigenCrossPanelSum 32` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P32A.lean` and `P32B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `32` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP32 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 32 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP32N0, eigenCrossFlagP32N1, eigenCrossFlagP32N2,
    eigenCrossFlagP32N3, eigenCrossFlagP32N4, eigenCrossFlagP32N5,
    eigenCrossFlagP32N6, eigenCrossFlagP32N7, eigenCrossFlagP32N8,
    eigenCrossFlagP32N9, eigenCrossFlagP32N10, eigenCrossFlagP32N11,
    eigenCrossFlagP32N12, eigenCrossFlagP32N13, eigenCrossFlagP32N14,
    eigenCrossFlagP32N15, eigenCrossFlagP32N16, eigenCrossFlagP32N17,
    eigenCrossFlagP32N18, eigenCrossFlagP32N19, eigenCrossFlagP32N20,
    eigenCrossFlagP32N21, eigenCrossFlagP32N22, eigenCrossFlagP32N23,
    eigenCrossFlagP32N24, eigenCrossFlagP32N25, eigenCrossFlagP32N26,
    eigenCrossFlagP32N27, eigenCrossFlagP32N28, eigenCrossFlagP32N29,
    eigenCrossFlagP32N30, eigenCrossFlagP32N31]

/-- At all `32` nodes of panel `32` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP32 : ∀ i < 32, eigenCrossAbsOk 32 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP32N0.2, eigenCrossP32N1.2, eigenCrossP32N2.2,
    eigenCrossP32N3.2, eigenCrossP32N4.2, eigenCrossP32N5.2,
    eigenCrossP32N6.2, eigenCrossP32N7.2, eigenCrossP32N8.2,
    eigenCrossP32N9.2, eigenCrossP32N10.2, eigenCrossP32N11.2,
    eigenCrossP32N12.2, eigenCrossP32N13.2, eigenCrossP32N14.2,
    eigenCrossP32N15.2, eigenCrossP32N16.2, eigenCrossP32N17.2,
    eigenCrossP32N18.2, eigenCrossP32N19.2, eigenCrossP32N20.2,
    eigenCrossP32N21.2, eigenCrossP32N22.2, eigenCrossP32N23.2,
    eigenCrossP32N24.2, eigenCrossP32N25.2, eigenCrossP32N26.2,
    eigenCrossP32N27.2, eigenCrossP32N28.2, eigenCrossP32N29.2,
    eigenCrossP32N30.2, eigenCrossP32N31.2]

/-- The pair rows of the `32` nodes of panel `32` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP32 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 32 0 : ℤ) * pairsWide 930 eigenCrossLitP32N0 +
      (gramNodeWeight 32 1 : ℤ) * pairsWide 930 eigenCrossLitP32N1 +
      (gramNodeWeight 32 2 : ℤ) * pairsWide 930 eigenCrossLitP32N2 +
      (gramNodeWeight 32 3 : ℤ) * pairsWide 930 eigenCrossLitP32N3 +
      (gramNodeWeight 32 4 : ℤ) * pairsWide 930 eigenCrossLitP32N4 +
      (gramNodeWeight 32 5 : ℤ) * pairsWide 930 eigenCrossLitP32N5 +
      (gramNodeWeight 32 6 : ℤ) * pairsWide 930 eigenCrossLitP32N6 +
      (gramNodeWeight 32 7 : ℤ) * pairsWide 930 eigenCrossLitP32N7 +
      (gramNodeWeight 32 8 : ℤ) * pairsWide 930 eigenCrossLitP32N8 +
      (gramNodeWeight 32 9 : ℤ) * pairsWide 930 eigenCrossLitP32N9 +
      (gramNodeWeight 32 10 : ℤ) * pairsWide 930 eigenCrossLitP32N10 +
      (gramNodeWeight 32 11 : ℤ) * pairsWide 930 eigenCrossLitP32N11 +
      (gramNodeWeight 32 12 : ℤ) * pairsWide 930 eigenCrossLitP32N12 +
      (gramNodeWeight 32 13 : ℤ) * pairsWide 930 eigenCrossLitP32N13 +
      (gramNodeWeight 32 14 : ℤ) * pairsWide 930 eigenCrossLitP32N14 +
      (gramNodeWeight 32 15 : ℤ) * pairsWide 930 eigenCrossLitP32N15 +
      (gramNodeWeight 32 16 : ℤ) * pairsWide 930 eigenCrossLitP32N16 +
      (gramNodeWeight 32 17 : ℤ) * pairsWide 930 eigenCrossLitP32N17 +
      (gramNodeWeight 32 18 : ℤ) * pairsWide 930 eigenCrossLitP32N18 +
      (gramNodeWeight 32 19 : ℤ) * pairsWide 930 eigenCrossLitP32N19 +
      (gramNodeWeight 32 20 : ℤ) * pairsWide 930 eigenCrossLitP32N20 +
      (gramNodeWeight 32 21 : ℤ) * pairsWide 930 eigenCrossLitP32N21 +
      (gramNodeWeight 32 22 : ℤ) * pairsWide 930 eigenCrossLitP32N22 +
      (gramNodeWeight 32 23 : ℤ) * pairsWide 930 eigenCrossLitP32N23 +
      (gramNodeWeight 32 24 : ℤ) * pairsWide 930 eigenCrossLitP32N24 +
      (gramNodeWeight 32 25 : ℤ) * pairsWide 930 eigenCrossLitP32N25 +
      (gramNodeWeight 32 26 : ℤ) * pairsWide 930 eigenCrossLitP32N26 +
      (gramNodeWeight 32 27 : ℤ) * pairsWide 930 eigenCrossLitP32N27 +
      (gramNodeWeight 32 28 : ℤ) * pairsWide 930 eigenCrossLitP32N28 +
      (gramNodeWeight 32 29 : ℤ) * pairsWide 930 eigenCrossLitP32N29 +
      (gramNodeWeight 32 30 : ℤ) * pairsWide 930 eigenCrossLitP32N30 +
      (gramNodeWeight 32 31 : ℤ) * pairsWide 930 eigenCrossLitP32N31 +
      zBias 256 930))

/-- The literal of panel `32` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP32 :
    (eigenCrossPanelLitP32 : ℤ) = eigenCrossPanelSum 32 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP32 : ℤ) =
      (gramNodeWeight 32 0 : ℤ) * pairsWide 930 eigenCrossLitP32N0 +
      (gramNodeWeight 32 1 : ℤ) * pairsWide 930 eigenCrossLitP32N1 +
      (gramNodeWeight 32 2 : ℤ) * pairsWide 930 eigenCrossLitP32N2 +
      (gramNodeWeight 32 3 : ℤ) * pairsWide 930 eigenCrossLitP32N3 +
      (gramNodeWeight 32 4 : ℤ) * pairsWide 930 eigenCrossLitP32N4 +
      (gramNodeWeight 32 5 : ℤ) * pairsWide 930 eigenCrossLitP32N5 +
      (gramNodeWeight 32 6 : ℤ) * pairsWide 930 eigenCrossLitP32N6 +
      (gramNodeWeight 32 7 : ℤ) * pairsWide 930 eigenCrossLitP32N7 +
      (gramNodeWeight 32 8 : ℤ) * pairsWide 930 eigenCrossLitP32N8 +
      (gramNodeWeight 32 9 : ℤ) * pairsWide 930 eigenCrossLitP32N9 +
      (gramNodeWeight 32 10 : ℤ) * pairsWide 930 eigenCrossLitP32N10 +
      (gramNodeWeight 32 11 : ℤ) * pairsWide 930 eigenCrossLitP32N11 +
      (gramNodeWeight 32 12 : ℤ) * pairsWide 930 eigenCrossLitP32N12 +
      (gramNodeWeight 32 13 : ℤ) * pairsWide 930 eigenCrossLitP32N13 +
      (gramNodeWeight 32 14 : ℤ) * pairsWide 930 eigenCrossLitP32N14 +
      (gramNodeWeight 32 15 : ℤ) * pairsWide 930 eigenCrossLitP32N15 +
      (gramNodeWeight 32 16 : ℤ) * pairsWide 930 eigenCrossLitP32N16 +
      (gramNodeWeight 32 17 : ℤ) * pairsWide 930 eigenCrossLitP32N17 +
      (gramNodeWeight 32 18 : ℤ) * pairsWide 930 eigenCrossLitP32N18 +
      (gramNodeWeight 32 19 : ℤ) * pairsWide 930 eigenCrossLitP32N19 +
      (gramNodeWeight 32 20 : ℤ) * pairsWide 930 eigenCrossLitP32N20 +
      (gramNodeWeight 32 21 : ℤ) * pairsWide 930 eigenCrossLitP32N21 +
      (gramNodeWeight 32 22 : ℤ) * pairsWide 930 eigenCrossLitP32N22 +
      (gramNodeWeight 32 23 : ℤ) * pairsWide 930 eigenCrossLitP32N23 +
      (gramNodeWeight 32 24 : ℤ) * pairsWide 930 eigenCrossLitP32N24 +
      (gramNodeWeight 32 25 : ℤ) * pairsWide 930 eigenCrossLitP32N25 +
      (gramNodeWeight 32 26 : ℤ) * pairsWide 930 eigenCrossLitP32N26 +
      (gramNodeWeight 32 27 : ℤ) * pairsWide 930 eigenCrossLitP32N27 +
      (gramNodeWeight 32 28 : ℤ) * pairsWide 930 eigenCrossLitP32N28 +
      (gramNodeWeight 32 29 : ℤ) * pairsWide 930 eigenCrossLitP32N29 +
      (gramNodeWeight 32 30 : ℤ) * pairsWide 930 eigenCrossLitP32N30 +
      (gramNodeWeight 32 31 : ℤ) * pairsWide 930 eigenCrossLitP32N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP32 : ℤ) =
          (gramNodeWeight 32 0 : ℤ) * pairsWide 930 eigenCrossLitP32N0 +
          (gramNodeWeight 32 1 : ℤ) * pairsWide 930 eigenCrossLitP32N1 +
          (gramNodeWeight 32 2 : ℤ) * pairsWide 930 eigenCrossLitP32N2 +
          (gramNodeWeight 32 3 : ℤ) * pairsWide 930 eigenCrossLitP32N3 +
          (gramNodeWeight 32 4 : ℤ) * pairsWide 930 eigenCrossLitP32N4 +
          (gramNodeWeight 32 5 : ℤ) * pairsWide 930 eigenCrossLitP32N5 +
          (gramNodeWeight 32 6 : ℤ) * pairsWide 930 eigenCrossLitP32N6 +
          (gramNodeWeight 32 7 : ℤ) * pairsWide 930 eigenCrossLitP32N7 +
          (gramNodeWeight 32 8 : ℤ) * pairsWide 930 eigenCrossLitP32N8 +
          (gramNodeWeight 32 9 : ℤ) * pairsWide 930 eigenCrossLitP32N9 +
          (gramNodeWeight 32 10 : ℤ) * pairsWide 930 eigenCrossLitP32N10 +
          (gramNodeWeight 32 11 : ℤ) * pairsWide 930 eigenCrossLitP32N11 +
          (gramNodeWeight 32 12 : ℤ) * pairsWide 930 eigenCrossLitP32N12 +
          (gramNodeWeight 32 13 : ℤ) * pairsWide 930 eigenCrossLitP32N13 +
          (gramNodeWeight 32 14 : ℤ) * pairsWide 930 eigenCrossLitP32N14 +
          (gramNodeWeight 32 15 : ℤ) * pairsWide 930 eigenCrossLitP32N15 +
          (gramNodeWeight 32 16 : ℤ) * pairsWide 930 eigenCrossLitP32N16 +
          (gramNodeWeight 32 17 : ℤ) * pairsWide 930 eigenCrossLitP32N17 +
          (gramNodeWeight 32 18 : ℤ) * pairsWide 930 eigenCrossLitP32N18 +
          (gramNodeWeight 32 19 : ℤ) * pairsWide 930 eigenCrossLitP32N19 +
          (gramNodeWeight 32 20 : ℤ) * pairsWide 930 eigenCrossLitP32N20 +
          (gramNodeWeight 32 21 : ℤ) * pairsWide 930 eigenCrossLitP32N21 +
          (gramNodeWeight 32 22 : ℤ) * pairsWide 930 eigenCrossLitP32N22 +
          (gramNodeWeight 32 23 : ℤ) * pairsWide 930 eigenCrossLitP32N23 +
          (gramNodeWeight 32 24 : ℤ) * pairsWide 930 eigenCrossLitP32N24 +
          (gramNodeWeight 32 25 : ℤ) * pairsWide 930 eigenCrossLitP32N25 +
          (gramNodeWeight 32 26 : ℤ) * pairsWide 930 eigenCrossLitP32N26 +
          (gramNodeWeight 32 27 : ℤ) * pairsWide 930 eigenCrossLitP32N27 +
          (gramNodeWeight 32 28 : ℤ) * pairsWide 930 eigenCrossLitP32N28 +
          (gramNodeWeight 32 29 : ℤ) * pairsWide 930 eigenCrossLitP32N29 +
          (gramNodeWeight 32 30 : ℤ) * pairsWide 930 eigenCrossLitP32N30 +
          (gramNodeWeight 32 31 : ℤ) * pairsWide 930 eigenCrossLitP32N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP32N0.1, eigenCrossP32N1.1, eigenCrossP32N2.1,
    eigenCrossP32N3.1, eigenCrossP32N4.1, eigenCrossP32N5.1,
    eigenCrossP32N6.1, eigenCrossP32N7.1, eigenCrossP32N8.1,
    eigenCrossP32N9.1, eigenCrossP32N10.1, eigenCrossP32N11.1,
    eigenCrossP32N12.1, eigenCrossP32N13.1, eigenCrossP32N14.1,
    eigenCrossP32N15.1, eigenCrossP32N16.1, eigenCrossP32N17.1,
    eigenCrossP32N18.1, eigenCrossP32N19.1, eigenCrossP32N20.1,
    eigenCrossP32N21.1, eigenCrossP32N22.1, eigenCrossP32N23.1,
    eigenCrossP32N24.1, eigenCrossP32N25.1, eigenCrossP32N26.1,
    eigenCrossP32N27.1, eigenCrossP32N28.1, eigenCrossP32N29.1,
    eigenCrossP32N30.1, eigenCrossP32N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
