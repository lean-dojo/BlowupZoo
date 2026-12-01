/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P8A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P8B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P8A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P8B

/-!
# The kernel of the block of the eigenfunction on panel `8`

## Motivation

What do the `32` nodes of panel `8` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP8`, `eigenCrossAbsP8` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP8`, `eigenCrossPanelP8` (one example): the literal is `eigenCrossPanelSum 8`
  plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P8A.lean` and `P8B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `8` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP8 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 8 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP8N0, eigenCrossFlagP8N1, eigenCrossFlagP8N2,
    eigenCrossFlagP8N3, eigenCrossFlagP8N4, eigenCrossFlagP8N5,
    eigenCrossFlagP8N6, eigenCrossFlagP8N7, eigenCrossFlagP8N8,
    eigenCrossFlagP8N9, eigenCrossFlagP8N10, eigenCrossFlagP8N11,
    eigenCrossFlagP8N12, eigenCrossFlagP8N13, eigenCrossFlagP8N14,
    eigenCrossFlagP8N15, eigenCrossFlagP8N16, eigenCrossFlagP8N17,
    eigenCrossFlagP8N18, eigenCrossFlagP8N19, eigenCrossFlagP8N20,
    eigenCrossFlagP8N21, eigenCrossFlagP8N22, eigenCrossFlagP8N23,
    eigenCrossFlagP8N24, eigenCrossFlagP8N25, eigenCrossFlagP8N26,
    eigenCrossFlagP8N27, eigenCrossFlagP8N28, eigenCrossFlagP8N29,
    eigenCrossFlagP8N30, eigenCrossFlagP8N31]

/-- At all `32` nodes of panel `8` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP8 : ∀ i < 32, eigenCrossAbsOk 8 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP8N0.2, eigenCrossP8N1.2, eigenCrossP8N2.2,
    eigenCrossP8N3.2, eigenCrossP8N4.2, eigenCrossP8N5.2,
    eigenCrossP8N6.2, eigenCrossP8N7.2, eigenCrossP8N8.2,
    eigenCrossP8N9.2, eigenCrossP8N10.2, eigenCrossP8N11.2,
    eigenCrossP8N12.2, eigenCrossP8N13.2, eigenCrossP8N14.2,
    eigenCrossP8N15.2, eigenCrossP8N16.2, eigenCrossP8N17.2,
    eigenCrossP8N18.2, eigenCrossP8N19.2, eigenCrossP8N20.2,
    eigenCrossP8N21.2, eigenCrossP8N22.2, eigenCrossP8N23.2,
    eigenCrossP8N24.2, eigenCrossP8N25.2, eigenCrossP8N26.2,
    eigenCrossP8N27.2, eigenCrossP8N28.2, eigenCrossP8N29.2,
    eigenCrossP8N30.2, eigenCrossP8N31.2]

/-- The pair rows of the `32` nodes of panel `8` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP8 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 8 0 : ℤ) * pairsWide 930 eigenCrossLitP8N0 +
      (gramNodeWeight 8 1 : ℤ) * pairsWide 930 eigenCrossLitP8N1 +
      (gramNodeWeight 8 2 : ℤ) * pairsWide 930 eigenCrossLitP8N2 +
      (gramNodeWeight 8 3 : ℤ) * pairsWide 930 eigenCrossLitP8N3 +
      (gramNodeWeight 8 4 : ℤ) * pairsWide 930 eigenCrossLitP8N4 +
      (gramNodeWeight 8 5 : ℤ) * pairsWide 930 eigenCrossLitP8N5 +
      (gramNodeWeight 8 6 : ℤ) * pairsWide 930 eigenCrossLitP8N6 +
      (gramNodeWeight 8 7 : ℤ) * pairsWide 930 eigenCrossLitP8N7 +
      (gramNodeWeight 8 8 : ℤ) * pairsWide 930 eigenCrossLitP8N8 +
      (gramNodeWeight 8 9 : ℤ) * pairsWide 930 eigenCrossLitP8N9 +
      (gramNodeWeight 8 10 : ℤ) * pairsWide 930 eigenCrossLitP8N10 +
      (gramNodeWeight 8 11 : ℤ) * pairsWide 930 eigenCrossLitP8N11 +
      (gramNodeWeight 8 12 : ℤ) * pairsWide 930 eigenCrossLitP8N12 +
      (gramNodeWeight 8 13 : ℤ) * pairsWide 930 eigenCrossLitP8N13 +
      (gramNodeWeight 8 14 : ℤ) * pairsWide 930 eigenCrossLitP8N14 +
      (gramNodeWeight 8 15 : ℤ) * pairsWide 930 eigenCrossLitP8N15 +
      (gramNodeWeight 8 16 : ℤ) * pairsWide 930 eigenCrossLitP8N16 +
      (gramNodeWeight 8 17 : ℤ) * pairsWide 930 eigenCrossLitP8N17 +
      (gramNodeWeight 8 18 : ℤ) * pairsWide 930 eigenCrossLitP8N18 +
      (gramNodeWeight 8 19 : ℤ) * pairsWide 930 eigenCrossLitP8N19 +
      (gramNodeWeight 8 20 : ℤ) * pairsWide 930 eigenCrossLitP8N20 +
      (gramNodeWeight 8 21 : ℤ) * pairsWide 930 eigenCrossLitP8N21 +
      (gramNodeWeight 8 22 : ℤ) * pairsWide 930 eigenCrossLitP8N22 +
      (gramNodeWeight 8 23 : ℤ) * pairsWide 930 eigenCrossLitP8N23 +
      (gramNodeWeight 8 24 : ℤ) * pairsWide 930 eigenCrossLitP8N24 +
      (gramNodeWeight 8 25 : ℤ) * pairsWide 930 eigenCrossLitP8N25 +
      (gramNodeWeight 8 26 : ℤ) * pairsWide 930 eigenCrossLitP8N26 +
      (gramNodeWeight 8 27 : ℤ) * pairsWide 930 eigenCrossLitP8N27 +
      (gramNodeWeight 8 28 : ℤ) * pairsWide 930 eigenCrossLitP8N28 +
      (gramNodeWeight 8 29 : ℤ) * pairsWide 930 eigenCrossLitP8N29 +
      (gramNodeWeight 8 30 : ℤ) * pairsWide 930 eigenCrossLitP8N30 +
      (gramNodeWeight 8 31 : ℤ) * pairsWide 930 eigenCrossLitP8N31 +
      zBias 256 930))

/-- The literal of panel `8` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP8 :
    (eigenCrossPanelLitP8 : ℤ) = eigenCrossPanelSum 8 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP8 : ℤ) =
      (gramNodeWeight 8 0 : ℤ) * pairsWide 930 eigenCrossLitP8N0 +
      (gramNodeWeight 8 1 : ℤ) * pairsWide 930 eigenCrossLitP8N1 +
      (gramNodeWeight 8 2 : ℤ) * pairsWide 930 eigenCrossLitP8N2 +
      (gramNodeWeight 8 3 : ℤ) * pairsWide 930 eigenCrossLitP8N3 +
      (gramNodeWeight 8 4 : ℤ) * pairsWide 930 eigenCrossLitP8N4 +
      (gramNodeWeight 8 5 : ℤ) * pairsWide 930 eigenCrossLitP8N5 +
      (gramNodeWeight 8 6 : ℤ) * pairsWide 930 eigenCrossLitP8N6 +
      (gramNodeWeight 8 7 : ℤ) * pairsWide 930 eigenCrossLitP8N7 +
      (gramNodeWeight 8 8 : ℤ) * pairsWide 930 eigenCrossLitP8N8 +
      (gramNodeWeight 8 9 : ℤ) * pairsWide 930 eigenCrossLitP8N9 +
      (gramNodeWeight 8 10 : ℤ) * pairsWide 930 eigenCrossLitP8N10 +
      (gramNodeWeight 8 11 : ℤ) * pairsWide 930 eigenCrossLitP8N11 +
      (gramNodeWeight 8 12 : ℤ) * pairsWide 930 eigenCrossLitP8N12 +
      (gramNodeWeight 8 13 : ℤ) * pairsWide 930 eigenCrossLitP8N13 +
      (gramNodeWeight 8 14 : ℤ) * pairsWide 930 eigenCrossLitP8N14 +
      (gramNodeWeight 8 15 : ℤ) * pairsWide 930 eigenCrossLitP8N15 +
      (gramNodeWeight 8 16 : ℤ) * pairsWide 930 eigenCrossLitP8N16 +
      (gramNodeWeight 8 17 : ℤ) * pairsWide 930 eigenCrossLitP8N17 +
      (gramNodeWeight 8 18 : ℤ) * pairsWide 930 eigenCrossLitP8N18 +
      (gramNodeWeight 8 19 : ℤ) * pairsWide 930 eigenCrossLitP8N19 +
      (gramNodeWeight 8 20 : ℤ) * pairsWide 930 eigenCrossLitP8N20 +
      (gramNodeWeight 8 21 : ℤ) * pairsWide 930 eigenCrossLitP8N21 +
      (gramNodeWeight 8 22 : ℤ) * pairsWide 930 eigenCrossLitP8N22 +
      (gramNodeWeight 8 23 : ℤ) * pairsWide 930 eigenCrossLitP8N23 +
      (gramNodeWeight 8 24 : ℤ) * pairsWide 930 eigenCrossLitP8N24 +
      (gramNodeWeight 8 25 : ℤ) * pairsWide 930 eigenCrossLitP8N25 +
      (gramNodeWeight 8 26 : ℤ) * pairsWide 930 eigenCrossLitP8N26 +
      (gramNodeWeight 8 27 : ℤ) * pairsWide 930 eigenCrossLitP8N27 +
      (gramNodeWeight 8 28 : ℤ) * pairsWide 930 eigenCrossLitP8N28 +
      (gramNodeWeight 8 29 : ℤ) * pairsWide 930 eigenCrossLitP8N29 +
      (gramNodeWeight 8 30 : ℤ) * pairsWide 930 eigenCrossLitP8N30 +
      (gramNodeWeight 8 31 : ℤ) * pairsWide 930 eigenCrossLitP8N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP8 : ℤ) =
          (gramNodeWeight 8 0 : ℤ) * pairsWide 930 eigenCrossLitP8N0 +
          (gramNodeWeight 8 1 : ℤ) * pairsWide 930 eigenCrossLitP8N1 +
          (gramNodeWeight 8 2 : ℤ) * pairsWide 930 eigenCrossLitP8N2 +
          (gramNodeWeight 8 3 : ℤ) * pairsWide 930 eigenCrossLitP8N3 +
          (gramNodeWeight 8 4 : ℤ) * pairsWide 930 eigenCrossLitP8N4 +
          (gramNodeWeight 8 5 : ℤ) * pairsWide 930 eigenCrossLitP8N5 +
          (gramNodeWeight 8 6 : ℤ) * pairsWide 930 eigenCrossLitP8N6 +
          (gramNodeWeight 8 7 : ℤ) * pairsWide 930 eigenCrossLitP8N7 +
          (gramNodeWeight 8 8 : ℤ) * pairsWide 930 eigenCrossLitP8N8 +
          (gramNodeWeight 8 9 : ℤ) * pairsWide 930 eigenCrossLitP8N9 +
          (gramNodeWeight 8 10 : ℤ) * pairsWide 930 eigenCrossLitP8N10 +
          (gramNodeWeight 8 11 : ℤ) * pairsWide 930 eigenCrossLitP8N11 +
          (gramNodeWeight 8 12 : ℤ) * pairsWide 930 eigenCrossLitP8N12 +
          (gramNodeWeight 8 13 : ℤ) * pairsWide 930 eigenCrossLitP8N13 +
          (gramNodeWeight 8 14 : ℤ) * pairsWide 930 eigenCrossLitP8N14 +
          (gramNodeWeight 8 15 : ℤ) * pairsWide 930 eigenCrossLitP8N15 +
          (gramNodeWeight 8 16 : ℤ) * pairsWide 930 eigenCrossLitP8N16 +
          (gramNodeWeight 8 17 : ℤ) * pairsWide 930 eigenCrossLitP8N17 +
          (gramNodeWeight 8 18 : ℤ) * pairsWide 930 eigenCrossLitP8N18 +
          (gramNodeWeight 8 19 : ℤ) * pairsWide 930 eigenCrossLitP8N19 +
          (gramNodeWeight 8 20 : ℤ) * pairsWide 930 eigenCrossLitP8N20 +
          (gramNodeWeight 8 21 : ℤ) * pairsWide 930 eigenCrossLitP8N21 +
          (gramNodeWeight 8 22 : ℤ) * pairsWide 930 eigenCrossLitP8N22 +
          (gramNodeWeight 8 23 : ℤ) * pairsWide 930 eigenCrossLitP8N23 +
          (gramNodeWeight 8 24 : ℤ) * pairsWide 930 eigenCrossLitP8N24 +
          (gramNodeWeight 8 25 : ℤ) * pairsWide 930 eigenCrossLitP8N25 +
          (gramNodeWeight 8 26 : ℤ) * pairsWide 930 eigenCrossLitP8N26 +
          (gramNodeWeight 8 27 : ℤ) * pairsWide 930 eigenCrossLitP8N27 +
          (gramNodeWeight 8 28 : ℤ) * pairsWide 930 eigenCrossLitP8N28 +
          (gramNodeWeight 8 29 : ℤ) * pairsWide 930 eigenCrossLitP8N29 +
          (gramNodeWeight 8 30 : ℤ) * pairsWide 930 eigenCrossLitP8N30 +
          (gramNodeWeight 8 31 : ℤ) * pairsWide 930 eigenCrossLitP8N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP8N0.1, eigenCrossP8N1.1, eigenCrossP8N2.1,
    eigenCrossP8N3.1, eigenCrossP8N4.1, eigenCrossP8N5.1,
    eigenCrossP8N6.1, eigenCrossP8N7.1, eigenCrossP8N8.1,
    eigenCrossP8N9.1, eigenCrossP8N10.1, eigenCrossP8N11.1,
    eigenCrossP8N12.1, eigenCrossP8N13.1, eigenCrossP8N14.1,
    eigenCrossP8N15.1, eigenCrossP8N16.1, eigenCrossP8N17.1,
    eigenCrossP8N18.1, eigenCrossP8N19.1, eigenCrossP8N20.1,
    eigenCrossP8N21.1, eigenCrossP8N22.1, eigenCrossP8N23.1,
    eigenCrossP8N24.1, eigenCrossP8N25.1, eigenCrossP8N26.1,
    eigenCrossP8N27.1, eigenCrossP8N28.1, eigenCrossP8N29.1,
    eigenCrossP8N30.1, eigenCrossP8N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
