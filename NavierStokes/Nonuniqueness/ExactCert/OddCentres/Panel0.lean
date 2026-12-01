/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P0A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P0B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P0A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P0B

/-!
# The kernel of the block of the eigenfunction on panel `0`

## Motivation

What do the `32` nodes of panel `0` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP0`, `eigenCrossAbsP0` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP0`, `eigenCrossPanelP0` (one example): the literal is `eigenCrossPanelSum 0`
  plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P0A.lean` and `P0B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `0` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP0 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 0 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP0N0, eigenCrossFlagP0N1, eigenCrossFlagP0N2,
    eigenCrossFlagP0N3, eigenCrossFlagP0N4, eigenCrossFlagP0N5,
    eigenCrossFlagP0N6, eigenCrossFlagP0N7, eigenCrossFlagP0N8,
    eigenCrossFlagP0N9, eigenCrossFlagP0N10, eigenCrossFlagP0N11,
    eigenCrossFlagP0N12, eigenCrossFlagP0N13, eigenCrossFlagP0N14,
    eigenCrossFlagP0N15, eigenCrossFlagP0N16, eigenCrossFlagP0N17,
    eigenCrossFlagP0N18, eigenCrossFlagP0N19, eigenCrossFlagP0N20,
    eigenCrossFlagP0N21, eigenCrossFlagP0N22, eigenCrossFlagP0N23,
    eigenCrossFlagP0N24, eigenCrossFlagP0N25, eigenCrossFlagP0N26,
    eigenCrossFlagP0N27, eigenCrossFlagP0N28, eigenCrossFlagP0N29,
    eigenCrossFlagP0N30, eigenCrossFlagP0N31]

/-- At all `32` nodes of panel `0` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP0 : ∀ i < 32, eigenCrossAbsOk 0 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP0N0.2, eigenCrossP0N1.2, eigenCrossP0N2.2,
    eigenCrossP0N3.2, eigenCrossP0N4.2, eigenCrossP0N5.2,
    eigenCrossP0N6.2, eigenCrossP0N7.2, eigenCrossP0N8.2,
    eigenCrossP0N9.2, eigenCrossP0N10.2, eigenCrossP0N11.2,
    eigenCrossP0N12.2, eigenCrossP0N13.2, eigenCrossP0N14.2,
    eigenCrossP0N15.2, eigenCrossP0N16.2, eigenCrossP0N17.2,
    eigenCrossP0N18.2, eigenCrossP0N19.2, eigenCrossP0N20.2,
    eigenCrossP0N21.2, eigenCrossP0N22.2, eigenCrossP0N23.2,
    eigenCrossP0N24.2, eigenCrossP0N25.2, eigenCrossP0N26.2,
    eigenCrossP0N27.2, eigenCrossP0N28.2, eigenCrossP0N29.2,
    eigenCrossP0N30.2, eigenCrossP0N31.2]

/-- The pair rows of the `32` nodes of panel `0` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP0 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 0 0 : ℤ) * pairsWide 930 eigenCrossLitP0N0 +
      (gramNodeWeight 0 1 : ℤ) * pairsWide 930 eigenCrossLitP0N1 +
      (gramNodeWeight 0 2 : ℤ) * pairsWide 930 eigenCrossLitP0N2 +
      (gramNodeWeight 0 3 : ℤ) * pairsWide 930 eigenCrossLitP0N3 +
      (gramNodeWeight 0 4 : ℤ) * pairsWide 930 eigenCrossLitP0N4 +
      (gramNodeWeight 0 5 : ℤ) * pairsWide 930 eigenCrossLitP0N5 +
      (gramNodeWeight 0 6 : ℤ) * pairsWide 930 eigenCrossLitP0N6 +
      (gramNodeWeight 0 7 : ℤ) * pairsWide 930 eigenCrossLitP0N7 +
      (gramNodeWeight 0 8 : ℤ) * pairsWide 930 eigenCrossLitP0N8 +
      (gramNodeWeight 0 9 : ℤ) * pairsWide 930 eigenCrossLitP0N9 +
      (gramNodeWeight 0 10 : ℤ) * pairsWide 930 eigenCrossLitP0N10 +
      (gramNodeWeight 0 11 : ℤ) * pairsWide 930 eigenCrossLitP0N11 +
      (gramNodeWeight 0 12 : ℤ) * pairsWide 930 eigenCrossLitP0N12 +
      (gramNodeWeight 0 13 : ℤ) * pairsWide 930 eigenCrossLitP0N13 +
      (gramNodeWeight 0 14 : ℤ) * pairsWide 930 eigenCrossLitP0N14 +
      (gramNodeWeight 0 15 : ℤ) * pairsWide 930 eigenCrossLitP0N15 +
      (gramNodeWeight 0 16 : ℤ) * pairsWide 930 eigenCrossLitP0N16 +
      (gramNodeWeight 0 17 : ℤ) * pairsWide 930 eigenCrossLitP0N17 +
      (gramNodeWeight 0 18 : ℤ) * pairsWide 930 eigenCrossLitP0N18 +
      (gramNodeWeight 0 19 : ℤ) * pairsWide 930 eigenCrossLitP0N19 +
      (gramNodeWeight 0 20 : ℤ) * pairsWide 930 eigenCrossLitP0N20 +
      (gramNodeWeight 0 21 : ℤ) * pairsWide 930 eigenCrossLitP0N21 +
      (gramNodeWeight 0 22 : ℤ) * pairsWide 930 eigenCrossLitP0N22 +
      (gramNodeWeight 0 23 : ℤ) * pairsWide 930 eigenCrossLitP0N23 +
      (gramNodeWeight 0 24 : ℤ) * pairsWide 930 eigenCrossLitP0N24 +
      (gramNodeWeight 0 25 : ℤ) * pairsWide 930 eigenCrossLitP0N25 +
      (gramNodeWeight 0 26 : ℤ) * pairsWide 930 eigenCrossLitP0N26 +
      (gramNodeWeight 0 27 : ℤ) * pairsWide 930 eigenCrossLitP0N27 +
      (gramNodeWeight 0 28 : ℤ) * pairsWide 930 eigenCrossLitP0N28 +
      (gramNodeWeight 0 29 : ℤ) * pairsWide 930 eigenCrossLitP0N29 +
      (gramNodeWeight 0 30 : ℤ) * pairsWide 930 eigenCrossLitP0N30 +
      (gramNodeWeight 0 31 : ℤ) * pairsWide 930 eigenCrossLitP0N31 +
      zBias 256 930))

/-- The literal of panel `0` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP0 :
    (eigenCrossPanelLitP0 : ℤ) = eigenCrossPanelSum 0 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP0 : ℤ) =
      (gramNodeWeight 0 0 : ℤ) * pairsWide 930 eigenCrossLitP0N0 +
      (gramNodeWeight 0 1 : ℤ) * pairsWide 930 eigenCrossLitP0N1 +
      (gramNodeWeight 0 2 : ℤ) * pairsWide 930 eigenCrossLitP0N2 +
      (gramNodeWeight 0 3 : ℤ) * pairsWide 930 eigenCrossLitP0N3 +
      (gramNodeWeight 0 4 : ℤ) * pairsWide 930 eigenCrossLitP0N4 +
      (gramNodeWeight 0 5 : ℤ) * pairsWide 930 eigenCrossLitP0N5 +
      (gramNodeWeight 0 6 : ℤ) * pairsWide 930 eigenCrossLitP0N6 +
      (gramNodeWeight 0 7 : ℤ) * pairsWide 930 eigenCrossLitP0N7 +
      (gramNodeWeight 0 8 : ℤ) * pairsWide 930 eigenCrossLitP0N8 +
      (gramNodeWeight 0 9 : ℤ) * pairsWide 930 eigenCrossLitP0N9 +
      (gramNodeWeight 0 10 : ℤ) * pairsWide 930 eigenCrossLitP0N10 +
      (gramNodeWeight 0 11 : ℤ) * pairsWide 930 eigenCrossLitP0N11 +
      (gramNodeWeight 0 12 : ℤ) * pairsWide 930 eigenCrossLitP0N12 +
      (gramNodeWeight 0 13 : ℤ) * pairsWide 930 eigenCrossLitP0N13 +
      (gramNodeWeight 0 14 : ℤ) * pairsWide 930 eigenCrossLitP0N14 +
      (gramNodeWeight 0 15 : ℤ) * pairsWide 930 eigenCrossLitP0N15 +
      (gramNodeWeight 0 16 : ℤ) * pairsWide 930 eigenCrossLitP0N16 +
      (gramNodeWeight 0 17 : ℤ) * pairsWide 930 eigenCrossLitP0N17 +
      (gramNodeWeight 0 18 : ℤ) * pairsWide 930 eigenCrossLitP0N18 +
      (gramNodeWeight 0 19 : ℤ) * pairsWide 930 eigenCrossLitP0N19 +
      (gramNodeWeight 0 20 : ℤ) * pairsWide 930 eigenCrossLitP0N20 +
      (gramNodeWeight 0 21 : ℤ) * pairsWide 930 eigenCrossLitP0N21 +
      (gramNodeWeight 0 22 : ℤ) * pairsWide 930 eigenCrossLitP0N22 +
      (gramNodeWeight 0 23 : ℤ) * pairsWide 930 eigenCrossLitP0N23 +
      (gramNodeWeight 0 24 : ℤ) * pairsWide 930 eigenCrossLitP0N24 +
      (gramNodeWeight 0 25 : ℤ) * pairsWide 930 eigenCrossLitP0N25 +
      (gramNodeWeight 0 26 : ℤ) * pairsWide 930 eigenCrossLitP0N26 +
      (gramNodeWeight 0 27 : ℤ) * pairsWide 930 eigenCrossLitP0N27 +
      (gramNodeWeight 0 28 : ℤ) * pairsWide 930 eigenCrossLitP0N28 +
      (gramNodeWeight 0 29 : ℤ) * pairsWide 930 eigenCrossLitP0N29 +
      (gramNodeWeight 0 30 : ℤ) * pairsWide 930 eigenCrossLitP0N30 +
      (gramNodeWeight 0 31 : ℤ) * pairsWide 930 eigenCrossLitP0N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP0 : ℤ) =
          (gramNodeWeight 0 0 : ℤ) * pairsWide 930 eigenCrossLitP0N0 +
          (gramNodeWeight 0 1 : ℤ) * pairsWide 930 eigenCrossLitP0N1 +
          (gramNodeWeight 0 2 : ℤ) * pairsWide 930 eigenCrossLitP0N2 +
          (gramNodeWeight 0 3 : ℤ) * pairsWide 930 eigenCrossLitP0N3 +
          (gramNodeWeight 0 4 : ℤ) * pairsWide 930 eigenCrossLitP0N4 +
          (gramNodeWeight 0 5 : ℤ) * pairsWide 930 eigenCrossLitP0N5 +
          (gramNodeWeight 0 6 : ℤ) * pairsWide 930 eigenCrossLitP0N6 +
          (gramNodeWeight 0 7 : ℤ) * pairsWide 930 eigenCrossLitP0N7 +
          (gramNodeWeight 0 8 : ℤ) * pairsWide 930 eigenCrossLitP0N8 +
          (gramNodeWeight 0 9 : ℤ) * pairsWide 930 eigenCrossLitP0N9 +
          (gramNodeWeight 0 10 : ℤ) * pairsWide 930 eigenCrossLitP0N10 +
          (gramNodeWeight 0 11 : ℤ) * pairsWide 930 eigenCrossLitP0N11 +
          (gramNodeWeight 0 12 : ℤ) * pairsWide 930 eigenCrossLitP0N12 +
          (gramNodeWeight 0 13 : ℤ) * pairsWide 930 eigenCrossLitP0N13 +
          (gramNodeWeight 0 14 : ℤ) * pairsWide 930 eigenCrossLitP0N14 +
          (gramNodeWeight 0 15 : ℤ) * pairsWide 930 eigenCrossLitP0N15 +
          (gramNodeWeight 0 16 : ℤ) * pairsWide 930 eigenCrossLitP0N16 +
          (gramNodeWeight 0 17 : ℤ) * pairsWide 930 eigenCrossLitP0N17 +
          (gramNodeWeight 0 18 : ℤ) * pairsWide 930 eigenCrossLitP0N18 +
          (gramNodeWeight 0 19 : ℤ) * pairsWide 930 eigenCrossLitP0N19 +
          (gramNodeWeight 0 20 : ℤ) * pairsWide 930 eigenCrossLitP0N20 +
          (gramNodeWeight 0 21 : ℤ) * pairsWide 930 eigenCrossLitP0N21 +
          (gramNodeWeight 0 22 : ℤ) * pairsWide 930 eigenCrossLitP0N22 +
          (gramNodeWeight 0 23 : ℤ) * pairsWide 930 eigenCrossLitP0N23 +
          (gramNodeWeight 0 24 : ℤ) * pairsWide 930 eigenCrossLitP0N24 +
          (gramNodeWeight 0 25 : ℤ) * pairsWide 930 eigenCrossLitP0N25 +
          (gramNodeWeight 0 26 : ℤ) * pairsWide 930 eigenCrossLitP0N26 +
          (gramNodeWeight 0 27 : ℤ) * pairsWide 930 eigenCrossLitP0N27 +
          (gramNodeWeight 0 28 : ℤ) * pairsWide 930 eigenCrossLitP0N28 +
          (gramNodeWeight 0 29 : ℤ) * pairsWide 930 eigenCrossLitP0N29 +
          (gramNodeWeight 0 30 : ℤ) * pairsWide 930 eigenCrossLitP0N30 +
          (gramNodeWeight 0 31 : ℤ) * pairsWide 930 eigenCrossLitP0N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP0N0.1, eigenCrossP0N1.1, eigenCrossP0N2.1,
    eigenCrossP0N3.1, eigenCrossP0N4.1, eigenCrossP0N5.1,
    eigenCrossP0N6.1, eigenCrossP0N7.1, eigenCrossP0N8.1,
    eigenCrossP0N9.1, eigenCrossP0N10.1, eigenCrossP0N11.1,
    eigenCrossP0N12.1, eigenCrossP0N13.1, eigenCrossP0N14.1,
    eigenCrossP0N15.1, eigenCrossP0N16.1, eigenCrossP0N17.1,
    eigenCrossP0N18.1, eigenCrossP0N19.1, eigenCrossP0N20.1,
    eigenCrossP0N21.1, eigenCrossP0N22.1, eigenCrossP0N23.1,
    eigenCrossP0N24.1, eigenCrossP0N25.1, eigenCrossP0N26.1,
    eigenCrossP0N27.1, eigenCrossP0N28.1, eigenCrossP0N29.1,
    eigenCrossP0N30.1, eigenCrossP0N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
