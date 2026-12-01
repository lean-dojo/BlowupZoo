/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P35A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P35B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P35A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P35B

/-!
# The kernel of the block of the eigenfunction on panel `35`

## Motivation

What do the `32` nodes of panel `35` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP35`, `eigenCrossAbsP35` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP35`, `eigenCrossPanelP35` (one example): the literal is
  `eigenCrossPanelSum 35` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P35A.lean` and `P35B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `35` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP35 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 35 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP35N0, eigenCrossFlagP35N1, eigenCrossFlagP35N2,
    eigenCrossFlagP35N3, eigenCrossFlagP35N4, eigenCrossFlagP35N5,
    eigenCrossFlagP35N6, eigenCrossFlagP35N7, eigenCrossFlagP35N8,
    eigenCrossFlagP35N9, eigenCrossFlagP35N10, eigenCrossFlagP35N11,
    eigenCrossFlagP35N12, eigenCrossFlagP35N13, eigenCrossFlagP35N14,
    eigenCrossFlagP35N15, eigenCrossFlagP35N16, eigenCrossFlagP35N17,
    eigenCrossFlagP35N18, eigenCrossFlagP35N19, eigenCrossFlagP35N20,
    eigenCrossFlagP35N21, eigenCrossFlagP35N22, eigenCrossFlagP35N23,
    eigenCrossFlagP35N24, eigenCrossFlagP35N25, eigenCrossFlagP35N26,
    eigenCrossFlagP35N27, eigenCrossFlagP35N28, eigenCrossFlagP35N29,
    eigenCrossFlagP35N30, eigenCrossFlagP35N31]

/-- At all `32` nodes of panel `35` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP35 : ∀ i < 32, eigenCrossAbsOk 35 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP35N0.2, eigenCrossP35N1.2, eigenCrossP35N2.2,
    eigenCrossP35N3.2, eigenCrossP35N4.2, eigenCrossP35N5.2,
    eigenCrossP35N6.2, eigenCrossP35N7.2, eigenCrossP35N8.2,
    eigenCrossP35N9.2, eigenCrossP35N10.2, eigenCrossP35N11.2,
    eigenCrossP35N12.2, eigenCrossP35N13.2, eigenCrossP35N14.2,
    eigenCrossP35N15.2, eigenCrossP35N16.2, eigenCrossP35N17.2,
    eigenCrossP35N18.2, eigenCrossP35N19.2, eigenCrossP35N20.2,
    eigenCrossP35N21.2, eigenCrossP35N22.2, eigenCrossP35N23.2,
    eigenCrossP35N24.2, eigenCrossP35N25.2, eigenCrossP35N26.2,
    eigenCrossP35N27.2, eigenCrossP35N28.2, eigenCrossP35N29.2,
    eigenCrossP35N30.2, eigenCrossP35N31.2]

/-- The pair rows of the `32` nodes of panel `35` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP35 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 35 0 : ℤ) * pairsWide 930 eigenCrossLitP35N0 +
      (gramNodeWeight 35 1 : ℤ) * pairsWide 930 eigenCrossLitP35N1 +
      (gramNodeWeight 35 2 : ℤ) * pairsWide 930 eigenCrossLitP35N2 +
      (gramNodeWeight 35 3 : ℤ) * pairsWide 930 eigenCrossLitP35N3 +
      (gramNodeWeight 35 4 : ℤ) * pairsWide 930 eigenCrossLitP35N4 +
      (gramNodeWeight 35 5 : ℤ) * pairsWide 930 eigenCrossLitP35N5 +
      (gramNodeWeight 35 6 : ℤ) * pairsWide 930 eigenCrossLitP35N6 +
      (gramNodeWeight 35 7 : ℤ) * pairsWide 930 eigenCrossLitP35N7 +
      (gramNodeWeight 35 8 : ℤ) * pairsWide 930 eigenCrossLitP35N8 +
      (gramNodeWeight 35 9 : ℤ) * pairsWide 930 eigenCrossLitP35N9 +
      (gramNodeWeight 35 10 : ℤ) * pairsWide 930 eigenCrossLitP35N10 +
      (gramNodeWeight 35 11 : ℤ) * pairsWide 930 eigenCrossLitP35N11 +
      (gramNodeWeight 35 12 : ℤ) * pairsWide 930 eigenCrossLitP35N12 +
      (gramNodeWeight 35 13 : ℤ) * pairsWide 930 eigenCrossLitP35N13 +
      (gramNodeWeight 35 14 : ℤ) * pairsWide 930 eigenCrossLitP35N14 +
      (gramNodeWeight 35 15 : ℤ) * pairsWide 930 eigenCrossLitP35N15 +
      (gramNodeWeight 35 16 : ℤ) * pairsWide 930 eigenCrossLitP35N16 +
      (gramNodeWeight 35 17 : ℤ) * pairsWide 930 eigenCrossLitP35N17 +
      (gramNodeWeight 35 18 : ℤ) * pairsWide 930 eigenCrossLitP35N18 +
      (gramNodeWeight 35 19 : ℤ) * pairsWide 930 eigenCrossLitP35N19 +
      (gramNodeWeight 35 20 : ℤ) * pairsWide 930 eigenCrossLitP35N20 +
      (gramNodeWeight 35 21 : ℤ) * pairsWide 930 eigenCrossLitP35N21 +
      (gramNodeWeight 35 22 : ℤ) * pairsWide 930 eigenCrossLitP35N22 +
      (gramNodeWeight 35 23 : ℤ) * pairsWide 930 eigenCrossLitP35N23 +
      (gramNodeWeight 35 24 : ℤ) * pairsWide 930 eigenCrossLitP35N24 +
      (gramNodeWeight 35 25 : ℤ) * pairsWide 930 eigenCrossLitP35N25 +
      (gramNodeWeight 35 26 : ℤ) * pairsWide 930 eigenCrossLitP35N26 +
      (gramNodeWeight 35 27 : ℤ) * pairsWide 930 eigenCrossLitP35N27 +
      (gramNodeWeight 35 28 : ℤ) * pairsWide 930 eigenCrossLitP35N28 +
      (gramNodeWeight 35 29 : ℤ) * pairsWide 930 eigenCrossLitP35N29 +
      (gramNodeWeight 35 30 : ℤ) * pairsWide 930 eigenCrossLitP35N30 +
      (gramNodeWeight 35 31 : ℤ) * pairsWide 930 eigenCrossLitP35N31 +
      zBias 256 930))

/-- The literal of panel `35` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP35 :
    (eigenCrossPanelLitP35 : ℤ) = eigenCrossPanelSum 35 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP35 : ℤ) =
      (gramNodeWeight 35 0 : ℤ) * pairsWide 930 eigenCrossLitP35N0 +
      (gramNodeWeight 35 1 : ℤ) * pairsWide 930 eigenCrossLitP35N1 +
      (gramNodeWeight 35 2 : ℤ) * pairsWide 930 eigenCrossLitP35N2 +
      (gramNodeWeight 35 3 : ℤ) * pairsWide 930 eigenCrossLitP35N3 +
      (gramNodeWeight 35 4 : ℤ) * pairsWide 930 eigenCrossLitP35N4 +
      (gramNodeWeight 35 5 : ℤ) * pairsWide 930 eigenCrossLitP35N5 +
      (gramNodeWeight 35 6 : ℤ) * pairsWide 930 eigenCrossLitP35N6 +
      (gramNodeWeight 35 7 : ℤ) * pairsWide 930 eigenCrossLitP35N7 +
      (gramNodeWeight 35 8 : ℤ) * pairsWide 930 eigenCrossLitP35N8 +
      (gramNodeWeight 35 9 : ℤ) * pairsWide 930 eigenCrossLitP35N9 +
      (gramNodeWeight 35 10 : ℤ) * pairsWide 930 eigenCrossLitP35N10 +
      (gramNodeWeight 35 11 : ℤ) * pairsWide 930 eigenCrossLitP35N11 +
      (gramNodeWeight 35 12 : ℤ) * pairsWide 930 eigenCrossLitP35N12 +
      (gramNodeWeight 35 13 : ℤ) * pairsWide 930 eigenCrossLitP35N13 +
      (gramNodeWeight 35 14 : ℤ) * pairsWide 930 eigenCrossLitP35N14 +
      (gramNodeWeight 35 15 : ℤ) * pairsWide 930 eigenCrossLitP35N15 +
      (gramNodeWeight 35 16 : ℤ) * pairsWide 930 eigenCrossLitP35N16 +
      (gramNodeWeight 35 17 : ℤ) * pairsWide 930 eigenCrossLitP35N17 +
      (gramNodeWeight 35 18 : ℤ) * pairsWide 930 eigenCrossLitP35N18 +
      (gramNodeWeight 35 19 : ℤ) * pairsWide 930 eigenCrossLitP35N19 +
      (gramNodeWeight 35 20 : ℤ) * pairsWide 930 eigenCrossLitP35N20 +
      (gramNodeWeight 35 21 : ℤ) * pairsWide 930 eigenCrossLitP35N21 +
      (gramNodeWeight 35 22 : ℤ) * pairsWide 930 eigenCrossLitP35N22 +
      (gramNodeWeight 35 23 : ℤ) * pairsWide 930 eigenCrossLitP35N23 +
      (gramNodeWeight 35 24 : ℤ) * pairsWide 930 eigenCrossLitP35N24 +
      (gramNodeWeight 35 25 : ℤ) * pairsWide 930 eigenCrossLitP35N25 +
      (gramNodeWeight 35 26 : ℤ) * pairsWide 930 eigenCrossLitP35N26 +
      (gramNodeWeight 35 27 : ℤ) * pairsWide 930 eigenCrossLitP35N27 +
      (gramNodeWeight 35 28 : ℤ) * pairsWide 930 eigenCrossLitP35N28 +
      (gramNodeWeight 35 29 : ℤ) * pairsWide 930 eigenCrossLitP35N29 +
      (gramNodeWeight 35 30 : ℤ) * pairsWide 930 eigenCrossLitP35N30 +
      (gramNodeWeight 35 31 : ℤ) * pairsWide 930 eigenCrossLitP35N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP35 : ℤ) =
          (gramNodeWeight 35 0 : ℤ) * pairsWide 930 eigenCrossLitP35N0 +
          (gramNodeWeight 35 1 : ℤ) * pairsWide 930 eigenCrossLitP35N1 +
          (gramNodeWeight 35 2 : ℤ) * pairsWide 930 eigenCrossLitP35N2 +
          (gramNodeWeight 35 3 : ℤ) * pairsWide 930 eigenCrossLitP35N3 +
          (gramNodeWeight 35 4 : ℤ) * pairsWide 930 eigenCrossLitP35N4 +
          (gramNodeWeight 35 5 : ℤ) * pairsWide 930 eigenCrossLitP35N5 +
          (gramNodeWeight 35 6 : ℤ) * pairsWide 930 eigenCrossLitP35N6 +
          (gramNodeWeight 35 7 : ℤ) * pairsWide 930 eigenCrossLitP35N7 +
          (gramNodeWeight 35 8 : ℤ) * pairsWide 930 eigenCrossLitP35N8 +
          (gramNodeWeight 35 9 : ℤ) * pairsWide 930 eigenCrossLitP35N9 +
          (gramNodeWeight 35 10 : ℤ) * pairsWide 930 eigenCrossLitP35N10 +
          (gramNodeWeight 35 11 : ℤ) * pairsWide 930 eigenCrossLitP35N11 +
          (gramNodeWeight 35 12 : ℤ) * pairsWide 930 eigenCrossLitP35N12 +
          (gramNodeWeight 35 13 : ℤ) * pairsWide 930 eigenCrossLitP35N13 +
          (gramNodeWeight 35 14 : ℤ) * pairsWide 930 eigenCrossLitP35N14 +
          (gramNodeWeight 35 15 : ℤ) * pairsWide 930 eigenCrossLitP35N15 +
          (gramNodeWeight 35 16 : ℤ) * pairsWide 930 eigenCrossLitP35N16 +
          (gramNodeWeight 35 17 : ℤ) * pairsWide 930 eigenCrossLitP35N17 +
          (gramNodeWeight 35 18 : ℤ) * pairsWide 930 eigenCrossLitP35N18 +
          (gramNodeWeight 35 19 : ℤ) * pairsWide 930 eigenCrossLitP35N19 +
          (gramNodeWeight 35 20 : ℤ) * pairsWide 930 eigenCrossLitP35N20 +
          (gramNodeWeight 35 21 : ℤ) * pairsWide 930 eigenCrossLitP35N21 +
          (gramNodeWeight 35 22 : ℤ) * pairsWide 930 eigenCrossLitP35N22 +
          (gramNodeWeight 35 23 : ℤ) * pairsWide 930 eigenCrossLitP35N23 +
          (gramNodeWeight 35 24 : ℤ) * pairsWide 930 eigenCrossLitP35N24 +
          (gramNodeWeight 35 25 : ℤ) * pairsWide 930 eigenCrossLitP35N25 +
          (gramNodeWeight 35 26 : ℤ) * pairsWide 930 eigenCrossLitP35N26 +
          (gramNodeWeight 35 27 : ℤ) * pairsWide 930 eigenCrossLitP35N27 +
          (gramNodeWeight 35 28 : ℤ) * pairsWide 930 eigenCrossLitP35N28 +
          (gramNodeWeight 35 29 : ℤ) * pairsWide 930 eigenCrossLitP35N29 +
          (gramNodeWeight 35 30 : ℤ) * pairsWide 930 eigenCrossLitP35N30 +
          (gramNodeWeight 35 31 : ℤ) * pairsWide 930 eigenCrossLitP35N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP35N0.1, eigenCrossP35N1.1, eigenCrossP35N2.1,
    eigenCrossP35N3.1, eigenCrossP35N4.1, eigenCrossP35N5.1,
    eigenCrossP35N6.1, eigenCrossP35N7.1, eigenCrossP35N8.1,
    eigenCrossP35N9.1, eigenCrossP35N10.1, eigenCrossP35N11.1,
    eigenCrossP35N12.1, eigenCrossP35N13.1, eigenCrossP35N14.1,
    eigenCrossP35N15.1, eigenCrossP35N16.1, eigenCrossP35N17.1,
    eigenCrossP35N18.1, eigenCrossP35N19.1, eigenCrossP35N20.1,
    eigenCrossP35N21.1, eigenCrossP35N22.1, eigenCrossP35N23.1,
    eigenCrossP35N24.1, eigenCrossP35N25.1, eigenCrossP35N26.1,
    eigenCrossP35N27.1, eigenCrossP35N28.1, eigenCrossP35N29.1,
    eigenCrossP35N30.1, eigenCrossP35N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
