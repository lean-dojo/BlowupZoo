/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P33A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P33B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P33A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P33B

/-!
# The kernel of the block of the eigenfunction on panel `33`

## Motivation

What do the `32` nodes of panel `33` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP33`, `eigenCrossAbsP33` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP33`, `eigenCrossPanelP33` (one example): the literal is
  `eigenCrossPanelSum 33` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P33A.lean` and `P33B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `33` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP33 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 33 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP33N0, eigenCrossFlagP33N1, eigenCrossFlagP33N2,
    eigenCrossFlagP33N3, eigenCrossFlagP33N4, eigenCrossFlagP33N5,
    eigenCrossFlagP33N6, eigenCrossFlagP33N7, eigenCrossFlagP33N8,
    eigenCrossFlagP33N9, eigenCrossFlagP33N10, eigenCrossFlagP33N11,
    eigenCrossFlagP33N12, eigenCrossFlagP33N13, eigenCrossFlagP33N14,
    eigenCrossFlagP33N15, eigenCrossFlagP33N16, eigenCrossFlagP33N17,
    eigenCrossFlagP33N18, eigenCrossFlagP33N19, eigenCrossFlagP33N20,
    eigenCrossFlagP33N21, eigenCrossFlagP33N22, eigenCrossFlagP33N23,
    eigenCrossFlagP33N24, eigenCrossFlagP33N25, eigenCrossFlagP33N26,
    eigenCrossFlagP33N27, eigenCrossFlagP33N28, eigenCrossFlagP33N29,
    eigenCrossFlagP33N30, eigenCrossFlagP33N31]

/-- At all `32` nodes of panel `33` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP33 : ∀ i < 32, eigenCrossAbsOk 33 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP33N0.2, eigenCrossP33N1.2, eigenCrossP33N2.2,
    eigenCrossP33N3.2, eigenCrossP33N4.2, eigenCrossP33N5.2,
    eigenCrossP33N6.2, eigenCrossP33N7.2, eigenCrossP33N8.2,
    eigenCrossP33N9.2, eigenCrossP33N10.2, eigenCrossP33N11.2,
    eigenCrossP33N12.2, eigenCrossP33N13.2, eigenCrossP33N14.2,
    eigenCrossP33N15.2, eigenCrossP33N16.2, eigenCrossP33N17.2,
    eigenCrossP33N18.2, eigenCrossP33N19.2, eigenCrossP33N20.2,
    eigenCrossP33N21.2, eigenCrossP33N22.2, eigenCrossP33N23.2,
    eigenCrossP33N24.2, eigenCrossP33N25.2, eigenCrossP33N26.2,
    eigenCrossP33N27.2, eigenCrossP33N28.2, eigenCrossP33N29.2,
    eigenCrossP33N30.2, eigenCrossP33N31.2]

/-- The pair rows of the `32` nodes of panel `33` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP33 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 33 0 : ℤ) * pairsWide 930 eigenCrossLitP33N0 +
      (gramNodeWeight 33 1 : ℤ) * pairsWide 930 eigenCrossLitP33N1 +
      (gramNodeWeight 33 2 : ℤ) * pairsWide 930 eigenCrossLitP33N2 +
      (gramNodeWeight 33 3 : ℤ) * pairsWide 930 eigenCrossLitP33N3 +
      (gramNodeWeight 33 4 : ℤ) * pairsWide 930 eigenCrossLitP33N4 +
      (gramNodeWeight 33 5 : ℤ) * pairsWide 930 eigenCrossLitP33N5 +
      (gramNodeWeight 33 6 : ℤ) * pairsWide 930 eigenCrossLitP33N6 +
      (gramNodeWeight 33 7 : ℤ) * pairsWide 930 eigenCrossLitP33N7 +
      (gramNodeWeight 33 8 : ℤ) * pairsWide 930 eigenCrossLitP33N8 +
      (gramNodeWeight 33 9 : ℤ) * pairsWide 930 eigenCrossLitP33N9 +
      (gramNodeWeight 33 10 : ℤ) * pairsWide 930 eigenCrossLitP33N10 +
      (gramNodeWeight 33 11 : ℤ) * pairsWide 930 eigenCrossLitP33N11 +
      (gramNodeWeight 33 12 : ℤ) * pairsWide 930 eigenCrossLitP33N12 +
      (gramNodeWeight 33 13 : ℤ) * pairsWide 930 eigenCrossLitP33N13 +
      (gramNodeWeight 33 14 : ℤ) * pairsWide 930 eigenCrossLitP33N14 +
      (gramNodeWeight 33 15 : ℤ) * pairsWide 930 eigenCrossLitP33N15 +
      (gramNodeWeight 33 16 : ℤ) * pairsWide 930 eigenCrossLitP33N16 +
      (gramNodeWeight 33 17 : ℤ) * pairsWide 930 eigenCrossLitP33N17 +
      (gramNodeWeight 33 18 : ℤ) * pairsWide 930 eigenCrossLitP33N18 +
      (gramNodeWeight 33 19 : ℤ) * pairsWide 930 eigenCrossLitP33N19 +
      (gramNodeWeight 33 20 : ℤ) * pairsWide 930 eigenCrossLitP33N20 +
      (gramNodeWeight 33 21 : ℤ) * pairsWide 930 eigenCrossLitP33N21 +
      (gramNodeWeight 33 22 : ℤ) * pairsWide 930 eigenCrossLitP33N22 +
      (gramNodeWeight 33 23 : ℤ) * pairsWide 930 eigenCrossLitP33N23 +
      (gramNodeWeight 33 24 : ℤ) * pairsWide 930 eigenCrossLitP33N24 +
      (gramNodeWeight 33 25 : ℤ) * pairsWide 930 eigenCrossLitP33N25 +
      (gramNodeWeight 33 26 : ℤ) * pairsWide 930 eigenCrossLitP33N26 +
      (gramNodeWeight 33 27 : ℤ) * pairsWide 930 eigenCrossLitP33N27 +
      (gramNodeWeight 33 28 : ℤ) * pairsWide 930 eigenCrossLitP33N28 +
      (gramNodeWeight 33 29 : ℤ) * pairsWide 930 eigenCrossLitP33N29 +
      (gramNodeWeight 33 30 : ℤ) * pairsWide 930 eigenCrossLitP33N30 +
      (gramNodeWeight 33 31 : ℤ) * pairsWide 930 eigenCrossLitP33N31 +
      zBias 256 930))

/-- The literal of panel `33` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP33 :
    (eigenCrossPanelLitP33 : ℤ) = eigenCrossPanelSum 33 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP33 : ℤ) =
      (gramNodeWeight 33 0 : ℤ) * pairsWide 930 eigenCrossLitP33N0 +
      (gramNodeWeight 33 1 : ℤ) * pairsWide 930 eigenCrossLitP33N1 +
      (gramNodeWeight 33 2 : ℤ) * pairsWide 930 eigenCrossLitP33N2 +
      (gramNodeWeight 33 3 : ℤ) * pairsWide 930 eigenCrossLitP33N3 +
      (gramNodeWeight 33 4 : ℤ) * pairsWide 930 eigenCrossLitP33N4 +
      (gramNodeWeight 33 5 : ℤ) * pairsWide 930 eigenCrossLitP33N5 +
      (gramNodeWeight 33 6 : ℤ) * pairsWide 930 eigenCrossLitP33N6 +
      (gramNodeWeight 33 7 : ℤ) * pairsWide 930 eigenCrossLitP33N7 +
      (gramNodeWeight 33 8 : ℤ) * pairsWide 930 eigenCrossLitP33N8 +
      (gramNodeWeight 33 9 : ℤ) * pairsWide 930 eigenCrossLitP33N9 +
      (gramNodeWeight 33 10 : ℤ) * pairsWide 930 eigenCrossLitP33N10 +
      (gramNodeWeight 33 11 : ℤ) * pairsWide 930 eigenCrossLitP33N11 +
      (gramNodeWeight 33 12 : ℤ) * pairsWide 930 eigenCrossLitP33N12 +
      (gramNodeWeight 33 13 : ℤ) * pairsWide 930 eigenCrossLitP33N13 +
      (gramNodeWeight 33 14 : ℤ) * pairsWide 930 eigenCrossLitP33N14 +
      (gramNodeWeight 33 15 : ℤ) * pairsWide 930 eigenCrossLitP33N15 +
      (gramNodeWeight 33 16 : ℤ) * pairsWide 930 eigenCrossLitP33N16 +
      (gramNodeWeight 33 17 : ℤ) * pairsWide 930 eigenCrossLitP33N17 +
      (gramNodeWeight 33 18 : ℤ) * pairsWide 930 eigenCrossLitP33N18 +
      (gramNodeWeight 33 19 : ℤ) * pairsWide 930 eigenCrossLitP33N19 +
      (gramNodeWeight 33 20 : ℤ) * pairsWide 930 eigenCrossLitP33N20 +
      (gramNodeWeight 33 21 : ℤ) * pairsWide 930 eigenCrossLitP33N21 +
      (gramNodeWeight 33 22 : ℤ) * pairsWide 930 eigenCrossLitP33N22 +
      (gramNodeWeight 33 23 : ℤ) * pairsWide 930 eigenCrossLitP33N23 +
      (gramNodeWeight 33 24 : ℤ) * pairsWide 930 eigenCrossLitP33N24 +
      (gramNodeWeight 33 25 : ℤ) * pairsWide 930 eigenCrossLitP33N25 +
      (gramNodeWeight 33 26 : ℤ) * pairsWide 930 eigenCrossLitP33N26 +
      (gramNodeWeight 33 27 : ℤ) * pairsWide 930 eigenCrossLitP33N27 +
      (gramNodeWeight 33 28 : ℤ) * pairsWide 930 eigenCrossLitP33N28 +
      (gramNodeWeight 33 29 : ℤ) * pairsWide 930 eigenCrossLitP33N29 +
      (gramNodeWeight 33 30 : ℤ) * pairsWide 930 eigenCrossLitP33N30 +
      (gramNodeWeight 33 31 : ℤ) * pairsWide 930 eigenCrossLitP33N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP33 : ℤ) =
          (gramNodeWeight 33 0 : ℤ) * pairsWide 930 eigenCrossLitP33N0 +
          (gramNodeWeight 33 1 : ℤ) * pairsWide 930 eigenCrossLitP33N1 +
          (gramNodeWeight 33 2 : ℤ) * pairsWide 930 eigenCrossLitP33N2 +
          (gramNodeWeight 33 3 : ℤ) * pairsWide 930 eigenCrossLitP33N3 +
          (gramNodeWeight 33 4 : ℤ) * pairsWide 930 eigenCrossLitP33N4 +
          (gramNodeWeight 33 5 : ℤ) * pairsWide 930 eigenCrossLitP33N5 +
          (gramNodeWeight 33 6 : ℤ) * pairsWide 930 eigenCrossLitP33N6 +
          (gramNodeWeight 33 7 : ℤ) * pairsWide 930 eigenCrossLitP33N7 +
          (gramNodeWeight 33 8 : ℤ) * pairsWide 930 eigenCrossLitP33N8 +
          (gramNodeWeight 33 9 : ℤ) * pairsWide 930 eigenCrossLitP33N9 +
          (gramNodeWeight 33 10 : ℤ) * pairsWide 930 eigenCrossLitP33N10 +
          (gramNodeWeight 33 11 : ℤ) * pairsWide 930 eigenCrossLitP33N11 +
          (gramNodeWeight 33 12 : ℤ) * pairsWide 930 eigenCrossLitP33N12 +
          (gramNodeWeight 33 13 : ℤ) * pairsWide 930 eigenCrossLitP33N13 +
          (gramNodeWeight 33 14 : ℤ) * pairsWide 930 eigenCrossLitP33N14 +
          (gramNodeWeight 33 15 : ℤ) * pairsWide 930 eigenCrossLitP33N15 +
          (gramNodeWeight 33 16 : ℤ) * pairsWide 930 eigenCrossLitP33N16 +
          (gramNodeWeight 33 17 : ℤ) * pairsWide 930 eigenCrossLitP33N17 +
          (gramNodeWeight 33 18 : ℤ) * pairsWide 930 eigenCrossLitP33N18 +
          (gramNodeWeight 33 19 : ℤ) * pairsWide 930 eigenCrossLitP33N19 +
          (gramNodeWeight 33 20 : ℤ) * pairsWide 930 eigenCrossLitP33N20 +
          (gramNodeWeight 33 21 : ℤ) * pairsWide 930 eigenCrossLitP33N21 +
          (gramNodeWeight 33 22 : ℤ) * pairsWide 930 eigenCrossLitP33N22 +
          (gramNodeWeight 33 23 : ℤ) * pairsWide 930 eigenCrossLitP33N23 +
          (gramNodeWeight 33 24 : ℤ) * pairsWide 930 eigenCrossLitP33N24 +
          (gramNodeWeight 33 25 : ℤ) * pairsWide 930 eigenCrossLitP33N25 +
          (gramNodeWeight 33 26 : ℤ) * pairsWide 930 eigenCrossLitP33N26 +
          (gramNodeWeight 33 27 : ℤ) * pairsWide 930 eigenCrossLitP33N27 +
          (gramNodeWeight 33 28 : ℤ) * pairsWide 930 eigenCrossLitP33N28 +
          (gramNodeWeight 33 29 : ℤ) * pairsWide 930 eigenCrossLitP33N29 +
          (gramNodeWeight 33 30 : ℤ) * pairsWide 930 eigenCrossLitP33N30 +
          (gramNodeWeight 33 31 : ℤ) * pairsWide 930 eigenCrossLitP33N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP33N0.1, eigenCrossP33N1.1, eigenCrossP33N2.1,
    eigenCrossP33N3.1, eigenCrossP33N4.1, eigenCrossP33N5.1,
    eigenCrossP33N6.1, eigenCrossP33N7.1, eigenCrossP33N8.1,
    eigenCrossP33N9.1, eigenCrossP33N10.1, eigenCrossP33N11.1,
    eigenCrossP33N12.1, eigenCrossP33N13.1, eigenCrossP33N14.1,
    eigenCrossP33N15.1, eigenCrossP33N16.1, eigenCrossP33N17.1,
    eigenCrossP33N18.1, eigenCrossP33N19.1, eigenCrossP33N20.1,
    eigenCrossP33N21.1, eigenCrossP33N22.1, eigenCrossP33N23.1,
    eigenCrossP33N24.1, eigenCrossP33N25.1, eigenCrossP33N26.1,
    eigenCrossP33N27.1, eigenCrossP33N28.1, eigenCrossP33N29.1,
    eigenCrossP33N30.1, eigenCrossP33N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
