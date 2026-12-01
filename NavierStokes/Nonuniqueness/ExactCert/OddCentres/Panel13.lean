/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P13A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P13B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P13A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P13B

/-!
# The kernel of the block of the eigenfunction on panel `13`

## Motivation

What do the `32` nodes of panel `13` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP13`, `eigenCrossAbsP13` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP13`, `eigenCrossPanelP13` (one example): the literal is
  `eigenCrossPanelSum 13` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P13A.lean` and `P13B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `13` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP13 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 13 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP13N0, eigenCrossFlagP13N1, eigenCrossFlagP13N2,
    eigenCrossFlagP13N3, eigenCrossFlagP13N4, eigenCrossFlagP13N5,
    eigenCrossFlagP13N6, eigenCrossFlagP13N7, eigenCrossFlagP13N8,
    eigenCrossFlagP13N9, eigenCrossFlagP13N10, eigenCrossFlagP13N11,
    eigenCrossFlagP13N12, eigenCrossFlagP13N13, eigenCrossFlagP13N14,
    eigenCrossFlagP13N15, eigenCrossFlagP13N16, eigenCrossFlagP13N17,
    eigenCrossFlagP13N18, eigenCrossFlagP13N19, eigenCrossFlagP13N20,
    eigenCrossFlagP13N21, eigenCrossFlagP13N22, eigenCrossFlagP13N23,
    eigenCrossFlagP13N24, eigenCrossFlagP13N25, eigenCrossFlagP13N26,
    eigenCrossFlagP13N27, eigenCrossFlagP13N28, eigenCrossFlagP13N29,
    eigenCrossFlagP13N30, eigenCrossFlagP13N31]

/-- At all `32` nodes of panel `13` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP13 : ∀ i < 32, eigenCrossAbsOk 13 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP13N0.2, eigenCrossP13N1.2, eigenCrossP13N2.2,
    eigenCrossP13N3.2, eigenCrossP13N4.2, eigenCrossP13N5.2,
    eigenCrossP13N6.2, eigenCrossP13N7.2, eigenCrossP13N8.2,
    eigenCrossP13N9.2, eigenCrossP13N10.2, eigenCrossP13N11.2,
    eigenCrossP13N12.2, eigenCrossP13N13.2, eigenCrossP13N14.2,
    eigenCrossP13N15.2, eigenCrossP13N16.2, eigenCrossP13N17.2,
    eigenCrossP13N18.2, eigenCrossP13N19.2, eigenCrossP13N20.2,
    eigenCrossP13N21.2, eigenCrossP13N22.2, eigenCrossP13N23.2,
    eigenCrossP13N24.2, eigenCrossP13N25.2, eigenCrossP13N26.2,
    eigenCrossP13N27.2, eigenCrossP13N28.2, eigenCrossP13N29.2,
    eigenCrossP13N30.2, eigenCrossP13N31.2]

/-- The pair rows of the `32` nodes of panel `13` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP13 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 13 0 : ℤ) * pairsWide 930 eigenCrossLitP13N0 +
      (gramNodeWeight 13 1 : ℤ) * pairsWide 930 eigenCrossLitP13N1 +
      (gramNodeWeight 13 2 : ℤ) * pairsWide 930 eigenCrossLitP13N2 +
      (gramNodeWeight 13 3 : ℤ) * pairsWide 930 eigenCrossLitP13N3 +
      (gramNodeWeight 13 4 : ℤ) * pairsWide 930 eigenCrossLitP13N4 +
      (gramNodeWeight 13 5 : ℤ) * pairsWide 930 eigenCrossLitP13N5 +
      (gramNodeWeight 13 6 : ℤ) * pairsWide 930 eigenCrossLitP13N6 +
      (gramNodeWeight 13 7 : ℤ) * pairsWide 930 eigenCrossLitP13N7 +
      (gramNodeWeight 13 8 : ℤ) * pairsWide 930 eigenCrossLitP13N8 +
      (gramNodeWeight 13 9 : ℤ) * pairsWide 930 eigenCrossLitP13N9 +
      (gramNodeWeight 13 10 : ℤ) * pairsWide 930 eigenCrossLitP13N10 +
      (gramNodeWeight 13 11 : ℤ) * pairsWide 930 eigenCrossLitP13N11 +
      (gramNodeWeight 13 12 : ℤ) * pairsWide 930 eigenCrossLitP13N12 +
      (gramNodeWeight 13 13 : ℤ) * pairsWide 930 eigenCrossLitP13N13 +
      (gramNodeWeight 13 14 : ℤ) * pairsWide 930 eigenCrossLitP13N14 +
      (gramNodeWeight 13 15 : ℤ) * pairsWide 930 eigenCrossLitP13N15 +
      (gramNodeWeight 13 16 : ℤ) * pairsWide 930 eigenCrossLitP13N16 +
      (gramNodeWeight 13 17 : ℤ) * pairsWide 930 eigenCrossLitP13N17 +
      (gramNodeWeight 13 18 : ℤ) * pairsWide 930 eigenCrossLitP13N18 +
      (gramNodeWeight 13 19 : ℤ) * pairsWide 930 eigenCrossLitP13N19 +
      (gramNodeWeight 13 20 : ℤ) * pairsWide 930 eigenCrossLitP13N20 +
      (gramNodeWeight 13 21 : ℤ) * pairsWide 930 eigenCrossLitP13N21 +
      (gramNodeWeight 13 22 : ℤ) * pairsWide 930 eigenCrossLitP13N22 +
      (gramNodeWeight 13 23 : ℤ) * pairsWide 930 eigenCrossLitP13N23 +
      (gramNodeWeight 13 24 : ℤ) * pairsWide 930 eigenCrossLitP13N24 +
      (gramNodeWeight 13 25 : ℤ) * pairsWide 930 eigenCrossLitP13N25 +
      (gramNodeWeight 13 26 : ℤ) * pairsWide 930 eigenCrossLitP13N26 +
      (gramNodeWeight 13 27 : ℤ) * pairsWide 930 eigenCrossLitP13N27 +
      (gramNodeWeight 13 28 : ℤ) * pairsWide 930 eigenCrossLitP13N28 +
      (gramNodeWeight 13 29 : ℤ) * pairsWide 930 eigenCrossLitP13N29 +
      (gramNodeWeight 13 30 : ℤ) * pairsWide 930 eigenCrossLitP13N30 +
      (gramNodeWeight 13 31 : ℤ) * pairsWide 930 eigenCrossLitP13N31 +
      zBias 256 930))

/-- The literal of panel `13` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP13 :
    (eigenCrossPanelLitP13 : ℤ) = eigenCrossPanelSum 13 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP13 : ℤ) =
      (gramNodeWeight 13 0 : ℤ) * pairsWide 930 eigenCrossLitP13N0 +
      (gramNodeWeight 13 1 : ℤ) * pairsWide 930 eigenCrossLitP13N1 +
      (gramNodeWeight 13 2 : ℤ) * pairsWide 930 eigenCrossLitP13N2 +
      (gramNodeWeight 13 3 : ℤ) * pairsWide 930 eigenCrossLitP13N3 +
      (gramNodeWeight 13 4 : ℤ) * pairsWide 930 eigenCrossLitP13N4 +
      (gramNodeWeight 13 5 : ℤ) * pairsWide 930 eigenCrossLitP13N5 +
      (gramNodeWeight 13 6 : ℤ) * pairsWide 930 eigenCrossLitP13N6 +
      (gramNodeWeight 13 7 : ℤ) * pairsWide 930 eigenCrossLitP13N7 +
      (gramNodeWeight 13 8 : ℤ) * pairsWide 930 eigenCrossLitP13N8 +
      (gramNodeWeight 13 9 : ℤ) * pairsWide 930 eigenCrossLitP13N9 +
      (gramNodeWeight 13 10 : ℤ) * pairsWide 930 eigenCrossLitP13N10 +
      (gramNodeWeight 13 11 : ℤ) * pairsWide 930 eigenCrossLitP13N11 +
      (gramNodeWeight 13 12 : ℤ) * pairsWide 930 eigenCrossLitP13N12 +
      (gramNodeWeight 13 13 : ℤ) * pairsWide 930 eigenCrossLitP13N13 +
      (gramNodeWeight 13 14 : ℤ) * pairsWide 930 eigenCrossLitP13N14 +
      (gramNodeWeight 13 15 : ℤ) * pairsWide 930 eigenCrossLitP13N15 +
      (gramNodeWeight 13 16 : ℤ) * pairsWide 930 eigenCrossLitP13N16 +
      (gramNodeWeight 13 17 : ℤ) * pairsWide 930 eigenCrossLitP13N17 +
      (gramNodeWeight 13 18 : ℤ) * pairsWide 930 eigenCrossLitP13N18 +
      (gramNodeWeight 13 19 : ℤ) * pairsWide 930 eigenCrossLitP13N19 +
      (gramNodeWeight 13 20 : ℤ) * pairsWide 930 eigenCrossLitP13N20 +
      (gramNodeWeight 13 21 : ℤ) * pairsWide 930 eigenCrossLitP13N21 +
      (gramNodeWeight 13 22 : ℤ) * pairsWide 930 eigenCrossLitP13N22 +
      (gramNodeWeight 13 23 : ℤ) * pairsWide 930 eigenCrossLitP13N23 +
      (gramNodeWeight 13 24 : ℤ) * pairsWide 930 eigenCrossLitP13N24 +
      (gramNodeWeight 13 25 : ℤ) * pairsWide 930 eigenCrossLitP13N25 +
      (gramNodeWeight 13 26 : ℤ) * pairsWide 930 eigenCrossLitP13N26 +
      (gramNodeWeight 13 27 : ℤ) * pairsWide 930 eigenCrossLitP13N27 +
      (gramNodeWeight 13 28 : ℤ) * pairsWide 930 eigenCrossLitP13N28 +
      (gramNodeWeight 13 29 : ℤ) * pairsWide 930 eigenCrossLitP13N29 +
      (gramNodeWeight 13 30 : ℤ) * pairsWide 930 eigenCrossLitP13N30 +
      (gramNodeWeight 13 31 : ℤ) * pairsWide 930 eigenCrossLitP13N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP13 : ℤ) =
          (gramNodeWeight 13 0 : ℤ) * pairsWide 930 eigenCrossLitP13N0 +
          (gramNodeWeight 13 1 : ℤ) * pairsWide 930 eigenCrossLitP13N1 +
          (gramNodeWeight 13 2 : ℤ) * pairsWide 930 eigenCrossLitP13N2 +
          (gramNodeWeight 13 3 : ℤ) * pairsWide 930 eigenCrossLitP13N3 +
          (gramNodeWeight 13 4 : ℤ) * pairsWide 930 eigenCrossLitP13N4 +
          (gramNodeWeight 13 5 : ℤ) * pairsWide 930 eigenCrossLitP13N5 +
          (gramNodeWeight 13 6 : ℤ) * pairsWide 930 eigenCrossLitP13N6 +
          (gramNodeWeight 13 7 : ℤ) * pairsWide 930 eigenCrossLitP13N7 +
          (gramNodeWeight 13 8 : ℤ) * pairsWide 930 eigenCrossLitP13N8 +
          (gramNodeWeight 13 9 : ℤ) * pairsWide 930 eigenCrossLitP13N9 +
          (gramNodeWeight 13 10 : ℤ) * pairsWide 930 eigenCrossLitP13N10 +
          (gramNodeWeight 13 11 : ℤ) * pairsWide 930 eigenCrossLitP13N11 +
          (gramNodeWeight 13 12 : ℤ) * pairsWide 930 eigenCrossLitP13N12 +
          (gramNodeWeight 13 13 : ℤ) * pairsWide 930 eigenCrossLitP13N13 +
          (gramNodeWeight 13 14 : ℤ) * pairsWide 930 eigenCrossLitP13N14 +
          (gramNodeWeight 13 15 : ℤ) * pairsWide 930 eigenCrossLitP13N15 +
          (gramNodeWeight 13 16 : ℤ) * pairsWide 930 eigenCrossLitP13N16 +
          (gramNodeWeight 13 17 : ℤ) * pairsWide 930 eigenCrossLitP13N17 +
          (gramNodeWeight 13 18 : ℤ) * pairsWide 930 eigenCrossLitP13N18 +
          (gramNodeWeight 13 19 : ℤ) * pairsWide 930 eigenCrossLitP13N19 +
          (gramNodeWeight 13 20 : ℤ) * pairsWide 930 eigenCrossLitP13N20 +
          (gramNodeWeight 13 21 : ℤ) * pairsWide 930 eigenCrossLitP13N21 +
          (gramNodeWeight 13 22 : ℤ) * pairsWide 930 eigenCrossLitP13N22 +
          (gramNodeWeight 13 23 : ℤ) * pairsWide 930 eigenCrossLitP13N23 +
          (gramNodeWeight 13 24 : ℤ) * pairsWide 930 eigenCrossLitP13N24 +
          (gramNodeWeight 13 25 : ℤ) * pairsWide 930 eigenCrossLitP13N25 +
          (gramNodeWeight 13 26 : ℤ) * pairsWide 930 eigenCrossLitP13N26 +
          (gramNodeWeight 13 27 : ℤ) * pairsWide 930 eigenCrossLitP13N27 +
          (gramNodeWeight 13 28 : ℤ) * pairsWide 930 eigenCrossLitP13N28 +
          (gramNodeWeight 13 29 : ℤ) * pairsWide 930 eigenCrossLitP13N29 +
          (gramNodeWeight 13 30 : ℤ) * pairsWide 930 eigenCrossLitP13N30 +
          (gramNodeWeight 13 31 : ℤ) * pairsWide 930 eigenCrossLitP13N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP13N0.1, eigenCrossP13N1.1, eigenCrossP13N2.1,
    eigenCrossP13N3.1, eigenCrossP13N4.1, eigenCrossP13N5.1,
    eigenCrossP13N6.1, eigenCrossP13N7.1, eigenCrossP13N8.1,
    eigenCrossP13N9.1, eigenCrossP13N10.1, eigenCrossP13N11.1,
    eigenCrossP13N12.1, eigenCrossP13N13.1, eigenCrossP13N14.1,
    eigenCrossP13N15.1, eigenCrossP13N16.1, eigenCrossP13N17.1,
    eigenCrossP13N18.1, eigenCrossP13N19.1, eigenCrossP13N20.1,
    eigenCrossP13N21.1, eigenCrossP13N22.1, eigenCrossP13N23.1,
    eigenCrossP13N24.1, eigenCrossP13N25.1, eigenCrossP13N26.1,
    eigenCrossP13N27.1, eigenCrossP13N28.1, eigenCrossP13N29.1,
    eigenCrossP13N30.1, eigenCrossP13N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
