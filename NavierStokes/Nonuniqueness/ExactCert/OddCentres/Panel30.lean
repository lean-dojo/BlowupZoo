/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P30A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P30B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P30A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P30B

/-!
# The kernel of the block of the eigenfunction on panel `30`

## Motivation

What do the `32` nodes of panel `30` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP30`, `eigenCrossAbsP30` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP30`, `eigenCrossPanelP30` (one example): the literal is
  `eigenCrossPanelSum 30` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P30A.lean` and `P30B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `30` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP30 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 30 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP30N0, eigenCrossFlagP30N1, eigenCrossFlagP30N2,
    eigenCrossFlagP30N3, eigenCrossFlagP30N4, eigenCrossFlagP30N5,
    eigenCrossFlagP30N6, eigenCrossFlagP30N7, eigenCrossFlagP30N8,
    eigenCrossFlagP30N9, eigenCrossFlagP30N10, eigenCrossFlagP30N11,
    eigenCrossFlagP30N12, eigenCrossFlagP30N13, eigenCrossFlagP30N14,
    eigenCrossFlagP30N15, eigenCrossFlagP30N16, eigenCrossFlagP30N17,
    eigenCrossFlagP30N18, eigenCrossFlagP30N19, eigenCrossFlagP30N20,
    eigenCrossFlagP30N21, eigenCrossFlagP30N22, eigenCrossFlagP30N23,
    eigenCrossFlagP30N24, eigenCrossFlagP30N25, eigenCrossFlagP30N26,
    eigenCrossFlagP30N27, eigenCrossFlagP30N28, eigenCrossFlagP30N29,
    eigenCrossFlagP30N30, eigenCrossFlagP30N31]

/-- At all `32` nodes of panel `30` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP30 : ∀ i < 32, eigenCrossAbsOk 30 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP30N0.2, eigenCrossP30N1.2, eigenCrossP30N2.2,
    eigenCrossP30N3.2, eigenCrossP30N4.2, eigenCrossP30N5.2,
    eigenCrossP30N6.2, eigenCrossP30N7.2, eigenCrossP30N8.2,
    eigenCrossP30N9.2, eigenCrossP30N10.2, eigenCrossP30N11.2,
    eigenCrossP30N12.2, eigenCrossP30N13.2, eigenCrossP30N14.2,
    eigenCrossP30N15.2, eigenCrossP30N16.2, eigenCrossP30N17.2,
    eigenCrossP30N18.2, eigenCrossP30N19.2, eigenCrossP30N20.2,
    eigenCrossP30N21.2, eigenCrossP30N22.2, eigenCrossP30N23.2,
    eigenCrossP30N24.2, eigenCrossP30N25.2, eigenCrossP30N26.2,
    eigenCrossP30N27.2, eigenCrossP30N28.2, eigenCrossP30N29.2,
    eigenCrossP30N30.2, eigenCrossP30N31.2]

/-- The pair rows of the `32` nodes of panel `30` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP30 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 30 0 : ℤ) * pairsWide 930 eigenCrossLitP30N0 +
      (gramNodeWeight 30 1 : ℤ) * pairsWide 930 eigenCrossLitP30N1 +
      (gramNodeWeight 30 2 : ℤ) * pairsWide 930 eigenCrossLitP30N2 +
      (gramNodeWeight 30 3 : ℤ) * pairsWide 930 eigenCrossLitP30N3 +
      (gramNodeWeight 30 4 : ℤ) * pairsWide 930 eigenCrossLitP30N4 +
      (gramNodeWeight 30 5 : ℤ) * pairsWide 930 eigenCrossLitP30N5 +
      (gramNodeWeight 30 6 : ℤ) * pairsWide 930 eigenCrossLitP30N6 +
      (gramNodeWeight 30 7 : ℤ) * pairsWide 930 eigenCrossLitP30N7 +
      (gramNodeWeight 30 8 : ℤ) * pairsWide 930 eigenCrossLitP30N8 +
      (gramNodeWeight 30 9 : ℤ) * pairsWide 930 eigenCrossLitP30N9 +
      (gramNodeWeight 30 10 : ℤ) * pairsWide 930 eigenCrossLitP30N10 +
      (gramNodeWeight 30 11 : ℤ) * pairsWide 930 eigenCrossLitP30N11 +
      (gramNodeWeight 30 12 : ℤ) * pairsWide 930 eigenCrossLitP30N12 +
      (gramNodeWeight 30 13 : ℤ) * pairsWide 930 eigenCrossLitP30N13 +
      (gramNodeWeight 30 14 : ℤ) * pairsWide 930 eigenCrossLitP30N14 +
      (gramNodeWeight 30 15 : ℤ) * pairsWide 930 eigenCrossLitP30N15 +
      (gramNodeWeight 30 16 : ℤ) * pairsWide 930 eigenCrossLitP30N16 +
      (gramNodeWeight 30 17 : ℤ) * pairsWide 930 eigenCrossLitP30N17 +
      (gramNodeWeight 30 18 : ℤ) * pairsWide 930 eigenCrossLitP30N18 +
      (gramNodeWeight 30 19 : ℤ) * pairsWide 930 eigenCrossLitP30N19 +
      (gramNodeWeight 30 20 : ℤ) * pairsWide 930 eigenCrossLitP30N20 +
      (gramNodeWeight 30 21 : ℤ) * pairsWide 930 eigenCrossLitP30N21 +
      (gramNodeWeight 30 22 : ℤ) * pairsWide 930 eigenCrossLitP30N22 +
      (gramNodeWeight 30 23 : ℤ) * pairsWide 930 eigenCrossLitP30N23 +
      (gramNodeWeight 30 24 : ℤ) * pairsWide 930 eigenCrossLitP30N24 +
      (gramNodeWeight 30 25 : ℤ) * pairsWide 930 eigenCrossLitP30N25 +
      (gramNodeWeight 30 26 : ℤ) * pairsWide 930 eigenCrossLitP30N26 +
      (gramNodeWeight 30 27 : ℤ) * pairsWide 930 eigenCrossLitP30N27 +
      (gramNodeWeight 30 28 : ℤ) * pairsWide 930 eigenCrossLitP30N28 +
      (gramNodeWeight 30 29 : ℤ) * pairsWide 930 eigenCrossLitP30N29 +
      (gramNodeWeight 30 30 : ℤ) * pairsWide 930 eigenCrossLitP30N30 +
      (gramNodeWeight 30 31 : ℤ) * pairsWide 930 eigenCrossLitP30N31 +
      zBias 256 930))

/-- The literal of panel `30` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP30 :
    (eigenCrossPanelLitP30 : ℤ) = eigenCrossPanelSum 30 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP30 : ℤ) =
      (gramNodeWeight 30 0 : ℤ) * pairsWide 930 eigenCrossLitP30N0 +
      (gramNodeWeight 30 1 : ℤ) * pairsWide 930 eigenCrossLitP30N1 +
      (gramNodeWeight 30 2 : ℤ) * pairsWide 930 eigenCrossLitP30N2 +
      (gramNodeWeight 30 3 : ℤ) * pairsWide 930 eigenCrossLitP30N3 +
      (gramNodeWeight 30 4 : ℤ) * pairsWide 930 eigenCrossLitP30N4 +
      (gramNodeWeight 30 5 : ℤ) * pairsWide 930 eigenCrossLitP30N5 +
      (gramNodeWeight 30 6 : ℤ) * pairsWide 930 eigenCrossLitP30N6 +
      (gramNodeWeight 30 7 : ℤ) * pairsWide 930 eigenCrossLitP30N7 +
      (gramNodeWeight 30 8 : ℤ) * pairsWide 930 eigenCrossLitP30N8 +
      (gramNodeWeight 30 9 : ℤ) * pairsWide 930 eigenCrossLitP30N9 +
      (gramNodeWeight 30 10 : ℤ) * pairsWide 930 eigenCrossLitP30N10 +
      (gramNodeWeight 30 11 : ℤ) * pairsWide 930 eigenCrossLitP30N11 +
      (gramNodeWeight 30 12 : ℤ) * pairsWide 930 eigenCrossLitP30N12 +
      (gramNodeWeight 30 13 : ℤ) * pairsWide 930 eigenCrossLitP30N13 +
      (gramNodeWeight 30 14 : ℤ) * pairsWide 930 eigenCrossLitP30N14 +
      (gramNodeWeight 30 15 : ℤ) * pairsWide 930 eigenCrossLitP30N15 +
      (gramNodeWeight 30 16 : ℤ) * pairsWide 930 eigenCrossLitP30N16 +
      (gramNodeWeight 30 17 : ℤ) * pairsWide 930 eigenCrossLitP30N17 +
      (gramNodeWeight 30 18 : ℤ) * pairsWide 930 eigenCrossLitP30N18 +
      (gramNodeWeight 30 19 : ℤ) * pairsWide 930 eigenCrossLitP30N19 +
      (gramNodeWeight 30 20 : ℤ) * pairsWide 930 eigenCrossLitP30N20 +
      (gramNodeWeight 30 21 : ℤ) * pairsWide 930 eigenCrossLitP30N21 +
      (gramNodeWeight 30 22 : ℤ) * pairsWide 930 eigenCrossLitP30N22 +
      (gramNodeWeight 30 23 : ℤ) * pairsWide 930 eigenCrossLitP30N23 +
      (gramNodeWeight 30 24 : ℤ) * pairsWide 930 eigenCrossLitP30N24 +
      (gramNodeWeight 30 25 : ℤ) * pairsWide 930 eigenCrossLitP30N25 +
      (gramNodeWeight 30 26 : ℤ) * pairsWide 930 eigenCrossLitP30N26 +
      (gramNodeWeight 30 27 : ℤ) * pairsWide 930 eigenCrossLitP30N27 +
      (gramNodeWeight 30 28 : ℤ) * pairsWide 930 eigenCrossLitP30N28 +
      (gramNodeWeight 30 29 : ℤ) * pairsWide 930 eigenCrossLitP30N29 +
      (gramNodeWeight 30 30 : ℤ) * pairsWide 930 eigenCrossLitP30N30 +
      (gramNodeWeight 30 31 : ℤ) * pairsWide 930 eigenCrossLitP30N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP30 : ℤ) =
          (gramNodeWeight 30 0 : ℤ) * pairsWide 930 eigenCrossLitP30N0 +
          (gramNodeWeight 30 1 : ℤ) * pairsWide 930 eigenCrossLitP30N1 +
          (gramNodeWeight 30 2 : ℤ) * pairsWide 930 eigenCrossLitP30N2 +
          (gramNodeWeight 30 3 : ℤ) * pairsWide 930 eigenCrossLitP30N3 +
          (gramNodeWeight 30 4 : ℤ) * pairsWide 930 eigenCrossLitP30N4 +
          (gramNodeWeight 30 5 : ℤ) * pairsWide 930 eigenCrossLitP30N5 +
          (gramNodeWeight 30 6 : ℤ) * pairsWide 930 eigenCrossLitP30N6 +
          (gramNodeWeight 30 7 : ℤ) * pairsWide 930 eigenCrossLitP30N7 +
          (gramNodeWeight 30 8 : ℤ) * pairsWide 930 eigenCrossLitP30N8 +
          (gramNodeWeight 30 9 : ℤ) * pairsWide 930 eigenCrossLitP30N9 +
          (gramNodeWeight 30 10 : ℤ) * pairsWide 930 eigenCrossLitP30N10 +
          (gramNodeWeight 30 11 : ℤ) * pairsWide 930 eigenCrossLitP30N11 +
          (gramNodeWeight 30 12 : ℤ) * pairsWide 930 eigenCrossLitP30N12 +
          (gramNodeWeight 30 13 : ℤ) * pairsWide 930 eigenCrossLitP30N13 +
          (gramNodeWeight 30 14 : ℤ) * pairsWide 930 eigenCrossLitP30N14 +
          (gramNodeWeight 30 15 : ℤ) * pairsWide 930 eigenCrossLitP30N15 +
          (gramNodeWeight 30 16 : ℤ) * pairsWide 930 eigenCrossLitP30N16 +
          (gramNodeWeight 30 17 : ℤ) * pairsWide 930 eigenCrossLitP30N17 +
          (gramNodeWeight 30 18 : ℤ) * pairsWide 930 eigenCrossLitP30N18 +
          (gramNodeWeight 30 19 : ℤ) * pairsWide 930 eigenCrossLitP30N19 +
          (gramNodeWeight 30 20 : ℤ) * pairsWide 930 eigenCrossLitP30N20 +
          (gramNodeWeight 30 21 : ℤ) * pairsWide 930 eigenCrossLitP30N21 +
          (gramNodeWeight 30 22 : ℤ) * pairsWide 930 eigenCrossLitP30N22 +
          (gramNodeWeight 30 23 : ℤ) * pairsWide 930 eigenCrossLitP30N23 +
          (gramNodeWeight 30 24 : ℤ) * pairsWide 930 eigenCrossLitP30N24 +
          (gramNodeWeight 30 25 : ℤ) * pairsWide 930 eigenCrossLitP30N25 +
          (gramNodeWeight 30 26 : ℤ) * pairsWide 930 eigenCrossLitP30N26 +
          (gramNodeWeight 30 27 : ℤ) * pairsWide 930 eigenCrossLitP30N27 +
          (gramNodeWeight 30 28 : ℤ) * pairsWide 930 eigenCrossLitP30N28 +
          (gramNodeWeight 30 29 : ℤ) * pairsWide 930 eigenCrossLitP30N29 +
          (gramNodeWeight 30 30 : ℤ) * pairsWide 930 eigenCrossLitP30N30 +
          (gramNodeWeight 30 31 : ℤ) * pairsWide 930 eigenCrossLitP30N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP30N0.1, eigenCrossP30N1.1, eigenCrossP30N2.1,
    eigenCrossP30N3.1, eigenCrossP30N4.1, eigenCrossP30N5.1,
    eigenCrossP30N6.1, eigenCrossP30N7.1, eigenCrossP30N8.1,
    eigenCrossP30N9.1, eigenCrossP30N10.1, eigenCrossP30N11.1,
    eigenCrossP30N12.1, eigenCrossP30N13.1, eigenCrossP30N14.1,
    eigenCrossP30N15.1, eigenCrossP30N16.1, eigenCrossP30N17.1,
    eigenCrossP30N18.1, eigenCrossP30N19.1, eigenCrossP30N20.1,
    eigenCrossP30N21.1, eigenCrossP30N22.1, eigenCrossP30N23.1,
    eigenCrossP30N24.1, eigenCrossP30N25.1, eigenCrossP30N26.1,
    eigenCrossP30N27.1, eigenCrossP30N28.1, eigenCrossP30N29.1,
    eigenCrossP30N30.1, eigenCrossP30N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
