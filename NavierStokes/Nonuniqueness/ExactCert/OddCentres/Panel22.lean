/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P22A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P22B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P22A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P22B

/-!
# The kernel of the block of the eigenfunction on panel `22`

## Motivation

What do the `32` nodes of panel `22` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP22`, `eigenCrossAbsP22` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP22`, `eigenCrossPanelP22` (one example): the literal is
  `eigenCrossPanelSum 22` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P22A.lean` and `P22B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `22` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP22 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 22 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP22N0, eigenCrossFlagP22N1, eigenCrossFlagP22N2,
    eigenCrossFlagP22N3, eigenCrossFlagP22N4, eigenCrossFlagP22N5,
    eigenCrossFlagP22N6, eigenCrossFlagP22N7, eigenCrossFlagP22N8,
    eigenCrossFlagP22N9, eigenCrossFlagP22N10, eigenCrossFlagP22N11,
    eigenCrossFlagP22N12, eigenCrossFlagP22N13, eigenCrossFlagP22N14,
    eigenCrossFlagP22N15, eigenCrossFlagP22N16, eigenCrossFlagP22N17,
    eigenCrossFlagP22N18, eigenCrossFlagP22N19, eigenCrossFlagP22N20,
    eigenCrossFlagP22N21, eigenCrossFlagP22N22, eigenCrossFlagP22N23,
    eigenCrossFlagP22N24, eigenCrossFlagP22N25, eigenCrossFlagP22N26,
    eigenCrossFlagP22N27, eigenCrossFlagP22N28, eigenCrossFlagP22N29,
    eigenCrossFlagP22N30, eigenCrossFlagP22N31]

/-- At all `32` nodes of panel `22` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP22 : ∀ i < 32, eigenCrossAbsOk 22 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP22N0.2, eigenCrossP22N1.2, eigenCrossP22N2.2,
    eigenCrossP22N3.2, eigenCrossP22N4.2, eigenCrossP22N5.2,
    eigenCrossP22N6.2, eigenCrossP22N7.2, eigenCrossP22N8.2,
    eigenCrossP22N9.2, eigenCrossP22N10.2, eigenCrossP22N11.2,
    eigenCrossP22N12.2, eigenCrossP22N13.2, eigenCrossP22N14.2,
    eigenCrossP22N15.2, eigenCrossP22N16.2, eigenCrossP22N17.2,
    eigenCrossP22N18.2, eigenCrossP22N19.2, eigenCrossP22N20.2,
    eigenCrossP22N21.2, eigenCrossP22N22.2, eigenCrossP22N23.2,
    eigenCrossP22N24.2, eigenCrossP22N25.2, eigenCrossP22N26.2,
    eigenCrossP22N27.2, eigenCrossP22N28.2, eigenCrossP22N29.2,
    eigenCrossP22N30.2, eigenCrossP22N31.2]

/-- The pair rows of the `32` nodes of panel `22` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP22 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 22 0 : ℤ) * pairsWide 930 eigenCrossLitP22N0 +
      (gramNodeWeight 22 1 : ℤ) * pairsWide 930 eigenCrossLitP22N1 +
      (gramNodeWeight 22 2 : ℤ) * pairsWide 930 eigenCrossLitP22N2 +
      (gramNodeWeight 22 3 : ℤ) * pairsWide 930 eigenCrossLitP22N3 +
      (gramNodeWeight 22 4 : ℤ) * pairsWide 930 eigenCrossLitP22N4 +
      (gramNodeWeight 22 5 : ℤ) * pairsWide 930 eigenCrossLitP22N5 +
      (gramNodeWeight 22 6 : ℤ) * pairsWide 930 eigenCrossLitP22N6 +
      (gramNodeWeight 22 7 : ℤ) * pairsWide 930 eigenCrossLitP22N7 +
      (gramNodeWeight 22 8 : ℤ) * pairsWide 930 eigenCrossLitP22N8 +
      (gramNodeWeight 22 9 : ℤ) * pairsWide 930 eigenCrossLitP22N9 +
      (gramNodeWeight 22 10 : ℤ) * pairsWide 930 eigenCrossLitP22N10 +
      (gramNodeWeight 22 11 : ℤ) * pairsWide 930 eigenCrossLitP22N11 +
      (gramNodeWeight 22 12 : ℤ) * pairsWide 930 eigenCrossLitP22N12 +
      (gramNodeWeight 22 13 : ℤ) * pairsWide 930 eigenCrossLitP22N13 +
      (gramNodeWeight 22 14 : ℤ) * pairsWide 930 eigenCrossLitP22N14 +
      (gramNodeWeight 22 15 : ℤ) * pairsWide 930 eigenCrossLitP22N15 +
      (gramNodeWeight 22 16 : ℤ) * pairsWide 930 eigenCrossLitP22N16 +
      (gramNodeWeight 22 17 : ℤ) * pairsWide 930 eigenCrossLitP22N17 +
      (gramNodeWeight 22 18 : ℤ) * pairsWide 930 eigenCrossLitP22N18 +
      (gramNodeWeight 22 19 : ℤ) * pairsWide 930 eigenCrossLitP22N19 +
      (gramNodeWeight 22 20 : ℤ) * pairsWide 930 eigenCrossLitP22N20 +
      (gramNodeWeight 22 21 : ℤ) * pairsWide 930 eigenCrossLitP22N21 +
      (gramNodeWeight 22 22 : ℤ) * pairsWide 930 eigenCrossLitP22N22 +
      (gramNodeWeight 22 23 : ℤ) * pairsWide 930 eigenCrossLitP22N23 +
      (gramNodeWeight 22 24 : ℤ) * pairsWide 930 eigenCrossLitP22N24 +
      (gramNodeWeight 22 25 : ℤ) * pairsWide 930 eigenCrossLitP22N25 +
      (gramNodeWeight 22 26 : ℤ) * pairsWide 930 eigenCrossLitP22N26 +
      (gramNodeWeight 22 27 : ℤ) * pairsWide 930 eigenCrossLitP22N27 +
      (gramNodeWeight 22 28 : ℤ) * pairsWide 930 eigenCrossLitP22N28 +
      (gramNodeWeight 22 29 : ℤ) * pairsWide 930 eigenCrossLitP22N29 +
      (gramNodeWeight 22 30 : ℤ) * pairsWide 930 eigenCrossLitP22N30 +
      (gramNodeWeight 22 31 : ℤ) * pairsWide 930 eigenCrossLitP22N31 +
      zBias 256 930))

/-- The literal of panel `22` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP22 :
    (eigenCrossPanelLitP22 : ℤ) = eigenCrossPanelSum 22 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP22 : ℤ) =
      (gramNodeWeight 22 0 : ℤ) * pairsWide 930 eigenCrossLitP22N0 +
      (gramNodeWeight 22 1 : ℤ) * pairsWide 930 eigenCrossLitP22N1 +
      (gramNodeWeight 22 2 : ℤ) * pairsWide 930 eigenCrossLitP22N2 +
      (gramNodeWeight 22 3 : ℤ) * pairsWide 930 eigenCrossLitP22N3 +
      (gramNodeWeight 22 4 : ℤ) * pairsWide 930 eigenCrossLitP22N4 +
      (gramNodeWeight 22 5 : ℤ) * pairsWide 930 eigenCrossLitP22N5 +
      (gramNodeWeight 22 6 : ℤ) * pairsWide 930 eigenCrossLitP22N6 +
      (gramNodeWeight 22 7 : ℤ) * pairsWide 930 eigenCrossLitP22N7 +
      (gramNodeWeight 22 8 : ℤ) * pairsWide 930 eigenCrossLitP22N8 +
      (gramNodeWeight 22 9 : ℤ) * pairsWide 930 eigenCrossLitP22N9 +
      (gramNodeWeight 22 10 : ℤ) * pairsWide 930 eigenCrossLitP22N10 +
      (gramNodeWeight 22 11 : ℤ) * pairsWide 930 eigenCrossLitP22N11 +
      (gramNodeWeight 22 12 : ℤ) * pairsWide 930 eigenCrossLitP22N12 +
      (gramNodeWeight 22 13 : ℤ) * pairsWide 930 eigenCrossLitP22N13 +
      (gramNodeWeight 22 14 : ℤ) * pairsWide 930 eigenCrossLitP22N14 +
      (gramNodeWeight 22 15 : ℤ) * pairsWide 930 eigenCrossLitP22N15 +
      (gramNodeWeight 22 16 : ℤ) * pairsWide 930 eigenCrossLitP22N16 +
      (gramNodeWeight 22 17 : ℤ) * pairsWide 930 eigenCrossLitP22N17 +
      (gramNodeWeight 22 18 : ℤ) * pairsWide 930 eigenCrossLitP22N18 +
      (gramNodeWeight 22 19 : ℤ) * pairsWide 930 eigenCrossLitP22N19 +
      (gramNodeWeight 22 20 : ℤ) * pairsWide 930 eigenCrossLitP22N20 +
      (gramNodeWeight 22 21 : ℤ) * pairsWide 930 eigenCrossLitP22N21 +
      (gramNodeWeight 22 22 : ℤ) * pairsWide 930 eigenCrossLitP22N22 +
      (gramNodeWeight 22 23 : ℤ) * pairsWide 930 eigenCrossLitP22N23 +
      (gramNodeWeight 22 24 : ℤ) * pairsWide 930 eigenCrossLitP22N24 +
      (gramNodeWeight 22 25 : ℤ) * pairsWide 930 eigenCrossLitP22N25 +
      (gramNodeWeight 22 26 : ℤ) * pairsWide 930 eigenCrossLitP22N26 +
      (gramNodeWeight 22 27 : ℤ) * pairsWide 930 eigenCrossLitP22N27 +
      (gramNodeWeight 22 28 : ℤ) * pairsWide 930 eigenCrossLitP22N28 +
      (gramNodeWeight 22 29 : ℤ) * pairsWide 930 eigenCrossLitP22N29 +
      (gramNodeWeight 22 30 : ℤ) * pairsWide 930 eigenCrossLitP22N30 +
      (gramNodeWeight 22 31 : ℤ) * pairsWide 930 eigenCrossLitP22N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP22 : ℤ) =
          (gramNodeWeight 22 0 : ℤ) * pairsWide 930 eigenCrossLitP22N0 +
          (gramNodeWeight 22 1 : ℤ) * pairsWide 930 eigenCrossLitP22N1 +
          (gramNodeWeight 22 2 : ℤ) * pairsWide 930 eigenCrossLitP22N2 +
          (gramNodeWeight 22 3 : ℤ) * pairsWide 930 eigenCrossLitP22N3 +
          (gramNodeWeight 22 4 : ℤ) * pairsWide 930 eigenCrossLitP22N4 +
          (gramNodeWeight 22 5 : ℤ) * pairsWide 930 eigenCrossLitP22N5 +
          (gramNodeWeight 22 6 : ℤ) * pairsWide 930 eigenCrossLitP22N6 +
          (gramNodeWeight 22 7 : ℤ) * pairsWide 930 eigenCrossLitP22N7 +
          (gramNodeWeight 22 8 : ℤ) * pairsWide 930 eigenCrossLitP22N8 +
          (gramNodeWeight 22 9 : ℤ) * pairsWide 930 eigenCrossLitP22N9 +
          (gramNodeWeight 22 10 : ℤ) * pairsWide 930 eigenCrossLitP22N10 +
          (gramNodeWeight 22 11 : ℤ) * pairsWide 930 eigenCrossLitP22N11 +
          (gramNodeWeight 22 12 : ℤ) * pairsWide 930 eigenCrossLitP22N12 +
          (gramNodeWeight 22 13 : ℤ) * pairsWide 930 eigenCrossLitP22N13 +
          (gramNodeWeight 22 14 : ℤ) * pairsWide 930 eigenCrossLitP22N14 +
          (gramNodeWeight 22 15 : ℤ) * pairsWide 930 eigenCrossLitP22N15 +
          (gramNodeWeight 22 16 : ℤ) * pairsWide 930 eigenCrossLitP22N16 +
          (gramNodeWeight 22 17 : ℤ) * pairsWide 930 eigenCrossLitP22N17 +
          (gramNodeWeight 22 18 : ℤ) * pairsWide 930 eigenCrossLitP22N18 +
          (gramNodeWeight 22 19 : ℤ) * pairsWide 930 eigenCrossLitP22N19 +
          (gramNodeWeight 22 20 : ℤ) * pairsWide 930 eigenCrossLitP22N20 +
          (gramNodeWeight 22 21 : ℤ) * pairsWide 930 eigenCrossLitP22N21 +
          (gramNodeWeight 22 22 : ℤ) * pairsWide 930 eigenCrossLitP22N22 +
          (gramNodeWeight 22 23 : ℤ) * pairsWide 930 eigenCrossLitP22N23 +
          (gramNodeWeight 22 24 : ℤ) * pairsWide 930 eigenCrossLitP22N24 +
          (gramNodeWeight 22 25 : ℤ) * pairsWide 930 eigenCrossLitP22N25 +
          (gramNodeWeight 22 26 : ℤ) * pairsWide 930 eigenCrossLitP22N26 +
          (gramNodeWeight 22 27 : ℤ) * pairsWide 930 eigenCrossLitP22N27 +
          (gramNodeWeight 22 28 : ℤ) * pairsWide 930 eigenCrossLitP22N28 +
          (gramNodeWeight 22 29 : ℤ) * pairsWide 930 eigenCrossLitP22N29 +
          (gramNodeWeight 22 30 : ℤ) * pairsWide 930 eigenCrossLitP22N30 +
          (gramNodeWeight 22 31 : ℤ) * pairsWide 930 eigenCrossLitP22N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP22N0.1, eigenCrossP22N1.1, eigenCrossP22N2.1,
    eigenCrossP22N3.1, eigenCrossP22N4.1, eigenCrossP22N5.1,
    eigenCrossP22N6.1, eigenCrossP22N7.1, eigenCrossP22N8.1,
    eigenCrossP22N9.1, eigenCrossP22N10.1, eigenCrossP22N11.1,
    eigenCrossP22N12.1, eigenCrossP22N13.1, eigenCrossP22N14.1,
    eigenCrossP22N15.1, eigenCrossP22N16.1, eigenCrossP22N17.1,
    eigenCrossP22N18.1, eigenCrossP22N19.1, eigenCrossP22N20.1,
    eigenCrossP22N21.1, eigenCrossP22N22.1, eigenCrossP22N23.1,
    eigenCrossP22N24.1, eigenCrossP22N25.1, eigenCrossP22N26.1,
    eigenCrossP22N27.1, eigenCrossP22N28.1, eigenCrossP22N29.1,
    eigenCrossP22N30.1, eigenCrossP22N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
