/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P5A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P5B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P5A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P5B

/-!
# The kernel of the block of the eigenfunction on panel `5`

## Motivation

What do the `32` nodes of panel `5` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP5`, `eigenCrossAbsP5` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP5`, `eigenCrossPanelP5` (one example): the literal is `eigenCrossPanelSum 5`
  plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P5A.lean` and `P5B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `5` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP5 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 5 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP5N0, eigenCrossFlagP5N1, eigenCrossFlagP5N2,
    eigenCrossFlagP5N3, eigenCrossFlagP5N4, eigenCrossFlagP5N5,
    eigenCrossFlagP5N6, eigenCrossFlagP5N7, eigenCrossFlagP5N8,
    eigenCrossFlagP5N9, eigenCrossFlagP5N10, eigenCrossFlagP5N11,
    eigenCrossFlagP5N12, eigenCrossFlagP5N13, eigenCrossFlagP5N14,
    eigenCrossFlagP5N15, eigenCrossFlagP5N16, eigenCrossFlagP5N17,
    eigenCrossFlagP5N18, eigenCrossFlagP5N19, eigenCrossFlagP5N20,
    eigenCrossFlagP5N21, eigenCrossFlagP5N22, eigenCrossFlagP5N23,
    eigenCrossFlagP5N24, eigenCrossFlagP5N25, eigenCrossFlagP5N26,
    eigenCrossFlagP5N27, eigenCrossFlagP5N28, eigenCrossFlagP5N29,
    eigenCrossFlagP5N30, eigenCrossFlagP5N31]

/-- At all `32` nodes of panel `5` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP5 : ∀ i < 32, eigenCrossAbsOk 5 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP5N0.2, eigenCrossP5N1.2, eigenCrossP5N2.2,
    eigenCrossP5N3.2, eigenCrossP5N4.2, eigenCrossP5N5.2,
    eigenCrossP5N6.2, eigenCrossP5N7.2, eigenCrossP5N8.2,
    eigenCrossP5N9.2, eigenCrossP5N10.2, eigenCrossP5N11.2,
    eigenCrossP5N12.2, eigenCrossP5N13.2, eigenCrossP5N14.2,
    eigenCrossP5N15.2, eigenCrossP5N16.2, eigenCrossP5N17.2,
    eigenCrossP5N18.2, eigenCrossP5N19.2, eigenCrossP5N20.2,
    eigenCrossP5N21.2, eigenCrossP5N22.2, eigenCrossP5N23.2,
    eigenCrossP5N24.2, eigenCrossP5N25.2, eigenCrossP5N26.2,
    eigenCrossP5N27.2, eigenCrossP5N28.2, eigenCrossP5N29.2,
    eigenCrossP5N30.2, eigenCrossP5N31.2]

/-- The pair rows of the `32` nodes of panel `5` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP5 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 5 0 : ℤ) * pairsWide 930 eigenCrossLitP5N0 +
      (gramNodeWeight 5 1 : ℤ) * pairsWide 930 eigenCrossLitP5N1 +
      (gramNodeWeight 5 2 : ℤ) * pairsWide 930 eigenCrossLitP5N2 +
      (gramNodeWeight 5 3 : ℤ) * pairsWide 930 eigenCrossLitP5N3 +
      (gramNodeWeight 5 4 : ℤ) * pairsWide 930 eigenCrossLitP5N4 +
      (gramNodeWeight 5 5 : ℤ) * pairsWide 930 eigenCrossLitP5N5 +
      (gramNodeWeight 5 6 : ℤ) * pairsWide 930 eigenCrossLitP5N6 +
      (gramNodeWeight 5 7 : ℤ) * pairsWide 930 eigenCrossLitP5N7 +
      (gramNodeWeight 5 8 : ℤ) * pairsWide 930 eigenCrossLitP5N8 +
      (gramNodeWeight 5 9 : ℤ) * pairsWide 930 eigenCrossLitP5N9 +
      (gramNodeWeight 5 10 : ℤ) * pairsWide 930 eigenCrossLitP5N10 +
      (gramNodeWeight 5 11 : ℤ) * pairsWide 930 eigenCrossLitP5N11 +
      (gramNodeWeight 5 12 : ℤ) * pairsWide 930 eigenCrossLitP5N12 +
      (gramNodeWeight 5 13 : ℤ) * pairsWide 930 eigenCrossLitP5N13 +
      (gramNodeWeight 5 14 : ℤ) * pairsWide 930 eigenCrossLitP5N14 +
      (gramNodeWeight 5 15 : ℤ) * pairsWide 930 eigenCrossLitP5N15 +
      (gramNodeWeight 5 16 : ℤ) * pairsWide 930 eigenCrossLitP5N16 +
      (gramNodeWeight 5 17 : ℤ) * pairsWide 930 eigenCrossLitP5N17 +
      (gramNodeWeight 5 18 : ℤ) * pairsWide 930 eigenCrossLitP5N18 +
      (gramNodeWeight 5 19 : ℤ) * pairsWide 930 eigenCrossLitP5N19 +
      (gramNodeWeight 5 20 : ℤ) * pairsWide 930 eigenCrossLitP5N20 +
      (gramNodeWeight 5 21 : ℤ) * pairsWide 930 eigenCrossLitP5N21 +
      (gramNodeWeight 5 22 : ℤ) * pairsWide 930 eigenCrossLitP5N22 +
      (gramNodeWeight 5 23 : ℤ) * pairsWide 930 eigenCrossLitP5N23 +
      (gramNodeWeight 5 24 : ℤ) * pairsWide 930 eigenCrossLitP5N24 +
      (gramNodeWeight 5 25 : ℤ) * pairsWide 930 eigenCrossLitP5N25 +
      (gramNodeWeight 5 26 : ℤ) * pairsWide 930 eigenCrossLitP5N26 +
      (gramNodeWeight 5 27 : ℤ) * pairsWide 930 eigenCrossLitP5N27 +
      (gramNodeWeight 5 28 : ℤ) * pairsWide 930 eigenCrossLitP5N28 +
      (gramNodeWeight 5 29 : ℤ) * pairsWide 930 eigenCrossLitP5N29 +
      (gramNodeWeight 5 30 : ℤ) * pairsWide 930 eigenCrossLitP5N30 +
      (gramNodeWeight 5 31 : ℤ) * pairsWide 930 eigenCrossLitP5N31 +
      zBias 256 930))

/-- The literal of panel `5` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP5 :
    (eigenCrossPanelLitP5 : ℤ) = eigenCrossPanelSum 5 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP5 : ℤ) =
      (gramNodeWeight 5 0 : ℤ) * pairsWide 930 eigenCrossLitP5N0 +
      (gramNodeWeight 5 1 : ℤ) * pairsWide 930 eigenCrossLitP5N1 +
      (gramNodeWeight 5 2 : ℤ) * pairsWide 930 eigenCrossLitP5N2 +
      (gramNodeWeight 5 3 : ℤ) * pairsWide 930 eigenCrossLitP5N3 +
      (gramNodeWeight 5 4 : ℤ) * pairsWide 930 eigenCrossLitP5N4 +
      (gramNodeWeight 5 5 : ℤ) * pairsWide 930 eigenCrossLitP5N5 +
      (gramNodeWeight 5 6 : ℤ) * pairsWide 930 eigenCrossLitP5N6 +
      (gramNodeWeight 5 7 : ℤ) * pairsWide 930 eigenCrossLitP5N7 +
      (gramNodeWeight 5 8 : ℤ) * pairsWide 930 eigenCrossLitP5N8 +
      (gramNodeWeight 5 9 : ℤ) * pairsWide 930 eigenCrossLitP5N9 +
      (gramNodeWeight 5 10 : ℤ) * pairsWide 930 eigenCrossLitP5N10 +
      (gramNodeWeight 5 11 : ℤ) * pairsWide 930 eigenCrossLitP5N11 +
      (gramNodeWeight 5 12 : ℤ) * pairsWide 930 eigenCrossLitP5N12 +
      (gramNodeWeight 5 13 : ℤ) * pairsWide 930 eigenCrossLitP5N13 +
      (gramNodeWeight 5 14 : ℤ) * pairsWide 930 eigenCrossLitP5N14 +
      (gramNodeWeight 5 15 : ℤ) * pairsWide 930 eigenCrossLitP5N15 +
      (gramNodeWeight 5 16 : ℤ) * pairsWide 930 eigenCrossLitP5N16 +
      (gramNodeWeight 5 17 : ℤ) * pairsWide 930 eigenCrossLitP5N17 +
      (gramNodeWeight 5 18 : ℤ) * pairsWide 930 eigenCrossLitP5N18 +
      (gramNodeWeight 5 19 : ℤ) * pairsWide 930 eigenCrossLitP5N19 +
      (gramNodeWeight 5 20 : ℤ) * pairsWide 930 eigenCrossLitP5N20 +
      (gramNodeWeight 5 21 : ℤ) * pairsWide 930 eigenCrossLitP5N21 +
      (gramNodeWeight 5 22 : ℤ) * pairsWide 930 eigenCrossLitP5N22 +
      (gramNodeWeight 5 23 : ℤ) * pairsWide 930 eigenCrossLitP5N23 +
      (gramNodeWeight 5 24 : ℤ) * pairsWide 930 eigenCrossLitP5N24 +
      (gramNodeWeight 5 25 : ℤ) * pairsWide 930 eigenCrossLitP5N25 +
      (gramNodeWeight 5 26 : ℤ) * pairsWide 930 eigenCrossLitP5N26 +
      (gramNodeWeight 5 27 : ℤ) * pairsWide 930 eigenCrossLitP5N27 +
      (gramNodeWeight 5 28 : ℤ) * pairsWide 930 eigenCrossLitP5N28 +
      (gramNodeWeight 5 29 : ℤ) * pairsWide 930 eigenCrossLitP5N29 +
      (gramNodeWeight 5 30 : ℤ) * pairsWide 930 eigenCrossLitP5N30 +
      (gramNodeWeight 5 31 : ℤ) * pairsWide 930 eigenCrossLitP5N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP5 : ℤ) =
          (gramNodeWeight 5 0 : ℤ) * pairsWide 930 eigenCrossLitP5N0 +
          (gramNodeWeight 5 1 : ℤ) * pairsWide 930 eigenCrossLitP5N1 +
          (gramNodeWeight 5 2 : ℤ) * pairsWide 930 eigenCrossLitP5N2 +
          (gramNodeWeight 5 3 : ℤ) * pairsWide 930 eigenCrossLitP5N3 +
          (gramNodeWeight 5 4 : ℤ) * pairsWide 930 eigenCrossLitP5N4 +
          (gramNodeWeight 5 5 : ℤ) * pairsWide 930 eigenCrossLitP5N5 +
          (gramNodeWeight 5 6 : ℤ) * pairsWide 930 eigenCrossLitP5N6 +
          (gramNodeWeight 5 7 : ℤ) * pairsWide 930 eigenCrossLitP5N7 +
          (gramNodeWeight 5 8 : ℤ) * pairsWide 930 eigenCrossLitP5N8 +
          (gramNodeWeight 5 9 : ℤ) * pairsWide 930 eigenCrossLitP5N9 +
          (gramNodeWeight 5 10 : ℤ) * pairsWide 930 eigenCrossLitP5N10 +
          (gramNodeWeight 5 11 : ℤ) * pairsWide 930 eigenCrossLitP5N11 +
          (gramNodeWeight 5 12 : ℤ) * pairsWide 930 eigenCrossLitP5N12 +
          (gramNodeWeight 5 13 : ℤ) * pairsWide 930 eigenCrossLitP5N13 +
          (gramNodeWeight 5 14 : ℤ) * pairsWide 930 eigenCrossLitP5N14 +
          (gramNodeWeight 5 15 : ℤ) * pairsWide 930 eigenCrossLitP5N15 +
          (gramNodeWeight 5 16 : ℤ) * pairsWide 930 eigenCrossLitP5N16 +
          (gramNodeWeight 5 17 : ℤ) * pairsWide 930 eigenCrossLitP5N17 +
          (gramNodeWeight 5 18 : ℤ) * pairsWide 930 eigenCrossLitP5N18 +
          (gramNodeWeight 5 19 : ℤ) * pairsWide 930 eigenCrossLitP5N19 +
          (gramNodeWeight 5 20 : ℤ) * pairsWide 930 eigenCrossLitP5N20 +
          (gramNodeWeight 5 21 : ℤ) * pairsWide 930 eigenCrossLitP5N21 +
          (gramNodeWeight 5 22 : ℤ) * pairsWide 930 eigenCrossLitP5N22 +
          (gramNodeWeight 5 23 : ℤ) * pairsWide 930 eigenCrossLitP5N23 +
          (gramNodeWeight 5 24 : ℤ) * pairsWide 930 eigenCrossLitP5N24 +
          (gramNodeWeight 5 25 : ℤ) * pairsWide 930 eigenCrossLitP5N25 +
          (gramNodeWeight 5 26 : ℤ) * pairsWide 930 eigenCrossLitP5N26 +
          (gramNodeWeight 5 27 : ℤ) * pairsWide 930 eigenCrossLitP5N27 +
          (gramNodeWeight 5 28 : ℤ) * pairsWide 930 eigenCrossLitP5N28 +
          (gramNodeWeight 5 29 : ℤ) * pairsWide 930 eigenCrossLitP5N29 +
          (gramNodeWeight 5 30 : ℤ) * pairsWide 930 eigenCrossLitP5N30 +
          (gramNodeWeight 5 31 : ℤ) * pairsWide 930 eigenCrossLitP5N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP5N0.1, eigenCrossP5N1.1, eigenCrossP5N2.1,
    eigenCrossP5N3.1, eigenCrossP5N4.1, eigenCrossP5N5.1,
    eigenCrossP5N6.1, eigenCrossP5N7.1, eigenCrossP5N8.1,
    eigenCrossP5N9.1, eigenCrossP5N10.1, eigenCrossP5N11.1,
    eigenCrossP5N12.1, eigenCrossP5N13.1, eigenCrossP5N14.1,
    eigenCrossP5N15.1, eigenCrossP5N16.1, eigenCrossP5N17.1,
    eigenCrossP5N18.1, eigenCrossP5N19.1, eigenCrossP5N20.1,
    eigenCrossP5N21.1, eigenCrossP5N22.1, eigenCrossP5N23.1,
    eigenCrossP5N24.1, eigenCrossP5N25.1, eigenCrossP5N26.1,
    eigenCrossP5N27.1, eigenCrossP5N28.1, eigenCrossP5N29.1,
    eigenCrossP5N30.1, eigenCrossP5N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
