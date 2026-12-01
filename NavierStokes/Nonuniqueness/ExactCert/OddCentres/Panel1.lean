/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P1A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P1B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P1A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P1B

/-!
# The kernel of the block of the eigenfunction on panel `1`

## Motivation

What do the `32` nodes of panel `1` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP1`, `eigenCrossAbsP1` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP1`, `eigenCrossPanelP1` (one example): the literal is `eigenCrossPanelSum 1`
  plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P1A.lean` and `P1B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `1` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP1 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 1 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP1N0, eigenCrossFlagP1N1, eigenCrossFlagP1N2,
    eigenCrossFlagP1N3, eigenCrossFlagP1N4, eigenCrossFlagP1N5,
    eigenCrossFlagP1N6, eigenCrossFlagP1N7, eigenCrossFlagP1N8,
    eigenCrossFlagP1N9, eigenCrossFlagP1N10, eigenCrossFlagP1N11,
    eigenCrossFlagP1N12, eigenCrossFlagP1N13, eigenCrossFlagP1N14,
    eigenCrossFlagP1N15, eigenCrossFlagP1N16, eigenCrossFlagP1N17,
    eigenCrossFlagP1N18, eigenCrossFlagP1N19, eigenCrossFlagP1N20,
    eigenCrossFlagP1N21, eigenCrossFlagP1N22, eigenCrossFlagP1N23,
    eigenCrossFlagP1N24, eigenCrossFlagP1N25, eigenCrossFlagP1N26,
    eigenCrossFlagP1N27, eigenCrossFlagP1N28, eigenCrossFlagP1N29,
    eigenCrossFlagP1N30, eigenCrossFlagP1N31]

/-- At all `32` nodes of panel `1` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP1 : ∀ i < 32, eigenCrossAbsOk 1 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP1N0.2, eigenCrossP1N1.2, eigenCrossP1N2.2,
    eigenCrossP1N3.2, eigenCrossP1N4.2, eigenCrossP1N5.2,
    eigenCrossP1N6.2, eigenCrossP1N7.2, eigenCrossP1N8.2,
    eigenCrossP1N9.2, eigenCrossP1N10.2, eigenCrossP1N11.2,
    eigenCrossP1N12.2, eigenCrossP1N13.2, eigenCrossP1N14.2,
    eigenCrossP1N15.2, eigenCrossP1N16.2, eigenCrossP1N17.2,
    eigenCrossP1N18.2, eigenCrossP1N19.2, eigenCrossP1N20.2,
    eigenCrossP1N21.2, eigenCrossP1N22.2, eigenCrossP1N23.2,
    eigenCrossP1N24.2, eigenCrossP1N25.2, eigenCrossP1N26.2,
    eigenCrossP1N27.2, eigenCrossP1N28.2, eigenCrossP1N29.2,
    eigenCrossP1N30.2, eigenCrossP1N31.2]

/-- The pair rows of the `32` nodes of panel `1` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP1 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 1 0 : ℤ) * pairsWide 930 eigenCrossLitP1N0 +
      (gramNodeWeight 1 1 : ℤ) * pairsWide 930 eigenCrossLitP1N1 +
      (gramNodeWeight 1 2 : ℤ) * pairsWide 930 eigenCrossLitP1N2 +
      (gramNodeWeight 1 3 : ℤ) * pairsWide 930 eigenCrossLitP1N3 +
      (gramNodeWeight 1 4 : ℤ) * pairsWide 930 eigenCrossLitP1N4 +
      (gramNodeWeight 1 5 : ℤ) * pairsWide 930 eigenCrossLitP1N5 +
      (gramNodeWeight 1 6 : ℤ) * pairsWide 930 eigenCrossLitP1N6 +
      (gramNodeWeight 1 7 : ℤ) * pairsWide 930 eigenCrossLitP1N7 +
      (gramNodeWeight 1 8 : ℤ) * pairsWide 930 eigenCrossLitP1N8 +
      (gramNodeWeight 1 9 : ℤ) * pairsWide 930 eigenCrossLitP1N9 +
      (gramNodeWeight 1 10 : ℤ) * pairsWide 930 eigenCrossLitP1N10 +
      (gramNodeWeight 1 11 : ℤ) * pairsWide 930 eigenCrossLitP1N11 +
      (gramNodeWeight 1 12 : ℤ) * pairsWide 930 eigenCrossLitP1N12 +
      (gramNodeWeight 1 13 : ℤ) * pairsWide 930 eigenCrossLitP1N13 +
      (gramNodeWeight 1 14 : ℤ) * pairsWide 930 eigenCrossLitP1N14 +
      (gramNodeWeight 1 15 : ℤ) * pairsWide 930 eigenCrossLitP1N15 +
      (gramNodeWeight 1 16 : ℤ) * pairsWide 930 eigenCrossLitP1N16 +
      (gramNodeWeight 1 17 : ℤ) * pairsWide 930 eigenCrossLitP1N17 +
      (gramNodeWeight 1 18 : ℤ) * pairsWide 930 eigenCrossLitP1N18 +
      (gramNodeWeight 1 19 : ℤ) * pairsWide 930 eigenCrossLitP1N19 +
      (gramNodeWeight 1 20 : ℤ) * pairsWide 930 eigenCrossLitP1N20 +
      (gramNodeWeight 1 21 : ℤ) * pairsWide 930 eigenCrossLitP1N21 +
      (gramNodeWeight 1 22 : ℤ) * pairsWide 930 eigenCrossLitP1N22 +
      (gramNodeWeight 1 23 : ℤ) * pairsWide 930 eigenCrossLitP1N23 +
      (gramNodeWeight 1 24 : ℤ) * pairsWide 930 eigenCrossLitP1N24 +
      (gramNodeWeight 1 25 : ℤ) * pairsWide 930 eigenCrossLitP1N25 +
      (gramNodeWeight 1 26 : ℤ) * pairsWide 930 eigenCrossLitP1N26 +
      (gramNodeWeight 1 27 : ℤ) * pairsWide 930 eigenCrossLitP1N27 +
      (gramNodeWeight 1 28 : ℤ) * pairsWide 930 eigenCrossLitP1N28 +
      (gramNodeWeight 1 29 : ℤ) * pairsWide 930 eigenCrossLitP1N29 +
      (gramNodeWeight 1 30 : ℤ) * pairsWide 930 eigenCrossLitP1N30 +
      (gramNodeWeight 1 31 : ℤ) * pairsWide 930 eigenCrossLitP1N31 +
      zBias 256 930))

/-- The literal of panel `1` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP1 :
    (eigenCrossPanelLitP1 : ℤ) = eigenCrossPanelSum 1 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP1 : ℤ) =
      (gramNodeWeight 1 0 : ℤ) * pairsWide 930 eigenCrossLitP1N0 +
      (gramNodeWeight 1 1 : ℤ) * pairsWide 930 eigenCrossLitP1N1 +
      (gramNodeWeight 1 2 : ℤ) * pairsWide 930 eigenCrossLitP1N2 +
      (gramNodeWeight 1 3 : ℤ) * pairsWide 930 eigenCrossLitP1N3 +
      (gramNodeWeight 1 4 : ℤ) * pairsWide 930 eigenCrossLitP1N4 +
      (gramNodeWeight 1 5 : ℤ) * pairsWide 930 eigenCrossLitP1N5 +
      (gramNodeWeight 1 6 : ℤ) * pairsWide 930 eigenCrossLitP1N6 +
      (gramNodeWeight 1 7 : ℤ) * pairsWide 930 eigenCrossLitP1N7 +
      (gramNodeWeight 1 8 : ℤ) * pairsWide 930 eigenCrossLitP1N8 +
      (gramNodeWeight 1 9 : ℤ) * pairsWide 930 eigenCrossLitP1N9 +
      (gramNodeWeight 1 10 : ℤ) * pairsWide 930 eigenCrossLitP1N10 +
      (gramNodeWeight 1 11 : ℤ) * pairsWide 930 eigenCrossLitP1N11 +
      (gramNodeWeight 1 12 : ℤ) * pairsWide 930 eigenCrossLitP1N12 +
      (gramNodeWeight 1 13 : ℤ) * pairsWide 930 eigenCrossLitP1N13 +
      (gramNodeWeight 1 14 : ℤ) * pairsWide 930 eigenCrossLitP1N14 +
      (gramNodeWeight 1 15 : ℤ) * pairsWide 930 eigenCrossLitP1N15 +
      (gramNodeWeight 1 16 : ℤ) * pairsWide 930 eigenCrossLitP1N16 +
      (gramNodeWeight 1 17 : ℤ) * pairsWide 930 eigenCrossLitP1N17 +
      (gramNodeWeight 1 18 : ℤ) * pairsWide 930 eigenCrossLitP1N18 +
      (gramNodeWeight 1 19 : ℤ) * pairsWide 930 eigenCrossLitP1N19 +
      (gramNodeWeight 1 20 : ℤ) * pairsWide 930 eigenCrossLitP1N20 +
      (gramNodeWeight 1 21 : ℤ) * pairsWide 930 eigenCrossLitP1N21 +
      (gramNodeWeight 1 22 : ℤ) * pairsWide 930 eigenCrossLitP1N22 +
      (gramNodeWeight 1 23 : ℤ) * pairsWide 930 eigenCrossLitP1N23 +
      (gramNodeWeight 1 24 : ℤ) * pairsWide 930 eigenCrossLitP1N24 +
      (gramNodeWeight 1 25 : ℤ) * pairsWide 930 eigenCrossLitP1N25 +
      (gramNodeWeight 1 26 : ℤ) * pairsWide 930 eigenCrossLitP1N26 +
      (gramNodeWeight 1 27 : ℤ) * pairsWide 930 eigenCrossLitP1N27 +
      (gramNodeWeight 1 28 : ℤ) * pairsWide 930 eigenCrossLitP1N28 +
      (gramNodeWeight 1 29 : ℤ) * pairsWide 930 eigenCrossLitP1N29 +
      (gramNodeWeight 1 30 : ℤ) * pairsWide 930 eigenCrossLitP1N30 +
      (gramNodeWeight 1 31 : ℤ) * pairsWide 930 eigenCrossLitP1N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP1 : ℤ) =
          (gramNodeWeight 1 0 : ℤ) * pairsWide 930 eigenCrossLitP1N0 +
          (gramNodeWeight 1 1 : ℤ) * pairsWide 930 eigenCrossLitP1N1 +
          (gramNodeWeight 1 2 : ℤ) * pairsWide 930 eigenCrossLitP1N2 +
          (gramNodeWeight 1 3 : ℤ) * pairsWide 930 eigenCrossLitP1N3 +
          (gramNodeWeight 1 4 : ℤ) * pairsWide 930 eigenCrossLitP1N4 +
          (gramNodeWeight 1 5 : ℤ) * pairsWide 930 eigenCrossLitP1N5 +
          (gramNodeWeight 1 6 : ℤ) * pairsWide 930 eigenCrossLitP1N6 +
          (gramNodeWeight 1 7 : ℤ) * pairsWide 930 eigenCrossLitP1N7 +
          (gramNodeWeight 1 8 : ℤ) * pairsWide 930 eigenCrossLitP1N8 +
          (gramNodeWeight 1 9 : ℤ) * pairsWide 930 eigenCrossLitP1N9 +
          (gramNodeWeight 1 10 : ℤ) * pairsWide 930 eigenCrossLitP1N10 +
          (gramNodeWeight 1 11 : ℤ) * pairsWide 930 eigenCrossLitP1N11 +
          (gramNodeWeight 1 12 : ℤ) * pairsWide 930 eigenCrossLitP1N12 +
          (gramNodeWeight 1 13 : ℤ) * pairsWide 930 eigenCrossLitP1N13 +
          (gramNodeWeight 1 14 : ℤ) * pairsWide 930 eigenCrossLitP1N14 +
          (gramNodeWeight 1 15 : ℤ) * pairsWide 930 eigenCrossLitP1N15 +
          (gramNodeWeight 1 16 : ℤ) * pairsWide 930 eigenCrossLitP1N16 +
          (gramNodeWeight 1 17 : ℤ) * pairsWide 930 eigenCrossLitP1N17 +
          (gramNodeWeight 1 18 : ℤ) * pairsWide 930 eigenCrossLitP1N18 +
          (gramNodeWeight 1 19 : ℤ) * pairsWide 930 eigenCrossLitP1N19 +
          (gramNodeWeight 1 20 : ℤ) * pairsWide 930 eigenCrossLitP1N20 +
          (gramNodeWeight 1 21 : ℤ) * pairsWide 930 eigenCrossLitP1N21 +
          (gramNodeWeight 1 22 : ℤ) * pairsWide 930 eigenCrossLitP1N22 +
          (gramNodeWeight 1 23 : ℤ) * pairsWide 930 eigenCrossLitP1N23 +
          (gramNodeWeight 1 24 : ℤ) * pairsWide 930 eigenCrossLitP1N24 +
          (gramNodeWeight 1 25 : ℤ) * pairsWide 930 eigenCrossLitP1N25 +
          (gramNodeWeight 1 26 : ℤ) * pairsWide 930 eigenCrossLitP1N26 +
          (gramNodeWeight 1 27 : ℤ) * pairsWide 930 eigenCrossLitP1N27 +
          (gramNodeWeight 1 28 : ℤ) * pairsWide 930 eigenCrossLitP1N28 +
          (gramNodeWeight 1 29 : ℤ) * pairsWide 930 eigenCrossLitP1N29 +
          (gramNodeWeight 1 30 : ℤ) * pairsWide 930 eigenCrossLitP1N30 +
          (gramNodeWeight 1 31 : ℤ) * pairsWide 930 eigenCrossLitP1N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP1N0.1, eigenCrossP1N1.1, eigenCrossP1N2.1,
    eigenCrossP1N3.1, eigenCrossP1N4.1, eigenCrossP1N5.1,
    eigenCrossP1N6.1, eigenCrossP1N7.1, eigenCrossP1N8.1,
    eigenCrossP1N9.1, eigenCrossP1N10.1, eigenCrossP1N11.1,
    eigenCrossP1N12.1, eigenCrossP1N13.1, eigenCrossP1N14.1,
    eigenCrossP1N15.1, eigenCrossP1N16.1, eigenCrossP1N17.1,
    eigenCrossP1N18.1, eigenCrossP1N19.1, eigenCrossP1N20.1,
    eigenCrossP1N21.1, eigenCrossP1N22.1, eigenCrossP1N23.1,
    eigenCrossP1N24.1, eigenCrossP1N25.1, eigenCrossP1N26.1,
    eigenCrossP1N27.1, eigenCrossP1N28.1, eigenCrossP1N29.1,
    eigenCrossP1N30.1, eigenCrossP1N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
