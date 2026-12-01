/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P3A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P3B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P3A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P3B

/-!
# The kernel of the block of the eigenfunction on panel `3`

## Motivation

What do the `32` nodes of panel `3` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP3`, `eigenCrossAbsP3` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP3`, `eigenCrossPanelP3` (one example): the literal is `eigenCrossPanelSum 3`
  plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P3A.lean` and `P3B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `3` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP3 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 3 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP3N0, eigenCrossFlagP3N1, eigenCrossFlagP3N2,
    eigenCrossFlagP3N3, eigenCrossFlagP3N4, eigenCrossFlagP3N5,
    eigenCrossFlagP3N6, eigenCrossFlagP3N7, eigenCrossFlagP3N8,
    eigenCrossFlagP3N9, eigenCrossFlagP3N10, eigenCrossFlagP3N11,
    eigenCrossFlagP3N12, eigenCrossFlagP3N13, eigenCrossFlagP3N14,
    eigenCrossFlagP3N15, eigenCrossFlagP3N16, eigenCrossFlagP3N17,
    eigenCrossFlagP3N18, eigenCrossFlagP3N19, eigenCrossFlagP3N20,
    eigenCrossFlagP3N21, eigenCrossFlagP3N22, eigenCrossFlagP3N23,
    eigenCrossFlagP3N24, eigenCrossFlagP3N25, eigenCrossFlagP3N26,
    eigenCrossFlagP3N27, eigenCrossFlagP3N28, eigenCrossFlagP3N29,
    eigenCrossFlagP3N30, eigenCrossFlagP3N31]

/-- At all `32` nodes of panel `3` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP3 : ∀ i < 32, eigenCrossAbsOk 3 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP3N0.2, eigenCrossP3N1.2, eigenCrossP3N2.2,
    eigenCrossP3N3.2, eigenCrossP3N4.2, eigenCrossP3N5.2,
    eigenCrossP3N6.2, eigenCrossP3N7.2, eigenCrossP3N8.2,
    eigenCrossP3N9.2, eigenCrossP3N10.2, eigenCrossP3N11.2,
    eigenCrossP3N12.2, eigenCrossP3N13.2, eigenCrossP3N14.2,
    eigenCrossP3N15.2, eigenCrossP3N16.2, eigenCrossP3N17.2,
    eigenCrossP3N18.2, eigenCrossP3N19.2, eigenCrossP3N20.2,
    eigenCrossP3N21.2, eigenCrossP3N22.2, eigenCrossP3N23.2,
    eigenCrossP3N24.2, eigenCrossP3N25.2, eigenCrossP3N26.2,
    eigenCrossP3N27.2, eigenCrossP3N28.2, eigenCrossP3N29.2,
    eigenCrossP3N30.2, eigenCrossP3N31.2]

/-- The pair rows of the `32` nodes of panel `3` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP3 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 3 0 : ℤ) * pairsWide 930 eigenCrossLitP3N0 +
      (gramNodeWeight 3 1 : ℤ) * pairsWide 930 eigenCrossLitP3N1 +
      (gramNodeWeight 3 2 : ℤ) * pairsWide 930 eigenCrossLitP3N2 +
      (gramNodeWeight 3 3 : ℤ) * pairsWide 930 eigenCrossLitP3N3 +
      (gramNodeWeight 3 4 : ℤ) * pairsWide 930 eigenCrossLitP3N4 +
      (gramNodeWeight 3 5 : ℤ) * pairsWide 930 eigenCrossLitP3N5 +
      (gramNodeWeight 3 6 : ℤ) * pairsWide 930 eigenCrossLitP3N6 +
      (gramNodeWeight 3 7 : ℤ) * pairsWide 930 eigenCrossLitP3N7 +
      (gramNodeWeight 3 8 : ℤ) * pairsWide 930 eigenCrossLitP3N8 +
      (gramNodeWeight 3 9 : ℤ) * pairsWide 930 eigenCrossLitP3N9 +
      (gramNodeWeight 3 10 : ℤ) * pairsWide 930 eigenCrossLitP3N10 +
      (gramNodeWeight 3 11 : ℤ) * pairsWide 930 eigenCrossLitP3N11 +
      (gramNodeWeight 3 12 : ℤ) * pairsWide 930 eigenCrossLitP3N12 +
      (gramNodeWeight 3 13 : ℤ) * pairsWide 930 eigenCrossLitP3N13 +
      (gramNodeWeight 3 14 : ℤ) * pairsWide 930 eigenCrossLitP3N14 +
      (gramNodeWeight 3 15 : ℤ) * pairsWide 930 eigenCrossLitP3N15 +
      (gramNodeWeight 3 16 : ℤ) * pairsWide 930 eigenCrossLitP3N16 +
      (gramNodeWeight 3 17 : ℤ) * pairsWide 930 eigenCrossLitP3N17 +
      (gramNodeWeight 3 18 : ℤ) * pairsWide 930 eigenCrossLitP3N18 +
      (gramNodeWeight 3 19 : ℤ) * pairsWide 930 eigenCrossLitP3N19 +
      (gramNodeWeight 3 20 : ℤ) * pairsWide 930 eigenCrossLitP3N20 +
      (gramNodeWeight 3 21 : ℤ) * pairsWide 930 eigenCrossLitP3N21 +
      (gramNodeWeight 3 22 : ℤ) * pairsWide 930 eigenCrossLitP3N22 +
      (gramNodeWeight 3 23 : ℤ) * pairsWide 930 eigenCrossLitP3N23 +
      (gramNodeWeight 3 24 : ℤ) * pairsWide 930 eigenCrossLitP3N24 +
      (gramNodeWeight 3 25 : ℤ) * pairsWide 930 eigenCrossLitP3N25 +
      (gramNodeWeight 3 26 : ℤ) * pairsWide 930 eigenCrossLitP3N26 +
      (gramNodeWeight 3 27 : ℤ) * pairsWide 930 eigenCrossLitP3N27 +
      (gramNodeWeight 3 28 : ℤ) * pairsWide 930 eigenCrossLitP3N28 +
      (gramNodeWeight 3 29 : ℤ) * pairsWide 930 eigenCrossLitP3N29 +
      (gramNodeWeight 3 30 : ℤ) * pairsWide 930 eigenCrossLitP3N30 +
      (gramNodeWeight 3 31 : ℤ) * pairsWide 930 eigenCrossLitP3N31 +
      zBias 256 930))

/-- The literal of panel `3` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP3 :
    (eigenCrossPanelLitP3 : ℤ) = eigenCrossPanelSum 3 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP3 : ℤ) =
      (gramNodeWeight 3 0 : ℤ) * pairsWide 930 eigenCrossLitP3N0 +
      (gramNodeWeight 3 1 : ℤ) * pairsWide 930 eigenCrossLitP3N1 +
      (gramNodeWeight 3 2 : ℤ) * pairsWide 930 eigenCrossLitP3N2 +
      (gramNodeWeight 3 3 : ℤ) * pairsWide 930 eigenCrossLitP3N3 +
      (gramNodeWeight 3 4 : ℤ) * pairsWide 930 eigenCrossLitP3N4 +
      (gramNodeWeight 3 5 : ℤ) * pairsWide 930 eigenCrossLitP3N5 +
      (gramNodeWeight 3 6 : ℤ) * pairsWide 930 eigenCrossLitP3N6 +
      (gramNodeWeight 3 7 : ℤ) * pairsWide 930 eigenCrossLitP3N7 +
      (gramNodeWeight 3 8 : ℤ) * pairsWide 930 eigenCrossLitP3N8 +
      (gramNodeWeight 3 9 : ℤ) * pairsWide 930 eigenCrossLitP3N9 +
      (gramNodeWeight 3 10 : ℤ) * pairsWide 930 eigenCrossLitP3N10 +
      (gramNodeWeight 3 11 : ℤ) * pairsWide 930 eigenCrossLitP3N11 +
      (gramNodeWeight 3 12 : ℤ) * pairsWide 930 eigenCrossLitP3N12 +
      (gramNodeWeight 3 13 : ℤ) * pairsWide 930 eigenCrossLitP3N13 +
      (gramNodeWeight 3 14 : ℤ) * pairsWide 930 eigenCrossLitP3N14 +
      (gramNodeWeight 3 15 : ℤ) * pairsWide 930 eigenCrossLitP3N15 +
      (gramNodeWeight 3 16 : ℤ) * pairsWide 930 eigenCrossLitP3N16 +
      (gramNodeWeight 3 17 : ℤ) * pairsWide 930 eigenCrossLitP3N17 +
      (gramNodeWeight 3 18 : ℤ) * pairsWide 930 eigenCrossLitP3N18 +
      (gramNodeWeight 3 19 : ℤ) * pairsWide 930 eigenCrossLitP3N19 +
      (gramNodeWeight 3 20 : ℤ) * pairsWide 930 eigenCrossLitP3N20 +
      (gramNodeWeight 3 21 : ℤ) * pairsWide 930 eigenCrossLitP3N21 +
      (gramNodeWeight 3 22 : ℤ) * pairsWide 930 eigenCrossLitP3N22 +
      (gramNodeWeight 3 23 : ℤ) * pairsWide 930 eigenCrossLitP3N23 +
      (gramNodeWeight 3 24 : ℤ) * pairsWide 930 eigenCrossLitP3N24 +
      (gramNodeWeight 3 25 : ℤ) * pairsWide 930 eigenCrossLitP3N25 +
      (gramNodeWeight 3 26 : ℤ) * pairsWide 930 eigenCrossLitP3N26 +
      (gramNodeWeight 3 27 : ℤ) * pairsWide 930 eigenCrossLitP3N27 +
      (gramNodeWeight 3 28 : ℤ) * pairsWide 930 eigenCrossLitP3N28 +
      (gramNodeWeight 3 29 : ℤ) * pairsWide 930 eigenCrossLitP3N29 +
      (gramNodeWeight 3 30 : ℤ) * pairsWide 930 eigenCrossLitP3N30 +
      (gramNodeWeight 3 31 : ℤ) * pairsWide 930 eigenCrossLitP3N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP3 : ℤ) =
          (gramNodeWeight 3 0 : ℤ) * pairsWide 930 eigenCrossLitP3N0 +
          (gramNodeWeight 3 1 : ℤ) * pairsWide 930 eigenCrossLitP3N1 +
          (gramNodeWeight 3 2 : ℤ) * pairsWide 930 eigenCrossLitP3N2 +
          (gramNodeWeight 3 3 : ℤ) * pairsWide 930 eigenCrossLitP3N3 +
          (gramNodeWeight 3 4 : ℤ) * pairsWide 930 eigenCrossLitP3N4 +
          (gramNodeWeight 3 5 : ℤ) * pairsWide 930 eigenCrossLitP3N5 +
          (gramNodeWeight 3 6 : ℤ) * pairsWide 930 eigenCrossLitP3N6 +
          (gramNodeWeight 3 7 : ℤ) * pairsWide 930 eigenCrossLitP3N7 +
          (gramNodeWeight 3 8 : ℤ) * pairsWide 930 eigenCrossLitP3N8 +
          (gramNodeWeight 3 9 : ℤ) * pairsWide 930 eigenCrossLitP3N9 +
          (gramNodeWeight 3 10 : ℤ) * pairsWide 930 eigenCrossLitP3N10 +
          (gramNodeWeight 3 11 : ℤ) * pairsWide 930 eigenCrossLitP3N11 +
          (gramNodeWeight 3 12 : ℤ) * pairsWide 930 eigenCrossLitP3N12 +
          (gramNodeWeight 3 13 : ℤ) * pairsWide 930 eigenCrossLitP3N13 +
          (gramNodeWeight 3 14 : ℤ) * pairsWide 930 eigenCrossLitP3N14 +
          (gramNodeWeight 3 15 : ℤ) * pairsWide 930 eigenCrossLitP3N15 +
          (gramNodeWeight 3 16 : ℤ) * pairsWide 930 eigenCrossLitP3N16 +
          (gramNodeWeight 3 17 : ℤ) * pairsWide 930 eigenCrossLitP3N17 +
          (gramNodeWeight 3 18 : ℤ) * pairsWide 930 eigenCrossLitP3N18 +
          (gramNodeWeight 3 19 : ℤ) * pairsWide 930 eigenCrossLitP3N19 +
          (gramNodeWeight 3 20 : ℤ) * pairsWide 930 eigenCrossLitP3N20 +
          (gramNodeWeight 3 21 : ℤ) * pairsWide 930 eigenCrossLitP3N21 +
          (gramNodeWeight 3 22 : ℤ) * pairsWide 930 eigenCrossLitP3N22 +
          (gramNodeWeight 3 23 : ℤ) * pairsWide 930 eigenCrossLitP3N23 +
          (gramNodeWeight 3 24 : ℤ) * pairsWide 930 eigenCrossLitP3N24 +
          (gramNodeWeight 3 25 : ℤ) * pairsWide 930 eigenCrossLitP3N25 +
          (gramNodeWeight 3 26 : ℤ) * pairsWide 930 eigenCrossLitP3N26 +
          (gramNodeWeight 3 27 : ℤ) * pairsWide 930 eigenCrossLitP3N27 +
          (gramNodeWeight 3 28 : ℤ) * pairsWide 930 eigenCrossLitP3N28 +
          (gramNodeWeight 3 29 : ℤ) * pairsWide 930 eigenCrossLitP3N29 +
          (gramNodeWeight 3 30 : ℤ) * pairsWide 930 eigenCrossLitP3N30 +
          (gramNodeWeight 3 31 : ℤ) * pairsWide 930 eigenCrossLitP3N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP3N0.1, eigenCrossP3N1.1, eigenCrossP3N2.1,
    eigenCrossP3N3.1, eigenCrossP3N4.1, eigenCrossP3N5.1,
    eigenCrossP3N6.1, eigenCrossP3N7.1, eigenCrossP3N8.1,
    eigenCrossP3N9.1, eigenCrossP3N10.1, eigenCrossP3N11.1,
    eigenCrossP3N12.1, eigenCrossP3N13.1, eigenCrossP3N14.1,
    eigenCrossP3N15.1, eigenCrossP3N16.1, eigenCrossP3N17.1,
    eigenCrossP3N18.1, eigenCrossP3N19.1, eigenCrossP3N20.1,
    eigenCrossP3N21.1, eigenCrossP3N22.1, eigenCrossP3N23.1,
    eigenCrossP3N24.1, eigenCrossP3N25.1, eigenCrossP3N26.1,
    eigenCrossP3N27.1, eigenCrossP3N28.1, eigenCrossP3N29.1,
    eigenCrossP3N30.1, eigenCrossP3N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
