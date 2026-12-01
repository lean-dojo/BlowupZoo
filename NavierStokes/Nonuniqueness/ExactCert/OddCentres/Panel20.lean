/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P20A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P20B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P20A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P20B

/-!
# The kernel of the block of the eigenfunction on panel `20`

## Motivation

What do the `32` nodes of panel `20` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP20`, `eigenCrossAbsP20` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP20`, `eigenCrossPanelP20` (one example): the literal is
  `eigenCrossPanelSum 20` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P20A.lean` and `P20B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `20` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP20 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 20 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP20N0, eigenCrossFlagP20N1, eigenCrossFlagP20N2,
    eigenCrossFlagP20N3, eigenCrossFlagP20N4, eigenCrossFlagP20N5,
    eigenCrossFlagP20N6, eigenCrossFlagP20N7, eigenCrossFlagP20N8,
    eigenCrossFlagP20N9, eigenCrossFlagP20N10, eigenCrossFlagP20N11,
    eigenCrossFlagP20N12, eigenCrossFlagP20N13, eigenCrossFlagP20N14,
    eigenCrossFlagP20N15, eigenCrossFlagP20N16, eigenCrossFlagP20N17,
    eigenCrossFlagP20N18, eigenCrossFlagP20N19, eigenCrossFlagP20N20,
    eigenCrossFlagP20N21, eigenCrossFlagP20N22, eigenCrossFlagP20N23,
    eigenCrossFlagP20N24, eigenCrossFlagP20N25, eigenCrossFlagP20N26,
    eigenCrossFlagP20N27, eigenCrossFlagP20N28, eigenCrossFlagP20N29,
    eigenCrossFlagP20N30, eigenCrossFlagP20N31]

/-- At all `32` nodes of panel `20` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP20 : ∀ i < 32, eigenCrossAbsOk 20 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP20N0.2, eigenCrossP20N1.2, eigenCrossP20N2.2,
    eigenCrossP20N3.2, eigenCrossP20N4.2, eigenCrossP20N5.2,
    eigenCrossP20N6.2, eigenCrossP20N7.2, eigenCrossP20N8.2,
    eigenCrossP20N9.2, eigenCrossP20N10.2, eigenCrossP20N11.2,
    eigenCrossP20N12.2, eigenCrossP20N13.2, eigenCrossP20N14.2,
    eigenCrossP20N15.2, eigenCrossP20N16.2, eigenCrossP20N17.2,
    eigenCrossP20N18.2, eigenCrossP20N19.2, eigenCrossP20N20.2,
    eigenCrossP20N21.2, eigenCrossP20N22.2, eigenCrossP20N23.2,
    eigenCrossP20N24.2, eigenCrossP20N25.2, eigenCrossP20N26.2,
    eigenCrossP20N27.2, eigenCrossP20N28.2, eigenCrossP20N29.2,
    eigenCrossP20N30.2, eigenCrossP20N31.2]

/-- The pair rows of the `32` nodes of panel `20` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP20 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 20 0 : ℤ) * pairsWide 930 eigenCrossLitP20N0 +
      (gramNodeWeight 20 1 : ℤ) * pairsWide 930 eigenCrossLitP20N1 +
      (gramNodeWeight 20 2 : ℤ) * pairsWide 930 eigenCrossLitP20N2 +
      (gramNodeWeight 20 3 : ℤ) * pairsWide 930 eigenCrossLitP20N3 +
      (gramNodeWeight 20 4 : ℤ) * pairsWide 930 eigenCrossLitP20N4 +
      (gramNodeWeight 20 5 : ℤ) * pairsWide 930 eigenCrossLitP20N5 +
      (gramNodeWeight 20 6 : ℤ) * pairsWide 930 eigenCrossLitP20N6 +
      (gramNodeWeight 20 7 : ℤ) * pairsWide 930 eigenCrossLitP20N7 +
      (gramNodeWeight 20 8 : ℤ) * pairsWide 930 eigenCrossLitP20N8 +
      (gramNodeWeight 20 9 : ℤ) * pairsWide 930 eigenCrossLitP20N9 +
      (gramNodeWeight 20 10 : ℤ) * pairsWide 930 eigenCrossLitP20N10 +
      (gramNodeWeight 20 11 : ℤ) * pairsWide 930 eigenCrossLitP20N11 +
      (gramNodeWeight 20 12 : ℤ) * pairsWide 930 eigenCrossLitP20N12 +
      (gramNodeWeight 20 13 : ℤ) * pairsWide 930 eigenCrossLitP20N13 +
      (gramNodeWeight 20 14 : ℤ) * pairsWide 930 eigenCrossLitP20N14 +
      (gramNodeWeight 20 15 : ℤ) * pairsWide 930 eigenCrossLitP20N15 +
      (gramNodeWeight 20 16 : ℤ) * pairsWide 930 eigenCrossLitP20N16 +
      (gramNodeWeight 20 17 : ℤ) * pairsWide 930 eigenCrossLitP20N17 +
      (gramNodeWeight 20 18 : ℤ) * pairsWide 930 eigenCrossLitP20N18 +
      (gramNodeWeight 20 19 : ℤ) * pairsWide 930 eigenCrossLitP20N19 +
      (gramNodeWeight 20 20 : ℤ) * pairsWide 930 eigenCrossLitP20N20 +
      (gramNodeWeight 20 21 : ℤ) * pairsWide 930 eigenCrossLitP20N21 +
      (gramNodeWeight 20 22 : ℤ) * pairsWide 930 eigenCrossLitP20N22 +
      (gramNodeWeight 20 23 : ℤ) * pairsWide 930 eigenCrossLitP20N23 +
      (gramNodeWeight 20 24 : ℤ) * pairsWide 930 eigenCrossLitP20N24 +
      (gramNodeWeight 20 25 : ℤ) * pairsWide 930 eigenCrossLitP20N25 +
      (gramNodeWeight 20 26 : ℤ) * pairsWide 930 eigenCrossLitP20N26 +
      (gramNodeWeight 20 27 : ℤ) * pairsWide 930 eigenCrossLitP20N27 +
      (gramNodeWeight 20 28 : ℤ) * pairsWide 930 eigenCrossLitP20N28 +
      (gramNodeWeight 20 29 : ℤ) * pairsWide 930 eigenCrossLitP20N29 +
      (gramNodeWeight 20 30 : ℤ) * pairsWide 930 eigenCrossLitP20N30 +
      (gramNodeWeight 20 31 : ℤ) * pairsWide 930 eigenCrossLitP20N31 +
      zBias 256 930))

/-- The literal of panel `20` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP20 :
    (eigenCrossPanelLitP20 : ℤ) = eigenCrossPanelSum 20 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP20 : ℤ) =
      (gramNodeWeight 20 0 : ℤ) * pairsWide 930 eigenCrossLitP20N0 +
      (gramNodeWeight 20 1 : ℤ) * pairsWide 930 eigenCrossLitP20N1 +
      (gramNodeWeight 20 2 : ℤ) * pairsWide 930 eigenCrossLitP20N2 +
      (gramNodeWeight 20 3 : ℤ) * pairsWide 930 eigenCrossLitP20N3 +
      (gramNodeWeight 20 4 : ℤ) * pairsWide 930 eigenCrossLitP20N4 +
      (gramNodeWeight 20 5 : ℤ) * pairsWide 930 eigenCrossLitP20N5 +
      (gramNodeWeight 20 6 : ℤ) * pairsWide 930 eigenCrossLitP20N6 +
      (gramNodeWeight 20 7 : ℤ) * pairsWide 930 eigenCrossLitP20N7 +
      (gramNodeWeight 20 8 : ℤ) * pairsWide 930 eigenCrossLitP20N8 +
      (gramNodeWeight 20 9 : ℤ) * pairsWide 930 eigenCrossLitP20N9 +
      (gramNodeWeight 20 10 : ℤ) * pairsWide 930 eigenCrossLitP20N10 +
      (gramNodeWeight 20 11 : ℤ) * pairsWide 930 eigenCrossLitP20N11 +
      (gramNodeWeight 20 12 : ℤ) * pairsWide 930 eigenCrossLitP20N12 +
      (gramNodeWeight 20 13 : ℤ) * pairsWide 930 eigenCrossLitP20N13 +
      (gramNodeWeight 20 14 : ℤ) * pairsWide 930 eigenCrossLitP20N14 +
      (gramNodeWeight 20 15 : ℤ) * pairsWide 930 eigenCrossLitP20N15 +
      (gramNodeWeight 20 16 : ℤ) * pairsWide 930 eigenCrossLitP20N16 +
      (gramNodeWeight 20 17 : ℤ) * pairsWide 930 eigenCrossLitP20N17 +
      (gramNodeWeight 20 18 : ℤ) * pairsWide 930 eigenCrossLitP20N18 +
      (gramNodeWeight 20 19 : ℤ) * pairsWide 930 eigenCrossLitP20N19 +
      (gramNodeWeight 20 20 : ℤ) * pairsWide 930 eigenCrossLitP20N20 +
      (gramNodeWeight 20 21 : ℤ) * pairsWide 930 eigenCrossLitP20N21 +
      (gramNodeWeight 20 22 : ℤ) * pairsWide 930 eigenCrossLitP20N22 +
      (gramNodeWeight 20 23 : ℤ) * pairsWide 930 eigenCrossLitP20N23 +
      (gramNodeWeight 20 24 : ℤ) * pairsWide 930 eigenCrossLitP20N24 +
      (gramNodeWeight 20 25 : ℤ) * pairsWide 930 eigenCrossLitP20N25 +
      (gramNodeWeight 20 26 : ℤ) * pairsWide 930 eigenCrossLitP20N26 +
      (gramNodeWeight 20 27 : ℤ) * pairsWide 930 eigenCrossLitP20N27 +
      (gramNodeWeight 20 28 : ℤ) * pairsWide 930 eigenCrossLitP20N28 +
      (gramNodeWeight 20 29 : ℤ) * pairsWide 930 eigenCrossLitP20N29 +
      (gramNodeWeight 20 30 : ℤ) * pairsWide 930 eigenCrossLitP20N30 +
      (gramNodeWeight 20 31 : ℤ) * pairsWide 930 eigenCrossLitP20N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP20 : ℤ) =
          (gramNodeWeight 20 0 : ℤ) * pairsWide 930 eigenCrossLitP20N0 +
          (gramNodeWeight 20 1 : ℤ) * pairsWide 930 eigenCrossLitP20N1 +
          (gramNodeWeight 20 2 : ℤ) * pairsWide 930 eigenCrossLitP20N2 +
          (gramNodeWeight 20 3 : ℤ) * pairsWide 930 eigenCrossLitP20N3 +
          (gramNodeWeight 20 4 : ℤ) * pairsWide 930 eigenCrossLitP20N4 +
          (gramNodeWeight 20 5 : ℤ) * pairsWide 930 eigenCrossLitP20N5 +
          (gramNodeWeight 20 6 : ℤ) * pairsWide 930 eigenCrossLitP20N6 +
          (gramNodeWeight 20 7 : ℤ) * pairsWide 930 eigenCrossLitP20N7 +
          (gramNodeWeight 20 8 : ℤ) * pairsWide 930 eigenCrossLitP20N8 +
          (gramNodeWeight 20 9 : ℤ) * pairsWide 930 eigenCrossLitP20N9 +
          (gramNodeWeight 20 10 : ℤ) * pairsWide 930 eigenCrossLitP20N10 +
          (gramNodeWeight 20 11 : ℤ) * pairsWide 930 eigenCrossLitP20N11 +
          (gramNodeWeight 20 12 : ℤ) * pairsWide 930 eigenCrossLitP20N12 +
          (gramNodeWeight 20 13 : ℤ) * pairsWide 930 eigenCrossLitP20N13 +
          (gramNodeWeight 20 14 : ℤ) * pairsWide 930 eigenCrossLitP20N14 +
          (gramNodeWeight 20 15 : ℤ) * pairsWide 930 eigenCrossLitP20N15 +
          (gramNodeWeight 20 16 : ℤ) * pairsWide 930 eigenCrossLitP20N16 +
          (gramNodeWeight 20 17 : ℤ) * pairsWide 930 eigenCrossLitP20N17 +
          (gramNodeWeight 20 18 : ℤ) * pairsWide 930 eigenCrossLitP20N18 +
          (gramNodeWeight 20 19 : ℤ) * pairsWide 930 eigenCrossLitP20N19 +
          (gramNodeWeight 20 20 : ℤ) * pairsWide 930 eigenCrossLitP20N20 +
          (gramNodeWeight 20 21 : ℤ) * pairsWide 930 eigenCrossLitP20N21 +
          (gramNodeWeight 20 22 : ℤ) * pairsWide 930 eigenCrossLitP20N22 +
          (gramNodeWeight 20 23 : ℤ) * pairsWide 930 eigenCrossLitP20N23 +
          (gramNodeWeight 20 24 : ℤ) * pairsWide 930 eigenCrossLitP20N24 +
          (gramNodeWeight 20 25 : ℤ) * pairsWide 930 eigenCrossLitP20N25 +
          (gramNodeWeight 20 26 : ℤ) * pairsWide 930 eigenCrossLitP20N26 +
          (gramNodeWeight 20 27 : ℤ) * pairsWide 930 eigenCrossLitP20N27 +
          (gramNodeWeight 20 28 : ℤ) * pairsWide 930 eigenCrossLitP20N28 +
          (gramNodeWeight 20 29 : ℤ) * pairsWide 930 eigenCrossLitP20N29 +
          (gramNodeWeight 20 30 : ℤ) * pairsWide 930 eigenCrossLitP20N30 +
          (gramNodeWeight 20 31 : ℤ) * pairsWide 930 eigenCrossLitP20N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP20N0.1, eigenCrossP20N1.1, eigenCrossP20N2.1,
    eigenCrossP20N3.1, eigenCrossP20N4.1, eigenCrossP20N5.1,
    eigenCrossP20N6.1, eigenCrossP20N7.1, eigenCrossP20N8.1,
    eigenCrossP20N9.1, eigenCrossP20N10.1, eigenCrossP20N11.1,
    eigenCrossP20N12.1, eigenCrossP20N13.1, eigenCrossP20N14.1,
    eigenCrossP20N15.1, eigenCrossP20N16.1, eigenCrossP20N17.1,
    eigenCrossP20N18.1, eigenCrossP20N19.1, eigenCrossP20N20.1,
    eigenCrossP20N21.1, eigenCrossP20N22.1, eigenCrossP20N23.1,
    eigenCrossP20N24.1, eigenCrossP20N25.1, eigenCrossP20N26.1,
    eigenCrossP20N27.1, eigenCrossP20N28.1, eigenCrossP20N29.1,
    eigenCrossP20N30.1, eigenCrossP20N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
