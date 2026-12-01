/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P6A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P6B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P6A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P6B

/-!
# The kernel of the block of the eigenfunction on panel `6`

## Motivation

What do the `32` nodes of panel `6` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP6`, `eigenCrossAbsP6` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP6`, `eigenCrossPanelP6` (one example): the literal is `eigenCrossPanelSum 6`
  plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P6A.lean` and `P6B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `6` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP6 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 6 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP6N0, eigenCrossFlagP6N1, eigenCrossFlagP6N2,
    eigenCrossFlagP6N3, eigenCrossFlagP6N4, eigenCrossFlagP6N5,
    eigenCrossFlagP6N6, eigenCrossFlagP6N7, eigenCrossFlagP6N8,
    eigenCrossFlagP6N9, eigenCrossFlagP6N10, eigenCrossFlagP6N11,
    eigenCrossFlagP6N12, eigenCrossFlagP6N13, eigenCrossFlagP6N14,
    eigenCrossFlagP6N15, eigenCrossFlagP6N16, eigenCrossFlagP6N17,
    eigenCrossFlagP6N18, eigenCrossFlagP6N19, eigenCrossFlagP6N20,
    eigenCrossFlagP6N21, eigenCrossFlagP6N22, eigenCrossFlagP6N23,
    eigenCrossFlagP6N24, eigenCrossFlagP6N25, eigenCrossFlagP6N26,
    eigenCrossFlagP6N27, eigenCrossFlagP6N28, eigenCrossFlagP6N29,
    eigenCrossFlagP6N30, eigenCrossFlagP6N31]

/-- At all `32` nodes of panel `6` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP6 : ∀ i < 32, eigenCrossAbsOk 6 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP6N0.2, eigenCrossP6N1.2, eigenCrossP6N2.2,
    eigenCrossP6N3.2, eigenCrossP6N4.2, eigenCrossP6N5.2,
    eigenCrossP6N6.2, eigenCrossP6N7.2, eigenCrossP6N8.2,
    eigenCrossP6N9.2, eigenCrossP6N10.2, eigenCrossP6N11.2,
    eigenCrossP6N12.2, eigenCrossP6N13.2, eigenCrossP6N14.2,
    eigenCrossP6N15.2, eigenCrossP6N16.2, eigenCrossP6N17.2,
    eigenCrossP6N18.2, eigenCrossP6N19.2, eigenCrossP6N20.2,
    eigenCrossP6N21.2, eigenCrossP6N22.2, eigenCrossP6N23.2,
    eigenCrossP6N24.2, eigenCrossP6N25.2, eigenCrossP6N26.2,
    eigenCrossP6N27.2, eigenCrossP6N28.2, eigenCrossP6N29.2,
    eigenCrossP6N30.2, eigenCrossP6N31.2]

/-- The pair rows of the `32` nodes of panel `6` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP6 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 6 0 : ℤ) * pairsWide 930 eigenCrossLitP6N0 +
      (gramNodeWeight 6 1 : ℤ) * pairsWide 930 eigenCrossLitP6N1 +
      (gramNodeWeight 6 2 : ℤ) * pairsWide 930 eigenCrossLitP6N2 +
      (gramNodeWeight 6 3 : ℤ) * pairsWide 930 eigenCrossLitP6N3 +
      (gramNodeWeight 6 4 : ℤ) * pairsWide 930 eigenCrossLitP6N4 +
      (gramNodeWeight 6 5 : ℤ) * pairsWide 930 eigenCrossLitP6N5 +
      (gramNodeWeight 6 6 : ℤ) * pairsWide 930 eigenCrossLitP6N6 +
      (gramNodeWeight 6 7 : ℤ) * pairsWide 930 eigenCrossLitP6N7 +
      (gramNodeWeight 6 8 : ℤ) * pairsWide 930 eigenCrossLitP6N8 +
      (gramNodeWeight 6 9 : ℤ) * pairsWide 930 eigenCrossLitP6N9 +
      (gramNodeWeight 6 10 : ℤ) * pairsWide 930 eigenCrossLitP6N10 +
      (gramNodeWeight 6 11 : ℤ) * pairsWide 930 eigenCrossLitP6N11 +
      (gramNodeWeight 6 12 : ℤ) * pairsWide 930 eigenCrossLitP6N12 +
      (gramNodeWeight 6 13 : ℤ) * pairsWide 930 eigenCrossLitP6N13 +
      (gramNodeWeight 6 14 : ℤ) * pairsWide 930 eigenCrossLitP6N14 +
      (gramNodeWeight 6 15 : ℤ) * pairsWide 930 eigenCrossLitP6N15 +
      (gramNodeWeight 6 16 : ℤ) * pairsWide 930 eigenCrossLitP6N16 +
      (gramNodeWeight 6 17 : ℤ) * pairsWide 930 eigenCrossLitP6N17 +
      (gramNodeWeight 6 18 : ℤ) * pairsWide 930 eigenCrossLitP6N18 +
      (gramNodeWeight 6 19 : ℤ) * pairsWide 930 eigenCrossLitP6N19 +
      (gramNodeWeight 6 20 : ℤ) * pairsWide 930 eigenCrossLitP6N20 +
      (gramNodeWeight 6 21 : ℤ) * pairsWide 930 eigenCrossLitP6N21 +
      (gramNodeWeight 6 22 : ℤ) * pairsWide 930 eigenCrossLitP6N22 +
      (gramNodeWeight 6 23 : ℤ) * pairsWide 930 eigenCrossLitP6N23 +
      (gramNodeWeight 6 24 : ℤ) * pairsWide 930 eigenCrossLitP6N24 +
      (gramNodeWeight 6 25 : ℤ) * pairsWide 930 eigenCrossLitP6N25 +
      (gramNodeWeight 6 26 : ℤ) * pairsWide 930 eigenCrossLitP6N26 +
      (gramNodeWeight 6 27 : ℤ) * pairsWide 930 eigenCrossLitP6N27 +
      (gramNodeWeight 6 28 : ℤ) * pairsWide 930 eigenCrossLitP6N28 +
      (gramNodeWeight 6 29 : ℤ) * pairsWide 930 eigenCrossLitP6N29 +
      (gramNodeWeight 6 30 : ℤ) * pairsWide 930 eigenCrossLitP6N30 +
      (gramNodeWeight 6 31 : ℤ) * pairsWide 930 eigenCrossLitP6N31 +
      zBias 256 930))

/-- The literal of panel `6` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP6 :
    (eigenCrossPanelLitP6 : ℤ) = eigenCrossPanelSum 6 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP6 : ℤ) =
      (gramNodeWeight 6 0 : ℤ) * pairsWide 930 eigenCrossLitP6N0 +
      (gramNodeWeight 6 1 : ℤ) * pairsWide 930 eigenCrossLitP6N1 +
      (gramNodeWeight 6 2 : ℤ) * pairsWide 930 eigenCrossLitP6N2 +
      (gramNodeWeight 6 3 : ℤ) * pairsWide 930 eigenCrossLitP6N3 +
      (gramNodeWeight 6 4 : ℤ) * pairsWide 930 eigenCrossLitP6N4 +
      (gramNodeWeight 6 5 : ℤ) * pairsWide 930 eigenCrossLitP6N5 +
      (gramNodeWeight 6 6 : ℤ) * pairsWide 930 eigenCrossLitP6N6 +
      (gramNodeWeight 6 7 : ℤ) * pairsWide 930 eigenCrossLitP6N7 +
      (gramNodeWeight 6 8 : ℤ) * pairsWide 930 eigenCrossLitP6N8 +
      (gramNodeWeight 6 9 : ℤ) * pairsWide 930 eigenCrossLitP6N9 +
      (gramNodeWeight 6 10 : ℤ) * pairsWide 930 eigenCrossLitP6N10 +
      (gramNodeWeight 6 11 : ℤ) * pairsWide 930 eigenCrossLitP6N11 +
      (gramNodeWeight 6 12 : ℤ) * pairsWide 930 eigenCrossLitP6N12 +
      (gramNodeWeight 6 13 : ℤ) * pairsWide 930 eigenCrossLitP6N13 +
      (gramNodeWeight 6 14 : ℤ) * pairsWide 930 eigenCrossLitP6N14 +
      (gramNodeWeight 6 15 : ℤ) * pairsWide 930 eigenCrossLitP6N15 +
      (gramNodeWeight 6 16 : ℤ) * pairsWide 930 eigenCrossLitP6N16 +
      (gramNodeWeight 6 17 : ℤ) * pairsWide 930 eigenCrossLitP6N17 +
      (gramNodeWeight 6 18 : ℤ) * pairsWide 930 eigenCrossLitP6N18 +
      (gramNodeWeight 6 19 : ℤ) * pairsWide 930 eigenCrossLitP6N19 +
      (gramNodeWeight 6 20 : ℤ) * pairsWide 930 eigenCrossLitP6N20 +
      (gramNodeWeight 6 21 : ℤ) * pairsWide 930 eigenCrossLitP6N21 +
      (gramNodeWeight 6 22 : ℤ) * pairsWide 930 eigenCrossLitP6N22 +
      (gramNodeWeight 6 23 : ℤ) * pairsWide 930 eigenCrossLitP6N23 +
      (gramNodeWeight 6 24 : ℤ) * pairsWide 930 eigenCrossLitP6N24 +
      (gramNodeWeight 6 25 : ℤ) * pairsWide 930 eigenCrossLitP6N25 +
      (gramNodeWeight 6 26 : ℤ) * pairsWide 930 eigenCrossLitP6N26 +
      (gramNodeWeight 6 27 : ℤ) * pairsWide 930 eigenCrossLitP6N27 +
      (gramNodeWeight 6 28 : ℤ) * pairsWide 930 eigenCrossLitP6N28 +
      (gramNodeWeight 6 29 : ℤ) * pairsWide 930 eigenCrossLitP6N29 +
      (gramNodeWeight 6 30 : ℤ) * pairsWide 930 eigenCrossLitP6N30 +
      (gramNodeWeight 6 31 : ℤ) * pairsWide 930 eigenCrossLitP6N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP6 : ℤ) =
          (gramNodeWeight 6 0 : ℤ) * pairsWide 930 eigenCrossLitP6N0 +
          (gramNodeWeight 6 1 : ℤ) * pairsWide 930 eigenCrossLitP6N1 +
          (gramNodeWeight 6 2 : ℤ) * pairsWide 930 eigenCrossLitP6N2 +
          (gramNodeWeight 6 3 : ℤ) * pairsWide 930 eigenCrossLitP6N3 +
          (gramNodeWeight 6 4 : ℤ) * pairsWide 930 eigenCrossLitP6N4 +
          (gramNodeWeight 6 5 : ℤ) * pairsWide 930 eigenCrossLitP6N5 +
          (gramNodeWeight 6 6 : ℤ) * pairsWide 930 eigenCrossLitP6N6 +
          (gramNodeWeight 6 7 : ℤ) * pairsWide 930 eigenCrossLitP6N7 +
          (gramNodeWeight 6 8 : ℤ) * pairsWide 930 eigenCrossLitP6N8 +
          (gramNodeWeight 6 9 : ℤ) * pairsWide 930 eigenCrossLitP6N9 +
          (gramNodeWeight 6 10 : ℤ) * pairsWide 930 eigenCrossLitP6N10 +
          (gramNodeWeight 6 11 : ℤ) * pairsWide 930 eigenCrossLitP6N11 +
          (gramNodeWeight 6 12 : ℤ) * pairsWide 930 eigenCrossLitP6N12 +
          (gramNodeWeight 6 13 : ℤ) * pairsWide 930 eigenCrossLitP6N13 +
          (gramNodeWeight 6 14 : ℤ) * pairsWide 930 eigenCrossLitP6N14 +
          (gramNodeWeight 6 15 : ℤ) * pairsWide 930 eigenCrossLitP6N15 +
          (gramNodeWeight 6 16 : ℤ) * pairsWide 930 eigenCrossLitP6N16 +
          (gramNodeWeight 6 17 : ℤ) * pairsWide 930 eigenCrossLitP6N17 +
          (gramNodeWeight 6 18 : ℤ) * pairsWide 930 eigenCrossLitP6N18 +
          (gramNodeWeight 6 19 : ℤ) * pairsWide 930 eigenCrossLitP6N19 +
          (gramNodeWeight 6 20 : ℤ) * pairsWide 930 eigenCrossLitP6N20 +
          (gramNodeWeight 6 21 : ℤ) * pairsWide 930 eigenCrossLitP6N21 +
          (gramNodeWeight 6 22 : ℤ) * pairsWide 930 eigenCrossLitP6N22 +
          (gramNodeWeight 6 23 : ℤ) * pairsWide 930 eigenCrossLitP6N23 +
          (gramNodeWeight 6 24 : ℤ) * pairsWide 930 eigenCrossLitP6N24 +
          (gramNodeWeight 6 25 : ℤ) * pairsWide 930 eigenCrossLitP6N25 +
          (gramNodeWeight 6 26 : ℤ) * pairsWide 930 eigenCrossLitP6N26 +
          (gramNodeWeight 6 27 : ℤ) * pairsWide 930 eigenCrossLitP6N27 +
          (gramNodeWeight 6 28 : ℤ) * pairsWide 930 eigenCrossLitP6N28 +
          (gramNodeWeight 6 29 : ℤ) * pairsWide 930 eigenCrossLitP6N29 +
          (gramNodeWeight 6 30 : ℤ) * pairsWide 930 eigenCrossLitP6N30 +
          (gramNodeWeight 6 31 : ℤ) * pairsWide 930 eigenCrossLitP6N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP6N0.1, eigenCrossP6N1.1, eigenCrossP6N2.1,
    eigenCrossP6N3.1, eigenCrossP6N4.1, eigenCrossP6N5.1,
    eigenCrossP6N6.1, eigenCrossP6N7.1, eigenCrossP6N8.1,
    eigenCrossP6N9.1, eigenCrossP6N10.1, eigenCrossP6N11.1,
    eigenCrossP6N12.1, eigenCrossP6N13.1, eigenCrossP6N14.1,
    eigenCrossP6N15.1, eigenCrossP6N16.1, eigenCrossP6N17.1,
    eigenCrossP6N18.1, eigenCrossP6N19.1, eigenCrossP6N20.1,
    eigenCrossP6N21.1, eigenCrossP6N22.1, eigenCrossP6N23.1,
    eigenCrossP6N24.1, eigenCrossP6N25.1, eigenCrossP6N26.1,
    eigenCrossP6N27.1, eigenCrossP6N28.1, eigenCrossP6N29.1,
    eigenCrossP6N30.1, eigenCrossP6N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
