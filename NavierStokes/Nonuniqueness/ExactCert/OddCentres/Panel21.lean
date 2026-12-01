/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P21A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P21B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P21A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P21B

/-!
# The kernel of the block of the eigenfunction on panel `21`

## Motivation

What do the `32` nodes of panel `21` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP21`, `eigenCrossAbsP21` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP21`, `eigenCrossPanelP21` (one example): the literal is
  `eigenCrossPanelSum 21` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P21A.lean` and `P21B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `21` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP21 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 21 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP21N0, eigenCrossFlagP21N1, eigenCrossFlagP21N2,
    eigenCrossFlagP21N3, eigenCrossFlagP21N4, eigenCrossFlagP21N5,
    eigenCrossFlagP21N6, eigenCrossFlagP21N7, eigenCrossFlagP21N8,
    eigenCrossFlagP21N9, eigenCrossFlagP21N10, eigenCrossFlagP21N11,
    eigenCrossFlagP21N12, eigenCrossFlagP21N13, eigenCrossFlagP21N14,
    eigenCrossFlagP21N15, eigenCrossFlagP21N16, eigenCrossFlagP21N17,
    eigenCrossFlagP21N18, eigenCrossFlagP21N19, eigenCrossFlagP21N20,
    eigenCrossFlagP21N21, eigenCrossFlagP21N22, eigenCrossFlagP21N23,
    eigenCrossFlagP21N24, eigenCrossFlagP21N25, eigenCrossFlagP21N26,
    eigenCrossFlagP21N27, eigenCrossFlagP21N28, eigenCrossFlagP21N29,
    eigenCrossFlagP21N30, eigenCrossFlagP21N31]

/-- At all `32` nodes of panel `21` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP21 : ∀ i < 32, eigenCrossAbsOk 21 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP21N0.2, eigenCrossP21N1.2, eigenCrossP21N2.2,
    eigenCrossP21N3.2, eigenCrossP21N4.2, eigenCrossP21N5.2,
    eigenCrossP21N6.2, eigenCrossP21N7.2, eigenCrossP21N8.2,
    eigenCrossP21N9.2, eigenCrossP21N10.2, eigenCrossP21N11.2,
    eigenCrossP21N12.2, eigenCrossP21N13.2, eigenCrossP21N14.2,
    eigenCrossP21N15.2, eigenCrossP21N16.2, eigenCrossP21N17.2,
    eigenCrossP21N18.2, eigenCrossP21N19.2, eigenCrossP21N20.2,
    eigenCrossP21N21.2, eigenCrossP21N22.2, eigenCrossP21N23.2,
    eigenCrossP21N24.2, eigenCrossP21N25.2, eigenCrossP21N26.2,
    eigenCrossP21N27.2, eigenCrossP21N28.2, eigenCrossP21N29.2,
    eigenCrossP21N30.2, eigenCrossP21N31.2]

/-- The pair rows of the `32` nodes of panel `21` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP21 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 21 0 : ℤ) * pairsWide 930 eigenCrossLitP21N0 +
      (gramNodeWeight 21 1 : ℤ) * pairsWide 930 eigenCrossLitP21N1 +
      (gramNodeWeight 21 2 : ℤ) * pairsWide 930 eigenCrossLitP21N2 +
      (gramNodeWeight 21 3 : ℤ) * pairsWide 930 eigenCrossLitP21N3 +
      (gramNodeWeight 21 4 : ℤ) * pairsWide 930 eigenCrossLitP21N4 +
      (gramNodeWeight 21 5 : ℤ) * pairsWide 930 eigenCrossLitP21N5 +
      (gramNodeWeight 21 6 : ℤ) * pairsWide 930 eigenCrossLitP21N6 +
      (gramNodeWeight 21 7 : ℤ) * pairsWide 930 eigenCrossLitP21N7 +
      (gramNodeWeight 21 8 : ℤ) * pairsWide 930 eigenCrossLitP21N8 +
      (gramNodeWeight 21 9 : ℤ) * pairsWide 930 eigenCrossLitP21N9 +
      (gramNodeWeight 21 10 : ℤ) * pairsWide 930 eigenCrossLitP21N10 +
      (gramNodeWeight 21 11 : ℤ) * pairsWide 930 eigenCrossLitP21N11 +
      (gramNodeWeight 21 12 : ℤ) * pairsWide 930 eigenCrossLitP21N12 +
      (gramNodeWeight 21 13 : ℤ) * pairsWide 930 eigenCrossLitP21N13 +
      (gramNodeWeight 21 14 : ℤ) * pairsWide 930 eigenCrossLitP21N14 +
      (gramNodeWeight 21 15 : ℤ) * pairsWide 930 eigenCrossLitP21N15 +
      (gramNodeWeight 21 16 : ℤ) * pairsWide 930 eigenCrossLitP21N16 +
      (gramNodeWeight 21 17 : ℤ) * pairsWide 930 eigenCrossLitP21N17 +
      (gramNodeWeight 21 18 : ℤ) * pairsWide 930 eigenCrossLitP21N18 +
      (gramNodeWeight 21 19 : ℤ) * pairsWide 930 eigenCrossLitP21N19 +
      (gramNodeWeight 21 20 : ℤ) * pairsWide 930 eigenCrossLitP21N20 +
      (gramNodeWeight 21 21 : ℤ) * pairsWide 930 eigenCrossLitP21N21 +
      (gramNodeWeight 21 22 : ℤ) * pairsWide 930 eigenCrossLitP21N22 +
      (gramNodeWeight 21 23 : ℤ) * pairsWide 930 eigenCrossLitP21N23 +
      (gramNodeWeight 21 24 : ℤ) * pairsWide 930 eigenCrossLitP21N24 +
      (gramNodeWeight 21 25 : ℤ) * pairsWide 930 eigenCrossLitP21N25 +
      (gramNodeWeight 21 26 : ℤ) * pairsWide 930 eigenCrossLitP21N26 +
      (gramNodeWeight 21 27 : ℤ) * pairsWide 930 eigenCrossLitP21N27 +
      (gramNodeWeight 21 28 : ℤ) * pairsWide 930 eigenCrossLitP21N28 +
      (gramNodeWeight 21 29 : ℤ) * pairsWide 930 eigenCrossLitP21N29 +
      (gramNodeWeight 21 30 : ℤ) * pairsWide 930 eigenCrossLitP21N30 +
      (gramNodeWeight 21 31 : ℤ) * pairsWide 930 eigenCrossLitP21N31 +
      zBias 256 930))

/-- The literal of panel `21` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP21 :
    (eigenCrossPanelLitP21 : ℤ) = eigenCrossPanelSum 21 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP21 : ℤ) =
      (gramNodeWeight 21 0 : ℤ) * pairsWide 930 eigenCrossLitP21N0 +
      (gramNodeWeight 21 1 : ℤ) * pairsWide 930 eigenCrossLitP21N1 +
      (gramNodeWeight 21 2 : ℤ) * pairsWide 930 eigenCrossLitP21N2 +
      (gramNodeWeight 21 3 : ℤ) * pairsWide 930 eigenCrossLitP21N3 +
      (gramNodeWeight 21 4 : ℤ) * pairsWide 930 eigenCrossLitP21N4 +
      (gramNodeWeight 21 5 : ℤ) * pairsWide 930 eigenCrossLitP21N5 +
      (gramNodeWeight 21 6 : ℤ) * pairsWide 930 eigenCrossLitP21N6 +
      (gramNodeWeight 21 7 : ℤ) * pairsWide 930 eigenCrossLitP21N7 +
      (gramNodeWeight 21 8 : ℤ) * pairsWide 930 eigenCrossLitP21N8 +
      (gramNodeWeight 21 9 : ℤ) * pairsWide 930 eigenCrossLitP21N9 +
      (gramNodeWeight 21 10 : ℤ) * pairsWide 930 eigenCrossLitP21N10 +
      (gramNodeWeight 21 11 : ℤ) * pairsWide 930 eigenCrossLitP21N11 +
      (gramNodeWeight 21 12 : ℤ) * pairsWide 930 eigenCrossLitP21N12 +
      (gramNodeWeight 21 13 : ℤ) * pairsWide 930 eigenCrossLitP21N13 +
      (gramNodeWeight 21 14 : ℤ) * pairsWide 930 eigenCrossLitP21N14 +
      (gramNodeWeight 21 15 : ℤ) * pairsWide 930 eigenCrossLitP21N15 +
      (gramNodeWeight 21 16 : ℤ) * pairsWide 930 eigenCrossLitP21N16 +
      (gramNodeWeight 21 17 : ℤ) * pairsWide 930 eigenCrossLitP21N17 +
      (gramNodeWeight 21 18 : ℤ) * pairsWide 930 eigenCrossLitP21N18 +
      (gramNodeWeight 21 19 : ℤ) * pairsWide 930 eigenCrossLitP21N19 +
      (gramNodeWeight 21 20 : ℤ) * pairsWide 930 eigenCrossLitP21N20 +
      (gramNodeWeight 21 21 : ℤ) * pairsWide 930 eigenCrossLitP21N21 +
      (gramNodeWeight 21 22 : ℤ) * pairsWide 930 eigenCrossLitP21N22 +
      (gramNodeWeight 21 23 : ℤ) * pairsWide 930 eigenCrossLitP21N23 +
      (gramNodeWeight 21 24 : ℤ) * pairsWide 930 eigenCrossLitP21N24 +
      (gramNodeWeight 21 25 : ℤ) * pairsWide 930 eigenCrossLitP21N25 +
      (gramNodeWeight 21 26 : ℤ) * pairsWide 930 eigenCrossLitP21N26 +
      (gramNodeWeight 21 27 : ℤ) * pairsWide 930 eigenCrossLitP21N27 +
      (gramNodeWeight 21 28 : ℤ) * pairsWide 930 eigenCrossLitP21N28 +
      (gramNodeWeight 21 29 : ℤ) * pairsWide 930 eigenCrossLitP21N29 +
      (gramNodeWeight 21 30 : ℤ) * pairsWide 930 eigenCrossLitP21N30 +
      (gramNodeWeight 21 31 : ℤ) * pairsWide 930 eigenCrossLitP21N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP21 : ℤ) =
          (gramNodeWeight 21 0 : ℤ) * pairsWide 930 eigenCrossLitP21N0 +
          (gramNodeWeight 21 1 : ℤ) * pairsWide 930 eigenCrossLitP21N1 +
          (gramNodeWeight 21 2 : ℤ) * pairsWide 930 eigenCrossLitP21N2 +
          (gramNodeWeight 21 3 : ℤ) * pairsWide 930 eigenCrossLitP21N3 +
          (gramNodeWeight 21 4 : ℤ) * pairsWide 930 eigenCrossLitP21N4 +
          (gramNodeWeight 21 5 : ℤ) * pairsWide 930 eigenCrossLitP21N5 +
          (gramNodeWeight 21 6 : ℤ) * pairsWide 930 eigenCrossLitP21N6 +
          (gramNodeWeight 21 7 : ℤ) * pairsWide 930 eigenCrossLitP21N7 +
          (gramNodeWeight 21 8 : ℤ) * pairsWide 930 eigenCrossLitP21N8 +
          (gramNodeWeight 21 9 : ℤ) * pairsWide 930 eigenCrossLitP21N9 +
          (gramNodeWeight 21 10 : ℤ) * pairsWide 930 eigenCrossLitP21N10 +
          (gramNodeWeight 21 11 : ℤ) * pairsWide 930 eigenCrossLitP21N11 +
          (gramNodeWeight 21 12 : ℤ) * pairsWide 930 eigenCrossLitP21N12 +
          (gramNodeWeight 21 13 : ℤ) * pairsWide 930 eigenCrossLitP21N13 +
          (gramNodeWeight 21 14 : ℤ) * pairsWide 930 eigenCrossLitP21N14 +
          (gramNodeWeight 21 15 : ℤ) * pairsWide 930 eigenCrossLitP21N15 +
          (gramNodeWeight 21 16 : ℤ) * pairsWide 930 eigenCrossLitP21N16 +
          (gramNodeWeight 21 17 : ℤ) * pairsWide 930 eigenCrossLitP21N17 +
          (gramNodeWeight 21 18 : ℤ) * pairsWide 930 eigenCrossLitP21N18 +
          (gramNodeWeight 21 19 : ℤ) * pairsWide 930 eigenCrossLitP21N19 +
          (gramNodeWeight 21 20 : ℤ) * pairsWide 930 eigenCrossLitP21N20 +
          (gramNodeWeight 21 21 : ℤ) * pairsWide 930 eigenCrossLitP21N21 +
          (gramNodeWeight 21 22 : ℤ) * pairsWide 930 eigenCrossLitP21N22 +
          (gramNodeWeight 21 23 : ℤ) * pairsWide 930 eigenCrossLitP21N23 +
          (gramNodeWeight 21 24 : ℤ) * pairsWide 930 eigenCrossLitP21N24 +
          (gramNodeWeight 21 25 : ℤ) * pairsWide 930 eigenCrossLitP21N25 +
          (gramNodeWeight 21 26 : ℤ) * pairsWide 930 eigenCrossLitP21N26 +
          (gramNodeWeight 21 27 : ℤ) * pairsWide 930 eigenCrossLitP21N27 +
          (gramNodeWeight 21 28 : ℤ) * pairsWide 930 eigenCrossLitP21N28 +
          (gramNodeWeight 21 29 : ℤ) * pairsWide 930 eigenCrossLitP21N29 +
          (gramNodeWeight 21 30 : ℤ) * pairsWide 930 eigenCrossLitP21N30 +
          (gramNodeWeight 21 31 : ℤ) * pairsWide 930 eigenCrossLitP21N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP21N0.1, eigenCrossP21N1.1, eigenCrossP21N2.1,
    eigenCrossP21N3.1, eigenCrossP21N4.1, eigenCrossP21N5.1,
    eigenCrossP21N6.1, eigenCrossP21N7.1, eigenCrossP21N8.1,
    eigenCrossP21N9.1, eigenCrossP21N10.1, eigenCrossP21N11.1,
    eigenCrossP21N12.1, eigenCrossP21N13.1, eigenCrossP21N14.1,
    eigenCrossP21N15.1, eigenCrossP21N16.1, eigenCrossP21N17.1,
    eigenCrossP21N18.1, eigenCrossP21N19.1, eigenCrossP21N20.1,
    eigenCrossP21N21.1, eigenCrossP21N22.1, eigenCrossP21N23.1,
    eigenCrossP21N24.1, eigenCrossP21N25.1, eigenCrossP21N26.1,
    eigenCrossP21N27.1, eigenCrossP21N28.1, eigenCrossP21N29.1,
    eigenCrossP21N30.1, eigenCrossP21N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
