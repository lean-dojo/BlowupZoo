/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P39A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P39B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P39A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P39B

/-!
# The kernel of the block of the eigenfunction on panel `39`

## Motivation

What do the `32` nodes of panel `39` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP39`, `eigenCrossAbsP39` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP39`, `eigenCrossPanelP39` (one example): the literal is
  `eigenCrossPanelSum 39` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P39A.lean` and `P39B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `39` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP39 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 39 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP39N0, eigenCrossFlagP39N1, eigenCrossFlagP39N2,
    eigenCrossFlagP39N3, eigenCrossFlagP39N4, eigenCrossFlagP39N5,
    eigenCrossFlagP39N6, eigenCrossFlagP39N7, eigenCrossFlagP39N8,
    eigenCrossFlagP39N9, eigenCrossFlagP39N10, eigenCrossFlagP39N11,
    eigenCrossFlagP39N12, eigenCrossFlagP39N13, eigenCrossFlagP39N14,
    eigenCrossFlagP39N15, eigenCrossFlagP39N16, eigenCrossFlagP39N17,
    eigenCrossFlagP39N18, eigenCrossFlagP39N19, eigenCrossFlagP39N20,
    eigenCrossFlagP39N21, eigenCrossFlagP39N22, eigenCrossFlagP39N23,
    eigenCrossFlagP39N24, eigenCrossFlagP39N25, eigenCrossFlagP39N26,
    eigenCrossFlagP39N27, eigenCrossFlagP39N28, eigenCrossFlagP39N29,
    eigenCrossFlagP39N30, eigenCrossFlagP39N31]

/-- At all `32` nodes of panel `39` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP39 : ∀ i < 32, eigenCrossAbsOk 39 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP39N0.2, eigenCrossP39N1.2, eigenCrossP39N2.2,
    eigenCrossP39N3.2, eigenCrossP39N4.2, eigenCrossP39N5.2,
    eigenCrossP39N6.2, eigenCrossP39N7.2, eigenCrossP39N8.2,
    eigenCrossP39N9.2, eigenCrossP39N10.2, eigenCrossP39N11.2,
    eigenCrossP39N12.2, eigenCrossP39N13.2, eigenCrossP39N14.2,
    eigenCrossP39N15.2, eigenCrossP39N16.2, eigenCrossP39N17.2,
    eigenCrossP39N18.2, eigenCrossP39N19.2, eigenCrossP39N20.2,
    eigenCrossP39N21.2, eigenCrossP39N22.2, eigenCrossP39N23.2,
    eigenCrossP39N24.2, eigenCrossP39N25.2, eigenCrossP39N26.2,
    eigenCrossP39N27.2, eigenCrossP39N28.2, eigenCrossP39N29.2,
    eigenCrossP39N30.2, eigenCrossP39N31.2]

/-- The pair rows of the `32` nodes of panel `39` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP39 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 39 0 : ℤ) * pairsWide 930 eigenCrossLitP39N0 +
      (gramNodeWeight 39 1 : ℤ) * pairsWide 930 eigenCrossLitP39N1 +
      (gramNodeWeight 39 2 : ℤ) * pairsWide 930 eigenCrossLitP39N2 +
      (gramNodeWeight 39 3 : ℤ) * pairsWide 930 eigenCrossLitP39N3 +
      (gramNodeWeight 39 4 : ℤ) * pairsWide 930 eigenCrossLitP39N4 +
      (gramNodeWeight 39 5 : ℤ) * pairsWide 930 eigenCrossLitP39N5 +
      (gramNodeWeight 39 6 : ℤ) * pairsWide 930 eigenCrossLitP39N6 +
      (gramNodeWeight 39 7 : ℤ) * pairsWide 930 eigenCrossLitP39N7 +
      (gramNodeWeight 39 8 : ℤ) * pairsWide 930 eigenCrossLitP39N8 +
      (gramNodeWeight 39 9 : ℤ) * pairsWide 930 eigenCrossLitP39N9 +
      (gramNodeWeight 39 10 : ℤ) * pairsWide 930 eigenCrossLitP39N10 +
      (gramNodeWeight 39 11 : ℤ) * pairsWide 930 eigenCrossLitP39N11 +
      (gramNodeWeight 39 12 : ℤ) * pairsWide 930 eigenCrossLitP39N12 +
      (gramNodeWeight 39 13 : ℤ) * pairsWide 930 eigenCrossLitP39N13 +
      (gramNodeWeight 39 14 : ℤ) * pairsWide 930 eigenCrossLitP39N14 +
      (gramNodeWeight 39 15 : ℤ) * pairsWide 930 eigenCrossLitP39N15 +
      (gramNodeWeight 39 16 : ℤ) * pairsWide 930 eigenCrossLitP39N16 +
      (gramNodeWeight 39 17 : ℤ) * pairsWide 930 eigenCrossLitP39N17 +
      (gramNodeWeight 39 18 : ℤ) * pairsWide 930 eigenCrossLitP39N18 +
      (gramNodeWeight 39 19 : ℤ) * pairsWide 930 eigenCrossLitP39N19 +
      (gramNodeWeight 39 20 : ℤ) * pairsWide 930 eigenCrossLitP39N20 +
      (gramNodeWeight 39 21 : ℤ) * pairsWide 930 eigenCrossLitP39N21 +
      (gramNodeWeight 39 22 : ℤ) * pairsWide 930 eigenCrossLitP39N22 +
      (gramNodeWeight 39 23 : ℤ) * pairsWide 930 eigenCrossLitP39N23 +
      (gramNodeWeight 39 24 : ℤ) * pairsWide 930 eigenCrossLitP39N24 +
      (gramNodeWeight 39 25 : ℤ) * pairsWide 930 eigenCrossLitP39N25 +
      (gramNodeWeight 39 26 : ℤ) * pairsWide 930 eigenCrossLitP39N26 +
      (gramNodeWeight 39 27 : ℤ) * pairsWide 930 eigenCrossLitP39N27 +
      (gramNodeWeight 39 28 : ℤ) * pairsWide 930 eigenCrossLitP39N28 +
      (gramNodeWeight 39 29 : ℤ) * pairsWide 930 eigenCrossLitP39N29 +
      (gramNodeWeight 39 30 : ℤ) * pairsWide 930 eigenCrossLitP39N30 +
      (gramNodeWeight 39 31 : ℤ) * pairsWide 930 eigenCrossLitP39N31 +
      zBias 256 930))

/-- The literal of panel `39` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP39 :
    (eigenCrossPanelLitP39 : ℤ) = eigenCrossPanelSum 39 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP39 : ℤ) =
      (gramNodeWeight 39 0 : ℤ) * pairsWide 930 eigenCrossLitP39N0 +
      (gramNodeWeight 39 1 : ℤ) * pairsWide 930 eigenCrossLitP39N1 +
      (gramNodeWeight 39 2 : ℤ) * pairsWide 930 eigenCrossLitP39N2 +
      (gramNodeWeight 39 3 : ℤ) * pairsWide 930 eigenCrossLitP39N3 +
      (gramNodeWeight 39 4 : ℤ) * pairsWide 930 eigenCrossLitP39N4 +
      (gramNodeWeight 39 5 : ℤ) * pairsWide 930 eigenCrossLitP39N5 +
      (gramNodeWeight 39 6 : ℤ) * pairsWide 930 eigenCrossLitP39N6 +
      (gramNodeWeight 39 7 : ℤ) * pairsWide 930 eigenCrossLitP39N7 +
      (gramNodeWeight 39 8 : ℤ) * pairsWide 930 eigenCrossLitP39N8 +
      (gramNodeWeight 39 9 : ℤ) * pairsWide 930 eigenCrossLitP39N9 +
      (gramNodeWeight 39 10 : ℤ) * pairsWide 930 eigenCrossLitP39N10 +
      (gramNodeWeight 39 11 : ℤ) * pairsWide 930 eigenCrossLitP39N11 +
      (gramNodeWeight 39 12 : ℤ) * pairsWide 930 eigenCrossLitP39N12 +
      (gramNodeWeight 39 13 : ℤ) * pairsWide 930 eigenCrossLitP39N13 +
      (gramNodeWeight 39 14 : ℤ) * pairsWide 930 eigenCrossLitP39N14 +
      (gramNodeWeight 39 15 : ℤ) * pairsWide 930 eigenCrossLitP39N15 +
      (gramNodeWeight 39 16 : ℤ) * pairsWide 930 eigenCrossLitP39N16 +
      (gramNodeWeight 39 17 : ℤ) * pairsWide 930 eigenCrossLitP39N17 +
      (gramNodeWeight 39 18 : ℤ) * pairsWide 930 eigenCrossLitP39N18 +
      (gramNodeWeight 39 19 : ℤ) * pairsWide 930 eigenCrossLitP39N19 +
      (gramNodeWeight 39 20 : ℤ) * pairsWide 930 eigenCrossLitP39N20 +
      (gramNodeWeight 39 21 : ℤ) * pairsWide 930 eigenCrossLitP39N21 +
      (gramNodeWeight 39 22 : ℤ) * pairsWide 930 eigenCrossLitP39N22 +
      (gramNodeWeight 39 23 : ℤ) * pairsWide 930 eigenCrossLitP39N23 +
      (gramNodeWeight 39 24 : ℤ) * pairsWide 930 eigenCrossLitP39N24 +
      (gramNodeWeight 39 25 : ℤ) * pairsWide 930 eigenCrossLitP39N25 +
      (gramNodeWeight 39 26 : ℤ) * pairsWide 930 eigenCrossLitP39N26 +
      (gramNodeWeight 39 27 : ℤ) * pairsWide 930 eigenCrossLitP39N27 +
      (gramNodeWeight 39 28 : ℤ) * pairsWide 930 eigenCrossLitP39N28 +
      (gramNodeWeight 39 29 : ℤ) * pairsWide 930 eigenCrossLitP39N29 +
      (gramNodeWeight 39 30 : ℤ) * pairsWide 930 eigenCrossLitP39N30 +
      (gramNodeWeight 39 31 : ℤ) * pairsWide 930 eigenCrossLitP39N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP39 : ℤ) =
          (gramNodeWeight 39 0 : ℤ) * pairsWide 930 eigenCrossLitP39N0 +
          (gramNodeWeight 39 1 : ℤ) * pairsWide 930 eigenCrossLitP39N1 +
          (gramNodeWeight 39 2 : ℤ) * pairsWide 930 eigenCrossLitP39N2 +
          (gramNodeWeight 39 3 : ℤ) * pairsWide 930 eigenCrossLitP39N3 +
          (gramNodeWeight 39 4 : ℤ) * pairsWide 930 eigenCrossLitP39N4 +
          (gramNodeWeight 39 5 : ℤ) * pairsWide 930 eigenCrossLitP39N5 +
          (gramNodeWeight 39 6 : ℤ) * pairsWide 930 eigenCrossLitP39N6 +
          (gramNodeWeight 39 7 : ℤ) * pairsWide 930 eigenCrossLitP39N7 +
          (gramNodeWeight 39 8 : ℤ) * pairsWide 930 eigenCrossLitP39N8 +
          (gramNodeWeight 39 9 : ℤ) * pairsWide 930 eigenCrossLitP39N9 +
          (gramNodeWeight 39 10 : ℤ) * pairsWide 930 eigenCrossLitP39N10 +
          (gramNodeWeight 39 11 : ℤ) * pairsWide 930 eigenCrossLitP39N11 +
          (gramNodeWeight 39 12 : ℤ) * pairsWide 930 eigenCrossLitP39N12 +
          (gramNodeWeight 39 13 : ℤ) * pairsWide 930 eigenCrossLitP39N13 +
          (gramNodeWeight 39 14 : ℤ) * pairsWide 930 eigenCrossLitP39N14 +
          (gramNodeWeight 39 15 : ℤ) * pairsWide 930 eigenCrossLitP39N15 +
          (gramNodeWeight 39 16 : ℤ) * pairsWide 930 eigenCrossLitP39N16 +
          (gramNodeWeight 39 17 : ℤ) * pairsWide 930 eigenCrossLitP39N17 +
          (gramNodeWeight 39 18 : ℤ) * pairsWide 930 eigenCrossLitP39N18 +
          (gramNodeWeight 39 19 : ℤ) * pairsWide 930 eigenCrossLitP39N19 +
          (gramNodeWeight 39 20 : ℤ) * pairsWide 930 eigenCrossLitP39N20 +
          (gramNodeWeight 39 21 : ℤ) * pairsWide 930 eigenCrossLitP39N21 +
          (gramNodeWeight 39 22 : ℤ) * pairsWide 930 eigenCrossLitP39N22 +
          (gramNodeWeight 39 23 : ℤ) * pairsWide 930 eigenCrossLitP39N23 +
          (gramNodeWeight 39 24 : ℤ) * pairsWide 930 eigenCrossLitP39N24 +
          (gramNodeWeight 39 25 : ℤ) * pairsWide 930 eigenCrossLitP39N25 +
          (gramNodeWeight 39 26 : ℤ) * pairsWide 930 eigenCrossLitP39N26 +
          (gramNodeWeight 39 27 : ℤ) * pairsWide 930 eigenCrossLitP39N27 +
          (gramNodeWeight 39 28 : ℤ) * pairsWide 930 eigenCrossLitP39N28 +
          (gramNodeWeight 39 29 : ℤ) * pairsWide 930 eigenCrossLitP39N29 +
          (gramNodeWeight 39 30 : ℤ) * pairsWide 930 eigenCrossLitP39N30 +
          (gramNodeWeight 39 31 : ℤ) * pairsWide 930 eigenCrossLitP39N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP39N0.1, eigenCrossP39N1.1, eigenCrossP39N2.1,
    eigenCrossP39N3.1, eigenCrossP39N4.1, eigenCrossP39N5.1,
    eigenCrossP39N6.1, eigenCrossP39N7.1, eigenCrossP39N8.1,
    eigenCrossP39N9.1, eigenCrossP39N10.1, eigenCrossP39N11.1,
    eigenCrossP39N12.1, eigenCrossP39N13.1, eigenCrossP39N14.1,
    eigenCrossP39N15.1, eigenCrossP39N16.1, eigenCrossP39N17.1,
    eigenCrossP39N18.1, eigenCrossP39N19.1, eigenCrossP39N20.1,
    eigenCrossP39N21.1, eigenCrossP39N22.1, eigenCrossP39N23.1,
    eigenCrossP39N24.1, eigenCrossP39N25.1, eigenCrossP39N26.1,
    eigenCrossP39N27.1, eigenCrossP39N28.1, eigenCrossP39N29.1,
    eigenCrossP39N30.1, eigenCrossP39N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
