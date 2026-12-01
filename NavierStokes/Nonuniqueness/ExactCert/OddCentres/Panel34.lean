/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P34A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P34B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P34A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P34B

/-!
# The kernel of the block of the eigenfunction on panel `34`

## Motivation

What do the `32` nodes of panel `34` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP34`, `eigenCrossAbsP34` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP34`, `eigenCrossPanelP34` (one example): the literal is
  `eigenCrossPanelSum 34` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P34A.lean` and `P34B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `34` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP34 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 34 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP34N0, eigenCrossFlagP34N1, eigenCrossFlagP34N2,
    eigenCrossFlagP34N3, eigenCrossFlagP34N4, eigenCrossFlagP34N5,
    eigenCrossFlagP34N6, eigenCrossFlagP34N7, eigenCrossFlagP34N8,
    eigenCrossFlagP34N9, eigenCrossFlagP34N10, eigenCrossFlagP34N11,
    eigenCrossFlagP34N12, eigenCrossFlagP34N13, eigenCrossFlagP34N14,
    eigenCrossFlagP34N15, eigenCrossFlagP34N16, eigenCrossFlagP34N17,
    eigenCrossFlagP34N18, eigenCrossFlagP34N19, eigenCrossFlagP34N20,
    eigenCrossFlagP34N21, eigenCrossFlagP34N22, eigenCrossFlagP34N23,
    eigenCrossFlagP34N24, eigenCrossFlagP34N25, eigenCrossFlagP34N26,
    eigenCrossFlagP34N27, eigenCrossFlagP34N28, eigenCrossFlagP34N29,
    eigenCrossFlagP34N30, eigenCrossFlagP34N31]

/-- At all `32` nodes of panel `34` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP34 : ∀ i < 32, eigenCrossAbsOk 34 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP34N0.2, eigenCrossP34N1.2, eigenCrossP34N2.2,
    eigenCrossP34N3.2, eigenCrossP34N4.2, eigenCrossP34N5.2,
    eigenCrossP34N6.2, eigenCrossP34N7.2, eigenCrossP34N8.2,
    eigenCrossP34N9.2, eigenCrossP34N10.2, eigenCrossP34N11.2,
    eigenCrossP34N12.2, eigenCrossP34N13.2, eigenCrossP34N14.2,
    eigenCrossP34N15.2, eigenCrossP34N16.2, eigenCrossP34N17.2,
    eigenCrossP34N18.2, eigenCrossP34N19.2, eigenCrossP34N20.2,
    eigenCrossP34N21.2, eigenCrossP34N22.2, eigenCrossP34N23.2,
    eigenCrossP34N24.2, eigenCrossP34N25.2, eigenCrossP34N26.2,
    eigenCrossP34N27.2, eigenCrossP34N28.2, eigenCrossP34N29.2,
    eigenCrossP34N30.2, eigenCrossP34N31.2]

/-- The pair rows of the `32` nodes of panel `34` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP34 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 34 0 : ℤ) * pairsWide 930 eigenCrossLitP34N0 +
      (gramNodeWeight 34 1 : ℤ) * pairsWide 930 eigenCrossLitP34N1 +
      (gramNodeWeight 34 2 : ℤ) * pairsWide 930 eigenCrossLitP34N2 +
      (gramNodeWeight 34 3 : ℤ) * pairsWide 930 eigenCrossLitP34N3 +
      (gramNodeWeight 34 4 : ℤ) * pairsWide 930 eigenCrossLitP34N4 +
      (gramNodeWeight 34 5 : ℤ) * pairsWide 930 eigenCrossLitP34N5 +
      (gramNodeWeight 34 6 : ℤ) * pairsWide 930 eigenCrossLitP34N6 +
      (gramNodeWeight 34 7 : ℤ) * pairsWide 930 eigenCrossLitP34N7 +
      (gramNodeWeight 34 8 : ℤ) * pairsWide 930 eigenCrossLitP34N8 +
      (gramNodeWeight 34 9 : ℤ) * pairsWide 930 eigenCrossLitP34N9 +
      (gramNodeWeight 34 10 : ℤ) * pairsWide 930 eigenCrossLitP34N10 +
      (gramNodeWeight 34 11 : ℤ) * pairsWide 930 eigenCrossLitP34N11 +
      (gramNodeWeight 34 12 : ℤ) * pairsWide 930 eigenCrossLitP34N12 +
      (gramNodeWeight 34 13 : ℤ) * pairsWide 930 eigenCrossLitP34N13 +
      (gramNodeWeight 34 14 : ℤ) * pairsWide 930 eigenCrossLitP34N14 +
      (gramNodeWeight 34 15 : ℤ) * pairsWide 930 eigenCrossLitP34N15 +
      (gramNodeWeight 34 16 : ℤ) * pairsWide 930 eigenCrossLitP34N16 +
      (gramNodeWeight 34 17 : ℤ) * pairsWide 930 eigenCrossLitP34N17 +
      (gramNodeWeight 34 18 : ℤ) * pairsWide 930 eigenCrossLitP34N18 +
      (gramNodeWeight 34 19 : ℤ) * pairsWide 930 eigenCrossLitP34N19 +
      (gramNodeWeight 34 20 : ℤ) * pairsWide 930 eigenCrossLitP34N20 +
      (gramNodeWeight 34 21 : ℤ) * pairsWide 930 eigenCrossLitP34N21 +
      (gramNodeWeight 34 22 : ℤ) * pairsWide 930 eigenCrossLitP34N22 +
      (gramNodeWeight 34 23 : ℤ) * pairsWide 930 eigenCrossLitP34N23 +
      (gramNodeWeight 34 24 : ℤ) * pairsWide 930 eigenCrossLitP34N24 +
      (gramNodeWeight 34 25 : ℤ) * pairsWide 930 eigenCrossLitP34N25 +
      (gramNodeWeight 34 26 : ℤ) * pairsWide 930 eigenCrossLitP34N26 +
      (gramNodeWeight 34 27 : ℤ) * pairsWide 930 eigenCrossLitP34N27 +
      (gramNodeWeight 34 28 : ℤ) * pairsWide 930 eigenCrossLitP34N28 +
      (gramNodeWeight 34 29 : ℤ) * pairsWide 930 eigenCrossLitP34N29 +
      (gramNodeWeight 34 30 : ℤ) * pairsWide 930 eigenCrossLitP34N30 +
      (gramNodeWeight 34 31 : ℤ) * pairsWide 930 eigenCrossLitP34N31 +
      zBias 256 930))

/-- The literal of panel `34` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP34 :
    (eigenCrossPanelLitP34 : ℤ) = eigenCrossPanelSum 34 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP34 : ℤ) =
      (gramNodeWeight 34 0 : ℤ) * pairsWide 930 eigenCrossLitP34N0 +
      (gramNodeWeight 34 1 : ℤ) * pairsWide 930 eigenCrossLitP34N1 +
      (gramNodeWeight 34 2 : ℤ) * pairsWide 930 eigenCrossLitP34N2 +
      (gramNodeWeight 34 3 : ℤ) * pairsWide 930 eigenCrossLitP34N3 +
      (gramNodeWeight 34 4 : ℤ) * pairsWide 930 eigenCrossLitP34N4 +
      (gramNodeWeight 34 5 : ℤ) * pairsWide 930 eigenCrossLitP34N5 +
      (gramNodeWeight 34 6 : ℤ) * pairsWide 930 eigenCrossLitP34N6 +
      (gramNodeWeight 34 7 : ℤ) * pairsWide 930 eigenCrossLitP34N7 +
      (gramNodeWeight 34 8 : ℤ) * pairsWide 930 eigenCrossLitP34N8 +
      (gramNodeWeight 34 9 : ℤ) * pairsWide 930 eigenCrossLitP34N9 +
      (gramNodeWeight 34 10 : ℤ) * pairsWide 930 eigenCrossLitP34N10 +
      (gramNodeWeight 34 11 : ℤ) * pairsWide 930 eigenCrossLitP34N11 +
      (gramNodeWeight 34 12 : ℤ) * pairsWide 930 eigenCrossLitP34N12 +
      (gramNodeWeight 34 13 : ℤ) * pairsWide 930 eigenCrossLitP34N13 +
      (gramNodeWeight 34 14 : ℤ) * pairsWide 930 eigenCrossLitP34N14 +
      (gramNodeWeight 34 15 : ℤ) * pairsWide 930 eigenCrossLitP34N15 +
      (gramNodeWeight 34 16 : ℤ) * pairsWide 930 eigenCrossLitP34N16 +
      (gramNodeWeight 34 17 : ℤ) * pairsWide 930 eigenCrossLitP34N17 +
      (gramNodeWeight 34 18 : ℤ) * pairsWide 930 eigenCrossLitP34N18 +
      (gramNodeWeight 34 19 : ℤ) * pairsWide 930 eigenCrossLitP34N19 +
      (gramNodeWeight 34 20 : ℤ) * pairsWide 930 eigenCrossLitP34N20 +
      (gramNodeWeight 34 21 : ℤ) * pairsWide 930 eigenCrossLitP34N21 +
      (gramNodeWeight 34 22 : ℤ) * pairsWide 930 eigenCrossLitP34N22 +
      (gramNodeWeight 34 23 : ℤ) * pairsWide 930 eigenCrossLitP34N23 +
      (gramNodeWeight 34 24 : ℤ) * pairsWide 930 eigenCrossLitP34N24 +
      (gramNodeWeight 34 25 : ℤ) * pairsWide 930 eigenCrossLitP34N25 +
      (gramNodeWeight 34 26 : ℤ) * pairsWide 930 eigenCrossLitP34N26 +
      (gramNodeWeight 34 27 : ℤ) * pairsWide 930 eigenCrossLitP34N27 +
      (gramNodeWeight 34 28 : ℤ) * pairsWide 930 eigenCrossLitP34N28 +
      (gramNodeWeight 34 29 : ℤ) * pairsWide 930 eigenCrossLitP34N29 +
      (gramNodeWeight 34 30 : ℤ) * pairsWide 930 eigenCrossLitP34N30 +
      (gramNodeWeight 34 31 : ℤ) * pairsWide 930 eigenCrossLitP34N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP34 : ℤ) =
          (gramNodeWeight 34 0 : ℤ) * pairsWide 930 eigenCrossLitP34N0 +
          (gramNodeWeight 34 1 : ℤ) * pairsWide 930 eigenCrossLitP34N1 +
          (gramNodeWeight 34 2 : ℤ) * pairsWide 930 eigenCrossLitP34N2 +
          (gramNodeWeight 34 3 : ℤ) * pairsWide 930 eigenCrossLitP34N3 +
          (gramNodeWeight 34 4 : ℤ) * pairsWide 930 eigenCrossLitP34N4 +
          (gramNodeWeight 34 5 : ℤ) * pairsWide 930 eigenCrossLitP34N5 +
          (gramNodeWeight 34 6 : ℤ) * pairsWide 930 eigenCrossLitP34N6 +
          (gramNodeWeight 34 7 : ℤ) * pairsWide 930 eigenCrossLitP34N7 +
          (gramNodeWeight 34 8 : ℤ) * pairsWide 930 eigenCrossLitP34N8 +
          (gramNodeWeight 34 9 : ℤ) * pairsWide 930 eigenCrossLitP34N9 +
          (gramNodeWeight 34 10 : ℤ) * pairsWide 930 eigenCrossLitP34N10 +
          (gramNodeWeight 34 11 : ℤ) * pairsWide 930 eigenCrossLitP34N11 +
          (gramNodeWeight 34 12 : ℤ) * pairsWide 930 eigenCrossLitP34N12 +
          (gramNodeWeight 34 13 : ℤ) * pairsWide 930 eigenCrossLitP34N13 +
          (gramNodeWeight 34 14 : ℤ) * pairsWide 930 eigenCrossLitP34N14 +
          (gramNodeWeight 34 15 : ℤ) * pairsWide 930 eigenCrossLitP34N15 +
          (gramNodeWeight 34 16 : ℤ) * pairsWide 930 eigenCrossLitP34N16 +
          (gramNodeWeight 34 17 : ℤ) * pairsWide 930 eigenCrossLitP34N17 +
          (gramNodeWeight 34 18 : ℤ) * pairsWide 930 eigenCrossLitP34N18 +
          (gramNodeWeight 34 19 : ℤ) * pairsWide 930 eigenCrossLitP34N19 +
          (gramNodeWeight 34 20 : ℤ) * pairsWide 930 eigenCrossLitP34N20 +
          (gramNodeWeight 34 21 : ℤ) * pairsWide 930 eigenCrossLitP34N21 +
          (gramNodeWeight 34 22 : ℤ) * pairsWide 930 eigenCrossLitP34N22 +
          (gramNodeWeight 34 23 : ℤ) * pairsWide 930 eigenCrossLitP34N23 +
          (gramNodeWeight 34 24 : ℤ) * pairsWide 930 eigenCrossLitP34N24 +
          (gramNodeWeight 34 25 : ℤ) * pairsWide 930 eigenCrossLitP34N25 +
          (gramNodeWeight 34 26 : ℤ) * pairsWide 930 eigenCrossLitP34N26 +
          (gramNodeWeight 34 27 : ℤ) * pairsWide 930 eigenCrossLitP34N27 +
          (gramNodeWeight 34 28 : ℤ) * pairsWide 930 eigenCrossLitP34N28 +
          (gramNodeWeight 34 29 : ℤ) * pairsWide 930 eigenCrossLitP34N29 +
          (gramNodeWeight 34 30 : ℤ) * pairsWide 930 eigenCrossLitP34N30 +
          (gramNodeWeight 34 31 : ℤ) * pairsWide 930 eigenCrossLitP34N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP34N0.1, eigenCrossP34N1.1, eigenCrossP34N2.1,
    eigenCrossP34N3.1, eigenCrossP34N4.1, eigenCrossP34N5.1,
    eigenCrossP34N6.1, eigenCrossP34N7.1, eigenCrossP34N8.1,
    eigenCrossP34N9.1, eigenCrossP34N10.1, eigenCrossP34N11.1,
    eigenCrossP34N12.1, eigenCrossP34N13.1, eigenCrossP34N14.1,
    eigenCrossP34N15.1, eigenCrossP34N16.1, eigenCrossP34N17.1,
    eigenCrossP34N18.1, eigenCrossP34N19.1, eigenCrossP34N20.1,
    eigenCrossP34N21.1, eigenCrossP34N22.1, eigenCrossP34N23.1,
    eigenCrossP34N24.1, eigenCrossP34N25.1, eigenCrossP34N26.1,
    eigenCrossP34N27.1, eigenCrossP34N28.1, eigenCrossP34N29.1,
    eigenCrossP34N30.1, eigenCrossP34N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
