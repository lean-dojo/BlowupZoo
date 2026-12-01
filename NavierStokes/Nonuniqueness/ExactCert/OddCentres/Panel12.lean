/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P12A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P12B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P12A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P12B

/-!
# The kernel of the block of the eigenfunction on panel `12`

## Motivation

What do the `32` nodes of panel `12` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP12`, `eigenCrossAbsP12` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP12`, `eigenCrossPanelP12` (one example): the literal is
  `eigenCrossPanelSum 12` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P12A.lean` and `P12B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `12` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP12 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 12 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP12N0, eigenCrossFlagP12N1, eigenCrossFlagP12N2,
    eigenCrossFlagP12N3, eigenCrossFlagP12N4, eigenCrossFlagP12N5,
    eigenCrossFlagP12N6, eigenCrossFlagP12N7, eigenCrossFlagP12N8,
    eigenCrossFlagP12N9, eigenCrossFlagP12N10, eigenCrossFlagP12N11,
    eigenCrossFlagP12N12, eigenCrossFlagP12N13, eigenCrossFlagP12N14,
    eigenCrossFlagP12N15, eigenCrossFlagP12N16, eigenCrossFlagP12N17,
    eigenCrossFlagP12N18, eigenCrossFlagP12N19, eigenCrossFlagP12N20,
    eigenCrossFlagP12N21, eigenCrossFlagP12N22, eigenCrossFlagP12N23,
    eigenCrossFlagP12N24, eigenCrossFlagP12N25, eigenCrossFlagP12N26,
    eigenCrossFlagP12N27, eigenCrossFlagP12N28, eigenCrossFlagP12N29,
    eigenCrossFlagP12N30, eigenCrossFlagP12N31]

/-- At all `32` nodes of panel `12` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP12 : ∀ i < 32, eigenCrossAbsOk 12 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP12N0.2, eigenCrossP12N1.2, eigenCrossP12N2.2,
    eigenCrossP12N3.2, eigenCrossP12N4.2, eigenCrossP12N5.2,
    eigenCrossP12N6.2, eigenCrossP12N7.2, eigenCrossP12N8.2,
    eigenCrossP12N9.2, eigenCrossP12N10.2, eigenCrossP12N11.2,
    eigenCrossP12N12.2, eigenCrossP12N13.2, eigenCrossP12N14.2,
    eigenCrossP12N15.2, eigenCrossP12N16.2, eigenCrossP12N17.2,
    eigenCrossP12N18.2, eigenCrossP12N19.2, eigenCrossP12N20.2,
    eigenCrossP12N21.2, eigenCrossP12N22.2, eigenCrossP12N23.2,
    eigenCrossP12N24.2, eigenCrossP12N25.2, eigenCrossP12N26.2,
    eigenCrossP12N27.2, eigenCrossP12N28.2, eigenCrossP12N29.2,
    eigenCrossP12N30.2, eigenCrossP12N31.2]

/-- The pair rows of the `32` nodes of panel `12` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP12 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 12 0 : ℤ) * pairsWide 930 eigenCrossLitP12N0 +
      (gramNodeWeight 12 1 : ℤ) * pairsWide 930 eigenCrossLitP12N1 +
      (gramNodeWeight 12 2 : ℤ) * pairsWide 930 eigenCrossLitP12N2 +
      (gramNodeWeight 12 3 : ℤ) * pairsWide 930 eigenCrossLitP12N3 +
      (gramNodeWeight 12 4 : ℤ) * pairsWide 930 eigenCrossLitP12N4 +
      (gramNodeWeight 12 5 : ℤ) * pairsWide 930 eigenCrossLitP12N5 +
      (gramNodeWeight 12 6 : ℤ) * pairsWide 930 eigenCrossLitP12N6 +
      (gramNodeWeight 12 7 : ℤ) * pairsWide 930 eigenCrossLitP12N7 +
      (gramNodeWeight 12 8 : ℤ) * pairsWide 930 eigenCrossLitP12N8 +
      (gramNodeWeight 12 9 : ℤ) * pairsWide 930 eigenCrossLitP12N9 +
      (gramNodeWeight 12 10 : ℤ) * pairsWide 930 eigenCrossLitP12N10 +
      (gramNodeWeight 12 11 : ℤ) * pairsWide 930 eigenCrossLitP12N11 +
      (gramNodeWeight 12 12 : ℤ) * pairsWide 930 eigenCrossLitP12N12 +
      (gramNodeWeight 12 13 : ℤ) * pairsWide 930 eigenCrossLitP12N13 +
      (gramNodeWeight 12 14 : ℤ) * pairsWide 930 eigenCrossLitP12N14 +
      (gramNodeWeight 12 15 : ℤ) * pairsWide 930 eigenCrossLitP12N15 +
      (gramNodeWeight 12 16 : ℤ) * pairsWide 930 eigenCrossLitP12N16 +
      (gramNodeWeight 12 17 : ℤ) * pairsWide 930 eigenCrossLitP12N17 +
      (gramNodeWeight 12 18 : ℤ) * pairsWide 930 eigenCrossLitP12N18 +
      (gramNodeWeight 12 19 : ℤ) * pairsWide 930 eigenCrossLitP12N19 +
      (gramNodeWeight 12 20 : ℤ) * pairsWide 930 eigenCrossLitP12N20 +
      (gramNodeWeight 12 21 : ℤ) * pairsWide 930 eigenCrossLitP12N21 +
      (gramNodeWeight 12 22 : ℤ) * pairsWide 930 eigenCrossLitP12N22 +
      (gramNodeWeight 12 23 : ℤ) * pairsWide 930 eigenCrossLitP12N23 +
      (gramNodeWeight 12 24 : ℤ) * pairsWide 930 eigenCrossLitP12N24 +
      (gramNodeWeight 12 25 : ℤ) * pairsWide 930 eigenCrossLitP12N25 +
      (gramNodeWeight 12 26 : ℤ) * pairsWide 930 eigenCrossLitP12N26 +
      (gramNodeWeight 12 27 : ℤ) * pairsWide 930 eigenCrossLitP12N27 +
      (gramNodeWeight 12 28 : ℤ) * pairsWide 930 eigenCrossLitP12N28 +
      (gramNodeWeight 12 29 : ℤ) * pairsWide 930 eigenCrossLitP12N29 +
      (gramNodeWeight 12 30 : ℤ) * pairsWide 930 eigenCrossLitP12N30 +
      (gramNodeWeight 12 31 : ℤ) * pairsWide 930 eigenCrossLitP12N31 +
      zBias 256 930))

/-- The literal of panel `12` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP12 :
    (eigenCrossPanelLitP12 : ℤ) = eigenCrossPanelSum 12 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP12 : ℤ) =
      (gramNodeWeight 12 0 : ℤ) * pairsWide 930 eigenCrossLitP12N0 +
      (gramNodeWeight 12 1 : ℤ) * pairsWide 930 eigenCrossLitP12N1 +
      (gramNodeWeight 12 2 : ℤ) * pairsWide 930 eigenCrossLitP12N2 +
      (gramNodeWeight 12 3 : ℤ) * pairsWide 930 eigenCrossLitP12N3 +
      (gramNodeWeight 12 4 : ℤ) * pairsWide 930 eigenCrossLitP12N4 +
      (gramNodeWeight 12 5 : ℤ) * pairsWide 930 eigenCrossLitP12N5 +
      (gramNodeWeight 12 6 : ℤ) * pairsWide 930 eigenCrossLitP12N6 +
      (gramNodeWeight 12 7 : ℤ) * pairsWide 930 eigenCrossLitP12N7 +
      (gramNodeWeight 12 8 : ℤ) * pairsWide 930 eigenCrossLitP12N8 +
      (gramNodeWeight 12 9 : ℤ) * pairsWide 930 eigenCrossLitP12N9 +
      (gramNodeWeight 12 10 : ℤ) * pairsWide 930 eigenCrossLitP12N10 +
      (gramNodeWeight 12 11 : ℤ) * pairsWide 930 eigenCrossLitP12N11 +
      (gramNodeWeight 12 12 : ℤ) * pairsWide 930 eigenCrossLitP12N12 +
      (gramNodeWeight 12 13 : ℤ) * pairsWide 930 eigenCrossLitP12N13 +
      (gramNodeWeight 12 14 : ℤ) * pairsWide 930 eigenCrossLitP12N14 +
      (gramNodeWeight 12 15 : ℤ) * pairsWide 930 eigenCrossLitP12N15 +
      (gramNodeWeight 12 16 : ℤ) * pairsWide 930 eigenCrossLitP12N16 +
      (gramNodeWeight 12 17 : ℤ) * pairsWide 930 eigenCrossLitP12N17 +
      (gramNodeWeight 12 18 : ℤ) * pairsWide 930 eigenCrossLitP12N18 +
      (gramNodeWeight 12 19 : ℤ) * pairsWide 930 eigenCrossLitP12N19 +
      (gramNodeWeight 12 20 : ℤ) * pairsWide 930 eigenCrossLitP12N20 +
      (gramNodeWeight 12 21 : ℤ) * pairsWide 930 eigenCrossLitP12N21 +
      (gramNodeWeight 12 22 : ℤ) * pairsWide 930 eigenCrossLitP12N22 +
      (gramNodeWeight 12 23 : ℤ) * pairsWide 930 eigenCrossLitP12N23 +
      (gramNodeWeight 12 24 : ℤ) * pairsWide 930 eigenCrossLitP12N24 +
      (gramNodeWeight 12 25 : ℤ) * pairsWide 930 eigenCrossLitP12N25 +
      (gramNodeWeight 12 26 : ℤ) * pairsWide 930 eigenCrossLitP12N26 +
      (gramNodeWeight 12 27 : ℤ) * pairsWide 930 eigenCrossLitP12N27 +
      (gramNodeWeight 12 28 : ℤ) * pairsWide 930 eigenCrossLitP12N28 +
      (gramNodeWeight 12 29 : ℤ) * pairsWide 930 eigenCrossLitP12N29 +
      (gramNodeWeight 12 30 : ℤ) * pairsWide 930 eigenCrossLitP12N30 +
      (gramNodeWeight 12 31 : ℤ) * pairsWide 930 eigenCrossLitP12N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP12 : ℤ) =
          (gramNodeWeight 12 0 : ℤ) * pairsWide 930 eigenCrossLitP12N0 +
          (gramNodeWeight 12 1 : ℤ) * pairsWide 930 eigenCrossLitP12N1 +
          (gramNodeWeight 12 2 : ℤ) * pairsWide 930 eigenCrossLitP12N2 +
          (gramNodeWeight 12 3 : ℤ) * pairsWide 930 eigenCrossLitP12N3 +
          (gramNodeWeight 12 4 : ℤ) * pairsWide 930 eigenCrossLitP12N4 +
          (gramNodeWeight 12 5 : ℤ) * pairsWide 930 eigenCrossLitP12N5 +
          (gramNodeWeight 12 6 : ℤ) * pairsWide 930 eigenCrossLitP12N6 +
          (gramNodeWeight 12 7 : ℤ) * pairsWide 930 eigenCrossLitP12N7 +
          (gramNodeWeight 12 8 : ℤ) * pairsWide 930 eigenCrossLitP12N8 +
          (gramNodeWeight 12 9 : ℤ) * pairsWide 930 eigenCrossLitP12N9 +
          (gramNodeWeight 12 10 : ℤ) * pairsWide 930 eigenCrossLitP12N10 +
          (gramNodeWeight 12 11 : ℤ) * pairsWide 930 eigenCrossLitP12N11 +
          (gramNodeWeight 12 12 : ℤ) * pairsWide 930 eigenCrossLitP12N12 +
          (gramNodeWeight 12 13 : ℤ) * pairsWide 930 eigenCrossLitP12N13 +
          (gramNodeWeight 12 14 : ℤ) * pairsWide 930 eigenCrossLitP12N14 +
          (gramNodeWeight 12 15 : ℤ) * pairsWide 930 eigenCrossLitP12N15 +
          (gramNodeWeight 12 16 : ℤ) * pairsWide 930 eigenCrossLitP12N16 +
          (gramNodeWeight 12 17 : ℤ) * pairsWide 930 eigenCrossLitP12N17 +
          (gramNodeWeight 12 18 : ℤ) * pairsWide 930 eigenCrossLitP12N18 +
          (gramNodeWeight 12 19 : ℤ) * pairsWide 930 eigenCrossLitP12N19 +
          (gramNodeWeight 12 20 : ℤ) * pairsWide 930 eigenCrossLitP12N20 +
          (gramNodeWeight 12 21 : ℤ) * pairsWide 930 eigenCrossLitP12N21 +
          (gramNodeWeight 12 22 : ℤ) * pairsWide 930 eigenCrossLitP12N22 +
          (gramNodeWeight 12 23 : ℤ) * pairsWide 930 eigenCrossLitP12N23 +
          (gramNodeWeight 12 24 : ℤ) * pairsWide 930 eigenCrossLitP12N24 +
          (gramNodeWeight 12 25 : ℤ) * pairsWide 930 eigenCrossLitP12N25 +
          (gramNodeWeight 12 26 : ℤ) * pairsWide 930 eigenCrossLitP12N26 +
          (gramNodeWeight 12 27 : ℤ) * pairsWide 930 eigenCrossLitP12N27 +
          (gramNodeWeight 12 28 : ℤ) * pairsWide 930 eigenCrossLitP12N28 +
          (gramNodeWeight 12 29 : ℤ) * pairsWide 930 eigenCrossLitP12N29 +
          (gramNodeWeight 12 30 : ℤ) * pairsWide 930 eigenCrossLitP12N30 +
          (gramNodeWeight 12 31 : ℤ) * pairsWide 930 eigenCrossLitP12N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP12N0.1, eigenCrossP12N1.1, eigenCrossP12N2.1,
    eigenCrossP12N3.1, eigenCrossP12N4.1, eigenCrossP12N5.1,
    eigenCrossP12N6.1, eigenCrossP12N7.1, eigenCrossP12N8.1,
    eigenCrossP12N9.1, eigenCrossP12N10.1, eigenCrossP12N11.1,
    eigenCrossP12N12.1, eigenCrossP12N13.1, eigenCrossP12N14.1,
    eigenCrossP12N15.1, eigenCrossP12N16.1, eigenCrossP12N17.1,
    eigenCrossP12N18.1, eigenCrossP12N19.1, eigenCrossP12N20.1,
    eigenCrossP12N21.1, eigenCrossP12N22.1, eigenCrossP12N23.1,
    eigenCrossP12N24.1, eigenCrossP12N25.1, eigenCrossP12N26.1,
    eigenCrossP12N27.1, eigenCrossP12N28.1, eigenCrossP12N29.1,
    eigenCrossP12N30.1, eigenCrossP12N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
