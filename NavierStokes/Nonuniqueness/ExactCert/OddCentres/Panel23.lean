/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P23A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P23B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P23A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P23B

/-!
# The kernel of the block of the eigenfunction on panel `23`

## Motivation

What do the `32` nodes of panel `23` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP23`, `eigenCrossAbsP23` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP23`, `eigenCrossPanelP23` (one example): the literal is
  `eigenCrossPanelSum 23` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P23A.lean` and `P23B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `23` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP23 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 23 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP23N0, eigenCrossFlagP23N1, eigenCrossFlagP23N2,
    eigenCrossFlagP23N3, eigenCrossFlagP23N4, eigenCrossFlagP23N5,
    eigenCrossFlagP23N6, eigenCrossFlagP23N7, eigenCrossFlagP23N8,
    eigenCrossFlagP23N9, eigenCrossFlagP23N10, eigenCrossFlagP23N11,
    eigenCrossFlagP23N12, eigenCrossFlagP23N13, eigenCrossFlagP23N14,
    eigenCrossFlagP23N15, eigenCrossFlagP23N16, eigenCrossFlagP23N17,
    eigenCrossFlagP23N18, eigenCrossFlagP23N19, eigenCrossFlagP23N20,
    eigenCrossFlagP23N21, eigenCrossFlagP23N22, eigenCrossFlagP23N23,
    eigenCrossFlagP23N24, eigenCrossFlagP23N25, eigenCrossFlagP23N26,
    eigenCrossFlagP23N27, eigenCrossFlagP23N28, eigenCrossFlagP23N29,
    eigenCrossFlagP23N30, eigenCrossFlagP23N31]

/-- At all `32` nodes of panel `23` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP23 : ∀ i < 32, eigenCrossAbsOk 23 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP23N0.2, eigenCrossP23N1.2, eigenCrossP23N2.2,
    eigenCrossP23N3.2, eigenCrossP23N4.2, eigenCrossP23N5.2,
    eigenCrossP23N6.2, eigenCrossP23N7.2, eigenCrossP23N8.2,
    eigenCrossP23N9.2, eigenCrossP23N10.2, eigenCrossP23N11.2,
    eigenCrossP23N12.2, eigenCrossP23N13.2, eigenCrossP23N14.2,
    eigenCrossP23N15.2, eigenCrossP23N16.2, eigenCrossP23N17.2,
    eigenCrossP23N18.2, eigenCrossP23N19.2, eigenCrossP23N20.2,
    eigenCrossP23N21.2, eigenCrossP23N22.2, eigenCrossP23N23.2,
    eigenCrossP23N24.2, eigenCrossP23N25.2, eigenCrossP23N26.2,
    eigenCrossP23N27.2, eigenCrossP23N28.2, eigenCrossP23N29.2,
    eigenCrossP23N30.2, eigenCrossP23N31.2]

/-- The pair rows of the `32` nodes of panel `23` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP23 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 23 0 : ℤ) * pairsWide 930 eigenCrossLitP23N0 +
      (gramNodeWeight 23 1 : ℤ) * pairsWide 930 eigenCrossLitP23N1 +
      (gramNodeWeight 23 2 : ℤ) * pairsWide 930 eigenCrossLitP23N2 +
      (gramNodeWeight 23 3 : ℤ) * pairsWide 930 eigenCrossLitP23N3 +
      (gramNodeWeight 23 4 : ℤ) * pairsWide 930 eigenCrossLitP23N4 +
      (gramNodeWeight 23 5 : ℤ) * pairsWide 930 eigenCrossLitP23N5 +
      (gramNodeWeight 23 6 : ℤ) * pairsWide 930 eigenCrossLitP23N6 +
      (gramNodeWeight 23 7 : ℤ) * pairsWide 930 eigenCrossLitP23N7 +
      (gramNodeWeight 23 8 : ℤ) * pairsWide 930 eigenCrossLitP23N8 +
      (gramNodeWeight 23 9 : ℤ) * pairsWide 930 eigenCrossLitP23N9 +
      (gramNodeWeight 23 10 : ℤ) * pairsWide 930 eigenCrossLitP23N10 +
      (gramNodeWeight 23 11 : ℤ) * pairsWide 930 eigenCrossLitP23N11 +
      (gramNodeWeight 23 12 : ℤ) * pairsWide 930 eigenCrossLitP23N12 +
      (gramNodeWeight 23 13 : ℤ) * pairsWide 930 eigenCrossLitP23N13 +
      (gramNodeWeight 23 14 : ℤ) * pairsWide 930 eigenCrossLitP23N14 +
      (gramNodeWeight 23 15 : ℤ) * pairsWide 930 eigenCrossLitP23N15 +
      (gramNodeWeight 23 16 : ℤ) * pairsWide 930 eigenCrossLitP23N16 +
      (gramNodeWeight 23 17 : ℤ) * pairsWide 930 eigenCrossLitP23N17 +
      (gramNodeWeight 23 18 : ℤ) * pairsWide 930 eigenCrossLitP23N18 +
      (gramNodeWeight 23 19 : ℤ) * pairsWide 930 eigenCrossLitP23N19 +
      (gramNodeWeight 23 20 : ℤ) * pairsWide 930 eigenCrossLitP23N20 +
      (gramNodeWeight 23 21 : ℤ) * pairsWide 930 eigenCrossLitP23N21 +
      (gramNodeWeight 23 22 : ℤ) * pairsWide 930 eigenCrossLitP23N22 +
      (gramNodeWeight 23 23 : ℤ) * pairsWide 930 eigenCrossLitP23N23 +
      (gramNodeWeight 23 24 : ℤ) * pairsWide 930 eigenCrossLitP23N24 +
      (gramNodeWeight 23 25 : ℤ) * pairsWide 930 eigenCrossLitP23N25 +
      (gramNodeWeight 23 26 : ℤ) * pairsWide 930 eigenCrossLitP23N26 +
      (gramNodeWeight 23 27 : ℤ) * pairsWide 930 eigenCrossLitP23N27 +
      (gramNodeWeight 23 28 : ℤ) * pairsWide 930 eigenCrossLitP23N28 +
      (gramNodeWeight 23 29 : ℤ) * pairsWide 930 eigenCrossLitP23N29 +
      (gramNodeWeight 23 30 : ℤ) * pairsWide 930 eigenCrossLitP23N30 +
      (gramNodeWeight 23 31 : ℤ) * pairsWide 930 eigenCrossLitP23N31 +
      zBias 256 930))

/-- The literal of panel `23` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP23 :
    (eigenCrossPanelLitP23 : ℤ) = eigenCrossPanelSum 23 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP23 : ℤ) =
      (gramNodeWeight 23 0 : ℤ) * pairsWide 930 eigenCrossLitP23N0 +
      (gramNodeWeight 23 1 : ℤ) * pairsWide 930 eigenCrossLitP23N1 +
      (gramNodeWeight 23 2 : ℤ) * pairsWide 930 eigenCrossLitP23N2 +
      (gramNodeWeight 23 3 : ℤ) * pairsWide 930 eigenCrossLitP23N3 +
      (gramNodeWeight 23 4 : ℤ) * pairsWide 930 eigenCrossLitP23N4 +
      (gramNodeWeight 23 5 : ℤ) * pairsWide 930 eigenCrossLitP23N5 +
      (gramNodeWeight 23 6 : ℤ) * pairsWide 930 eigenCrossLitP23N6 +
      (gramNodeWeight 23 7 : ℤ) * pairsWide 930 eigenCrossLitP23N7 +
      (gramNodeWeight 23 8 : ℤ) * pairsWide 930 eigenCrossLitP23N8 +
      (gramNodeWeight 23 9 : ℤ) * pairsWide 930 eigenCrossLitP23N9 +
      (gramNodeWeight 23 10 : ℤ) * pairsWide 930 eigenCrossLitP23N10 +
      (gramNodeWeight 23 11 : ℤ) * pairsWide 930 eigenCrossLitP23N11 +
      (gramNodeWeight 23 12 : ℤ) * pairsWide 930 eigenCrossLitP23N12 +
      (gramNodeWeight 23 13 : ℤ) * pairsWide 930 eigenCrossLitP23N13 +
      (gramNodeWeight 23 14 : ℤ) * pairsWide 930 eigenCrossLitP23N14 +
      (gramNodeWeight 23 15 : ℤ) * pairsWide 930 eigenCrossLitP23N15 +
      (gramNodeWeight 23 16 : ℤ) * pairsWide 930 eigenCrossLitP23N16 +
      (gramNodeWeight 23 17 : ℤ) * pairsWide 930 eigenCrossLitP23N17 +
      (gramNodeWeight 23 18 : ℤ) * pairsWide 930 eigenCrossLitP23N18 +
      (gramNodeWeight 23 19 : ℤ) * pairsWide 930 eigenCrossLitP23N19 +
      (gramNodeWeight 23 20 : ℤ) * pairsWide 930 eigenCrossLitP23N20 +
      (gramNodeWeight 23 21 : ℤ) * pairsWide 930 eigenCrossLitP23N21 +
      (gramNodeWeight 23 22 : ℤ) * pairsWide 930 eigenCrossLitP23N22 +
      (gramNodeWeight 23 23 : ℤ) * pairsWide 930 eigenCrossLitP23N23 +
      (gramNodeWeight 23 24 : ℤ) * pairsWide 930 eigenCrossLitP23N24 +
      (gramNodeWeight 23 25 : ℤ) * pairsWide 930 eigenCrossLitP23N25 +
      (gramNodeWeight 23 26 : ℤ) * pairsWide 930 eigenCrossLitP23N26 +
      (gramNodeWeight 23 27 : ℤ) * pairsWide 930 eigenCrossLitP23N27 +
      (gramNodeWeight 23 28 : ℤ) * pairsWide 930 eigenCrossLitP23N28 +
      (gramNodeWeight 23 29 : ℤ) * pairsWide 930 eigenCrossLitP23N29 +
      (gramNodeWeight 23 30 : ℤ) * pairsWide 930 eigenCrossLitP23N30 +
      (gramNodeWeight 23 31 : ℤ) * pairsWide 930 eigenCrossLitP23N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP23 : ℤ) =
          (gramNodeWeight 23 0 : ℤ) * pairsWide 930 eigenCrossLitP23N0 +
          (gramNodeWeight 23 1 : ℤ) * pairsWide 930 eigenCrossLitP23N1 +
          (gramNodeWeight 23 2 : ℤ) * pairsWide 930 eigenCrossLitP23N2 +
          (gramNodeWeight 23 3 : ℤ) * pairsWide 930 eigenCrossLitP23N3 +
          (gramNodeWeight 23 4 : ℤ) * pairsWide 930 eigenCrossLitP23N4 +
          (gramNodeWeight 23 5 : ℤ) * pairsWide 930 eigenCrossLitP23N5 +
          (gramNodeWeight 23 6 : ℤ) * pairsWide 930 eigenCrossLitP23N6 +
          (gramNodeWeight 23 7 : ℤ) * pairsWide 930 eigenCrossLitP23N7 +
          (gramNodeWeight 23 8 : ℤ) * pairsWide 930 eigenCrossLitP23N8 +
          (gramNodeWeight 23 9 : ℤ) * pairsWide 930 eigenCrossLitP23N9 +
          (gramNodeWeight 23 10 : ℤ) * pairsWide 930 eigenCrossLitP23N10 +
          (gramNodeWeight 23 11 : ℤ) * pairsWide 930 eigenCrossLitP23N11 +
          (gramNodeWeight 23 12 : ℤ) * pairsWide 930 eigenCrossLitP23N12 +
          (gramNodeWeight 23 13 : ℤ) * pairsWide 930 eigenCrossLitP23N13 +
          (gramNodeWeight 23 14 : ℤ) * pairsWide 930 eigenCrossLitP23N14 +
          (gramNodeWeight 23 15 : ℤ) * pairsWide 930 eigenCrossLitP23N15 +
          (gramNodeWeight 23 16 : ℤ) * pairsWide 930 eigenCrossLitP23N16 +
          (gramNodeWeight 23 17 : ℤ) * pairsWide 930 eigenCrossLitP23N17 +
          (gramNodeWeight 23 18 : ℤ) * pairsWide 930 eigenCrossLitP23N18 +
          (gramNodeWeight 23 19 : ℤ) * pairsWide 930 eigenCrossLitP23N19 +
          (gramNodeWeight 23 20 : ℤ) * pairsWide 930 eigenCrossLitP23N20 +
          (gramNodeWeight 23 21 : ℤ) * pairsWide 930 eigenCrossLitP23N21 +
          (gramNodeWeight 23 22 : ℤ) * pairsWide 930 eigenCrossLitP23N22 +
          (gramNodeWeight 23 23 : ℤ) * pairsWide 930 eigenCrossLitP23N23 +
          (gramNodeWeight 23 24 : ℤ) * pairsWide 930 eigenCrossLitP23N24 +
          (gramNodeWeight 23 25 : ℤ) * pairsWide 930 eigenCrossLitP23N25 +
          (gramNodeWeight 23 26 : ℤ) * pairsWide 930 eigenCrossLitP23N26 +
          (gramNodeWeight 23 27 : ℤ) * pairsWide 930 eigenCrossLitP23N27 +
          (gramNodeWeight 23 28 : ℤ) * pairsWide 930 eigenCrossLitP23N28 +
          (gramNodeWeight 23 29 : ℤ) * pairsWide 930 eigenCrossLitP23N29 +
          (gramNodeWeight 23 30 : ℤ) * pairsWide 930 eigenCrossLitP23N30 +
          (gramNodeWeight 23 31 : ℤ) * pairsWide 930 eigenCrossLitP23N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP23N0.1, eigenCrossP23N1.1, eigenCrossP23N2.1,
    eigenCrossP23N3.1, eigenCrossP23N4.1, eigenCrossP23N5.1,
    eigenCrossP23N6.1, eigenCrossP23N7.1, eigenCrossP23N8.1,
    eigenCrossP23N9.1, eigenCrossP23N10.1, eigenCrossP23N11.1,
    eigenCrossP23N12.1, eigenCrossP23N13.1, eigenCrossP23N14.1,
    eigenCrossP23N15.1, eigenCrossP23N16.1, eigenCrossP23N17.1,
    eigenCrossP23N18.1, eigenCrossP23N19.1, eigenCrossP23N20.1,
    eigenCrossP23N21.1, eigenCrossP23N22.1, eigenCrossP23N23.1,
    eigenCrossP23N24.1, eigenCrossP23N25.1, eigenCrossP23N26.1,
    eigenCrossP23N27.1, eigenCrossP23N28.1, eigenCrossP23N29.1,
    eigenCrossP23N30.1, eigenCrossP23N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
