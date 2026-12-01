/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P24A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P24B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P24A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P24B

/-!
# The kernel of the block of the eigenfunction on panel `24`

## Motivation

What do the `32` nodes of panel `24` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP24`, `eigenCrossAbsP24` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP24`, `eigenCrossPanelP24` (one example): the literal is
  `eigenCrossPanelSum 24` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P24A.lean` and `P24B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `24` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP24 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 24 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP24N0, eigenCrossFlagP24N1, eigenCrossFlagP24N2,
    eigenCrossFlagP24N3, eigenCrossFlagP24N4, eigenCrossFlagP24N5,
    eigenCrossFlagP24N6, eigenCrossFlagP24N7, eigenCrossFlagP24N8,
    eigenCrossFlagP24N9, eigenCrossFlagP24N10, eigenCrossFlagP24N11,
    eigenCrossFlagP24N12, eigenCrossFlagP24N13, eigenCrossFlagP24N14,
    eigenCrossFlagP24N15, eigenCrossFlagP24N16, eigenCrossFlagP24N17,
    eigenCrossFlagP24N18, eigenCrossFlagP24N19, eigenCrossFlagP24N20,
    eigenCrossFlagP24N21, eigenCrossFlagP24N22, eigenCrossFlagP24N23,
    eigenCrossFlagP24N24, eigenCrossFlagP24N25, eigenCrossFlagP24N26,
    eigenCrossFlagP24N27, eigenCrossFlagP24N28, eigenCrossFlagP24N29,
    eigenCrossFlagP24N30, eigenCrossFlagP24N31]

/-- At all `32` nodes of panel `24` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP24 : ∀ i < 32, eigenCrossAbsOk 24 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP24N0.2, eigenCrossP24N1.2, eigenCrossP24N2.2,
    eigenCrossP24N3.2, eigenCrossP24N4.2, eigenCrossP24N5.2,
    eigenCrossP24N6.2, eigenCrossP24N7.2, eigenCrossP24N8.2,
    eigenCrossP24N9.2, eigenCrossP24N10.2, eigenCrossP24N11.2,
    eigenCrossP24N12.2, eigenCrossP24N13.2, eigenCrossP24N14.2,
    eigenCrossP24N15.2, eigenCrossP24N16.2, eigenCrossP24N17.2,
    eigenCrossP24N18.2, eigenCrossP24N19.2, eigenCrossP24N20.2,
    eigenCrossP24N21.2, eigenCrossP24N22.2, eigenCrossP24N23.2,
    eigenCrossP24N24.2, eigenCrossP24N25.2, eigenCrossP24N26.2,
    eigenCrossP24N27.2, eigenCrossP24N28.2, eigenCrossP24N29.2,
    eigenCrossP24N30.2, eigenCrossP24N31.2]

/-- The pair rows of the `32` nodes of panel `24` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP24 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 24 0 : ℤ) * pairsWide 930 eigenCrossLitP24N0 +
      (gramNodeWeight 24 1 : ℤ) * pairsWide 930 eigenCrossLitP24N1 +
      (gramNodeWeight 24 2 : ℤ) * pairsWide 930 eigenCrossLitP24N2 +
      (gramNodeWeight 24 3 : ℤ) * pairsWide 930 eigenCrossLitP24N3 +
      (gramNodeWeight 24 4 : ℤ) * pairsWide 930 eigenCrossLitP24N4 +
      (gramNodeWeight 24 5 : ℤ) * pairsWide 930 eigenCrossLitP24N5 +
      (gramNodeWeight 24 6 : ℤ) * pairsWide 930 eigenCrossLitP24N6 +
      (gramNodeWeight 24 7 : ℤ) * pairsWide 930 eigenCrossLitP24N7 +
      (gramNodeWeight 24 8 : ℤ) * pairsWide 930 eigenCrossLitP24N8 +
      (gramNodeWeight 24 9 : ℤ) * pairsWide 930 eigenCrossLitP24N9 +
      (gramNodeWeight 24 10 : ℤ) * pairsWide 930 eigenCrossLitP24N10 +
      (gramNodeWeight 24 11 : ℤ) * pairsWide 930 eigenCrossLitP24N11 +
      (gramNodeWeight 24 12 : ℤ) * pairsWide 930 eigenCrossLitP24N12 +
      (gramNodeWeight 24 13 : ℤ) * pairsWide 930 eigenCrossLitP24N13 +
      (gramNodeWeight 24 14 : ℤ) * pairsWide 930 eigenCrossLitP24N14 +
      (gramNodeWeight 24 15 : ℤ) * pairsWide 930 eigenCrossLitP24N15 +
      (gramNodeWeight 24 16 : ℤ) * pairsWide 930 eigenCrossLitP24N16 +
      (gramNodeWeight 24 17 : ℤ) * pairsWide 930 eigenCrossLitP24N17 +
      (gramNodeWeight 24 18 : ℤ) * pairsWide 930 eigenCrossLitP24N18 +
      (gramNodeWeight 24 19 : ℤ) * pairsWide 930 eigenCrossLitP24N19 +
      (gramNodeWeight 24 20 : ℤ) * pairsWide 930 eigenCrossLitP24N20 +
      (gramNodeWeight 24 21 : ℤ) * pairsWide 930 eigenCrossLitP24N21 +
      (gramNodeWeight 24 22 : ℤ) * pairsWide 930 eigenCrossLitP24N22 +
      (gramNodeWeight 24 23 : ℤ) * pairsWide 930 eigenCrossLitP24N23 +
      (gramNodeWeight 24 24 : ℤ) * pairsWide 930 eigenCrossLitP24N24 +
      (gramNodeWeight 24 25 : ℤ) * pairsWide 930 eigenCrossLitP24N25 +
      (gramNodeWeight 24 26 : ℤ) * pairsWide 930 eigenCrossLitP24N26 +
      (gramNodeWeight 24 27 : ℤ) * pairsWide 930 eigenCrossLitP24N27 +
      (gramNodeWeight 24 28 : ℤ) * pairsWide 930 eigenCrossLitP24N28 +
      (gramNodeWeight 24 29 : ℤ) * pairsWide 930 eigenCrossLitP24N29 +
      (gramNodeWeight 24 30 : ℤ) * pairsWide 930 eigenCrossLitP24N30 +
      (gramNodeWeight 24 31 : ℤ) * pairsWide 930 eigenCrossLitP24N31 +
      zBias 256 930))

/-- The literal of panel `24` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP24 :
    (eigenCrossPanelLitP24 : ℤ) = eigenCrossPanelSum 24 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP24 : ℤ) =
      (gramNodeWeight 24 0 : ℤ) * pairsWide 930 eigenCrossLitP24N0 +
      (gramNodeWeight 24 1 : ℤ) * pairsWide 930 eigenCrossLitP24N1 +
      (gramNodeWeight 24 2 : ℤ) * pairsWide 930 eigenCrossLitP24N2 +
      (gramNodeWeight 24 3 : ℤ) * pairsWide 930 eigenCrossLitP24N3 +
      (gramNodeWeight 24 4 : ℤ) * pairsWide 930 eigenCrossLitP24N4 +
      (gramNodeWeight 24 5 : ℤ) * pairsWide 930 eigenCrossLitP24N5 +
      (gramNodeWeight 24 6 : ℤ) * pairsWide 930 eigenCrossLitP24N6 +
      (gramNodeWeight 24 7 : ℤ) * pairsWide 930 eigenCrossLitP24N7 +
      (gramNodeWeight 24 8 : ℤ) * pairsWide 930 eigenCrossLitP24N8 +
      (gramNodeWeight 24 9 : ℤ) * pairsWide 930 eigenCrossLitP24N9 +
      (gramNodeWeight 24 10 : ℤ) * pairsWide 930 eigenCrossLitP24N10 +
      (gramNodeWeight 24 11 : ℤ) * pairsWide 930 eigenCrossLitP24N11 +
      (gramNodeWeight 24 12 : ℤ) * pairsWide 930 eigenCrossLitP24N12 +
      (gramNodeWeight 24 13 : ℤ) * pairsWide 930 eigenCrossLitP24N13 +
      (gramNodeWeight 24 14 : ℤ) * pairsWide 930 eigenCrossLitP24N14 +
      (gramNodeWeight 24 15 : ℤ) * pairsWide 930 eigenCrossLitP24N15 +
      (gramNodeWeight 24 16 : ℤ) * pairsWide 930 eigenCrossLitP24N16 +
      (gramNodeWeight 24 17 : ℤ) * pairsWide 930 eigenCrossLitP24N17 +
      (gramNodeWeight 24 18 : ℤ) * pairsWide 930 eigenCrossLitP24N18 +
      (gramNodeWeight 24 19 : ℤ) * pairsWide 930 eigenCrossLitP24N19 +
      (gramNodeWeight 24 20 : ℤ) * pairsWide 930 eigenCrossLitP24N20 +
      (gramNodeWeight 24 21 : ℤ) * pairsWide 930 eigenCrossLitP24N21 +
      (gramNodeWeight 24 22 : ℤ) * pairsWide 930 eigenCrossLitP24N22 +
      (gramNodeWeight 24 23 : ℤ) * pairsWide 930 eigenCrossLitP24N23 +
      (gramNodeWeight 24 24 : ℤ) * pairsWide 930 eigenCrossLitP24N24 +
      (gramNodeWeight 24 25 : ℤ) * pairsWide 930 eigenCrossLitP24N25 +
      (gramNodeWeight 24 26 : ℤ) * pairsWide 930 eigenCrossLitP24N26 +
      (gramNodeWeight 24 27 : ℤ) * pairsWide 930 eigenCrossLitP24N27 +
      (gramNodeWeight 24 28 : ℤ) * pairsWide 930 eigenCrossLitP24N28 +
      (gramNodeWeight 24 29 : ℤ) * pairsWide 930 eigenCrossLitP24N29 +
      (gramNodeWeight 24 30 : ℤ) * pairsWide 930 eigenCrossLitP24N30 +
      (gramNodeWeight 24 31 : ℤ) * pairsWide 930 eigenCrossLitP24N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP24 : ℤ) =
          (gramNodeWeight 24 0 : ℤ) * pairsWide 930 eigenCrossLitP24N0 +
          (gramNodeWeight 24 1 : ℤ) * pairsWide 930 eigenCrossLitP24N1 +
          (gramNodeWeight 24 2 : ℤ) * pairsWide 930 eigenCrossLitP24N2 +
          (gramNodeWeight 24 3 : ℤ) * pairsWide 930 eigenCrossLitP24N3 +
          (gramNodeWeight 24 4 : ℤ) * pairsWide 930 eigenCrossLitP24N4 +
          (gramNodeWeight 24 5 : ℤ) * pairsWide 930 eigenCrossLitP24N5 +
          (gramNodeWeight 24 6 : ℤ) * pairsWide 930 eigenCrossLitP24N6 +
          (gramNodeWeight 24 7 : ℤ) * pairsWide 930 eigenCrossLitP24N7 +
          (gramNodeWeight 24 8 : ℤ) * pairsWide 930 eigenCrossLitP24N8 +
          (gramNodeWeight 24 9 : ℤ) * pairsWide 930 eigenCrossLitP24N9 +
          (gramNodeWeight 24 10 : ℤ) * pairsWide 930 eigenCrossLitP24N10 +
          (gramNodeWeight 24 11 : ℤ) * pairsWide 930 eigenCrossLitP24N11 +
          (gramNodeWeight 24 12 : ℤ) * pairsWide 930 eigenCrossLitP24N12 +
          (gramNodeWeight 24 13 : ℤ) * pairsWide 930 eigenCrossLitP24N13 +
          (gramNodeWeight 24 14 : ℤ) * pairsWide 930 eigenCrossLitP24N14 +
          (gramNodeWeight 24 15 : ℤ) * pairsWide 930 eigenCrossLitP24N15 +
          (gramNodeWeight 24 16 : ℤ) * pairsWide 930 eigenCrossLitP24N16 +
          (gramNodeWeight 24 17 : ℤ) * pairsWide 930 eigenCrossLitP24N17 +
          (gramNodeWeight 24 18 : ℤ) * pairsWide 930 eigenCrossLitP24N18 +
          (gramNodeWeight 24 19 : ℤ) * pairsWide 930 eigenCrossLitP24N19 +
          (gramNodeWeight 24 20 : ℤ) * pairsWide 930 eigenCrossLitP24N20 +
          (gramNodeWeight 24 21 : ℤ) * pairsWide 930 eigenCrossLitP24N21 +
          (gramNodeWeight 24 22 : ℤ) * pairsWide 930 eigenCrossLitP24N22 +
          (gramNodeWeight 24 23 : ℤ) * pairsWide 930 eigenCrossLitP24N23 +
          (gramNodeWeight 24 24 : ℤ) * pairsWide 930 eigenCrossLitP24N24 +
          (gramNodeWeight 24 25 : ℤ) * pairsWide 930 eigenCrossLitP24N25 +
          (gramNodeWeight 24 26 : ℤ) * pairsWide 930 eigenCrossLitP24N26 +
          (gramNodeWeight 24 27 : ℤ) * pairsWide 930 eigenCrossLitP24N27 +
          (gramNodeWeight 24 28 : ℤ) * pairsWide 930 eigenCrossLitP24N28 +
          (gramNodeWeight 24 29 : ℤ) * pairsWide 930 eigenCrossLitP24N29 +
          (gramNodeWeight 24 30 : ℤ) * pairsWide 930 eigenCrossLitP24N30 +
          (gramNodeWeight 24 31 : ℤ) * pairsWide 930 eigenCrossLitP24N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP24N0.1, eigenCrossP24N1.1, eigenCrossP24N2.1,
    eigenCrossP24N3.1, eigenCrossP24N4.1, eigenCrossP24N5.1,
    eigenCrossP24N6.1, eigenCrossP24N7.1, eigenCrossP24N8.1,
    eigenCrossP24N9.1, eigenCrossP24N10.1, eigenCrossP24N11.1,
    eigenCrossP24N12.1, eigenCrossP24N13.1, eigenCrossP24N14.1,
    eigenCrossP24N15.1, eigenCrossP24N16.1, eigenCrossP24N17.1,
    eigenCrossP24N18.1, eigenCrossP24N19.1, eigenCrossP24N20.1,
    eigenCrossP24N21.1, eigenCrossP24N22.1, eigenCrossP24N23.1,
    eigenCrossP24N24.1, eigenCrossP24N25.1, eigenCrossP24N26.1,
    eigenCrossP24N27.1, eigenCrossP24N28.1, eigenCrossP24N29.1,
    eigenCrossP24N30.1, eigenCrossP24N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
