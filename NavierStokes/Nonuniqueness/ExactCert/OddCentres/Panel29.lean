/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P29A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P29B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P29A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P29B

/-!
# The kernel of the block of the eigenfunction on panel `29`

## Motivation

What do the `32` nodes of panel `29` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP29`, `eigenCrossAbsP29` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP29`, `eigenCrossPanelP29` (one example): the literal is
  `eigenCrossPanelSum 29` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P29A.lean` and `P29B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `29` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP29 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 29 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP29N0, eigenCrossFlagP29N1, eigenCrossFlagP29N2,
    eigenCrossFlagP29N3, eigenCrossFlagP29N4, eigenCrossFlagP29N5,
    eigenCrossFlagP29N6, eigenCrossFlagP29N7, eigenCrossFlagP29N8,
    eigenCrossFlagP29N9, eigenCrossFlagP29N10, eigenCrossFlagP29N11,
    eigenCrossFlagP29N12, eigenCrossFlagP29N13, eigenCrossFlagP29N14,
    eigenCrossFlagP29N15, eigenCrossFlagP29N16, eigenCrossFlagP29N17,
    eigenCrossFlagP29N18, eigenCrossFlagP29N19, eigenCrossFlagP29N20,
    eigenCrossFlagP29N21, eigenCrossFlagP29N22, eigenCrossFlagP29N23,
    eigenCrossFlagP29N24, eigenCrossFlagP29N25, eigenCrossFlagP29N26,
    eigenCrossFlagP29N27, eigenCrossFlagP29N28, eigenCrossFlagP29N29,
    eigenCrossFlagP29N30, eigenCrossFlagP29N31]

/-- At all `32` nodes of panel `29` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP29 : ∀ i < 32, eigenCrossAbsOk 29 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP29N0.2, eigenCrossP29N1.2, eigenCrossP29N2.2,
    eigenCrossP29N3.2, eigenCrossP29N4.2, eigenCrossP29N5.2,
    eigenCrossP29N6.2, eigenCrossP29N7.2, eigenCrossP29N8.2,
    eigenCrossP29N9.2, eigenCrossP29N10.2, eigenCrossP29N11.2,
    eigenCrossP29N12.2, eigenCrossP29N13.2, eigenCrossP29N14.2,
    eigenCrossP29N15.2, eigenCrossP29N16.2, eigenCrossP29N17.2,
    eigenCrossP29N18.2, eigenCrossP29N19.2, eigenCrossP29N20.2,
    eigenCrossP29N21.2, eigenCrossP29N22.2, eigenCrossP29N23.2,
    eigenCrossP29N24.2, eigenCrossP29N25.2, eigenCrossP29N26.2,
    eigenCrossP29N27.2, eigenCrossP29N28.2, eigenCrossP29N29.2,
    eigenCrossP29N30.2, eigenCrossP29N31.2]

/-- The pair rows of the `32` nodes of panel `29` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP29 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 29 0 : ℤ) * pairsWide 930 eigenCrossLitP29N0 +
      (gramNodeWeight 29 1 : ℤ) * pairsWide 930 eigenCrossLitP29N1 +
      (gramNodeWeight 29 2 : ℤ) * pairsWide 930 eigenCrossLitP29N2 +
      (gramNodeWeight 29 3 : ℤ) * pairsWide 930 eigenCrossLitP29N3 +
      (gramNodeWeight 29 4 : ℤ) * pairsWide 930 eigenCrossLitP29N4 +
      (gramNodeWeight 29 5 : ℤ) * pairsWide 930 eigenCrossLitP29N5 +
      (gramNodeWeight 29 6 : ℤ) * pairsWide 930 eigenCrossLitP29N6 +
      (gramNodeWeight 29 7 : ℤ) * pairsWide 930 eigenCrossLitP29N7 +
      (gramNodeWeight 29 8 : ℤ) * pairsWide 930 eigenCrossLitP29N8 +
      (gramNodeWeight 29 9 : ℤ) * pairsWide 930 eigenCrossLitP29N9 +
      (gramNodeWeight 29 10 : ℤ) * pairsWide 930 eigenCrossLitP29N10 +
      (gramNodeWeight 29 11 : ℤ) * pairsWide 930 eigenCrossLitP29N11 +
      (gramNodeWeight 29 12 : ℤ) * pairsWide 930 eigenCrossLitP29N12 +
      (gramNodeWeight 29 13 : ℤ) * pairsWide 930 eigenCrossLitP29N13 +
      (gramNodeWeight 29 14 : ℤ) * pairsWide 930 eigenCrossLitP29N14 +
      (gramNodeWeight 29 15 : ℤ) * pairsWide 930 eigenCrossLitP29N15 +
      (gramNodeWeight 29 16 : ℤ) * pairsWide 930 eigenCrossLitP29N16 +
      (gramNodeWeight 29 17 : ℤ) * pairsWide 930 eigenCrossLitP29N17 +
      (gramNodeWeight 29 18 : ℤ) * pairsWide 930 eigenCrossLitP29N18 +
      (gramNodeWeight 29 19 : ℤ) * pairsWide 930 eigenCrossLitP29N19 +
      (gramNodeWeight 29 20 : ℤ) * pairsWide 930 eigenCrossLitP29N20 +
      (gramNodeWeight 29 21 : ℤ) * pairsWide 930 eigenCrossLitP29N21 +
      (gramNodeWeight 29 22 : ℤ) * pairsWide 930 eigenCrossLitP29N22 +
      (gramNodeWeight 29 23 : ℤ) * pairsWide 930 eigenCrossLitP29N23 +
      (gramNodeWeight 29 24 : ℤ) * pairsWide 930 eigenCrossLitP29N24 +
      (gramNodeWeight 29 25 : ℤ) * pairsWide 930 eigenCrossLitP29N25 +
      (gramNodeWeight 29 26 : ℤ) * pairsWide 930 eigenCrossLitP29N26 +
      (gramNodeWeight 29 27 : ℤ) * pairsWide 930 eigenCrossLitP29N27 +
      (gramNodeWeight 29 28 : ℤ) * pairsWide 930 eigenCrossLitP29N28 +
      (gramNodeWeight 29 29 : ℤ) * pairsWide 930 eigenCrossLitP29N29 +
      (gramNodeWeight 29 30 : ℤ) * pairsWide 930 eigenCrossLitP29N30 +
      (gramNodeWeight 29 31 : ℤ) * pairsWide 930 eigenCrossLitP29N31 +
      zBias 256 930))

/-- The literal of panel `29` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP29 :
    (eigenCrossPanelLitP29 : ℤ) = eigenCrossPanelSum 29 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP29 : ℤ) =
      (gramNodeWeight 29 0 : ℤ) * pairsWide 930 eigenCrossLitP29N0 +
      (gramNodeWeight 29 1 : ℤ) * pairsWide 930 eigenCrossLitP29N1 +
      (gramNodeWeight 29 2 : ℤ) * pairsWide 930 eigenCrossLitP29N2 +
      (gramNodeWeight 29 3 : ℤ) * pairsWide 930 eigenCrossLitP29N3 +
      (gramNodeWeight 29 4 : ℤ) * pairsWide 930 eigenCrossLitP29N4 +
      (gramNodeWeight 29 5 : ℤ) * pairsWide 930 eigenCrossLitP29N5 +
      (gramNodeWeight 29 6 : ℤ) * pairsWide 930 eigenCrossLitP29N6 +
      (gramNodeWeight 29 7 : ℤ) * pairsWide 930 eigenCrossLitP29N7 +
      (gramNodeWeight 29 8 : ℤ) * pairsWide 930 eigenCrossLitP29N8 +
      (gramNodeWeight 29 9 : ℤ) * pairsWide 930 eigenCrossLitP29N9 +
      (gramNodeWeight 29 10 : ℤ) * pairsWide 930 eigenCrossLitP29N10 +
      (gramNodeWeight 29 11 : ℤ) * pairsWide 930 eigenCrossLitP29N11 +
      (gramNodeWeight 29 12 : ℤ) * pairsWide 930 eigenCrossLitP29N12 +
      (gramNodeWeight 29 13 : ℤ) * pairsWide 930 eigenCrossLitP29N13 +
      (gramNodeWeight 29 14 : ℤ) * pairsWide 930 eigenCrossLitP29N14 +
      (gramNodeWeight 29 15 : ℤ) * pairsWide 930 eigenCrossLitP29N15 +
      (gramNodeWeight 29 16 : ℤ) * pairsWide 930 eigenCrossLitP29N16 +
      (gramNodeWeight 29 17 : ℤ) * pairsWide 930 eigenCrossLitP29N17 +
      (gramNodeWeight 29 18 : ℤ) * pairsWide 930 eigenCrossLitP29N18 +
      (gramNodeWeight 29 19 : ℤ) * pairsWide 930 eigenCrossLitP29N19 +
      (gramNodeWeight 29 20 : ℤ) * pairsWide 930 eigenCrossLitP29N20 +
      (gramNodeWeight 29 21 : ℤ) * pairsWide 930 eigenCrossLitP29N21 +
      (gramNodeWeight 29 22 : ℤ) * pairsWide 930 eigenCrossLitP29N22 +
      (gramNodeWeight 29 23 : ℤ) * pairsWide 930 eigenCrossLitP29N23 +
      (gramNodeWeight 29 24 : ℤ) * pairsWide 930 eigenCrossLitP29N24 +
      (gramNodeWeight 29 25 : ℤ) * pairsWide 930 eigenCrossLitP29N25 +
      (gramNodeWeight 29 26 : ℤ) * pairsWide 930 eigenCrossLitP29N26 +
      (gramNodeWeight 29 27 : ℤ) * pairsWide 930 eigenCrossLitP29N27 +
      (gramNodeWeight 29 28 : ℤ) * pairsWide 930 eigenCrossLitP29N28 +
      (gramNodeWeight 29 29 : ℤ) * pairsWide 930 eigenCrossLitP29N29 +
      (gramNodeWeight 29 30 : ℤ) * pairsWide 930 eigenCrossLitP29N30 +
      (gramNodeWeight 29 31 : ℤ) * pairsWide 930 eigenCrossLitP29N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP29 : ℤ) =
          (gramNodeWeight 29 0 : ℤ) * pairsWide 930 eigenCrossLitP29N0 +
          (gramNodeWeight 29 1 : ℤ) * pairsWide 930 eigenCrossLitP29N1 +
          (gramNodeWeight 29 2 : ℤ) * pairsWide 930 eigenCrossLitP29N2 +
          (gramNodeWeight 29 3 : ℤ) * pairsWide 930 eigenCrossLitP29N3 +
          (gramNodeWeight 29 4 : ℤ) * pairsWide 930 eigenCrossLitP29N4 +
          (gramNodeWeight 29 5 : ℤ) * pairsWide 930 eigenCrossLitP29N5 +
          (gramNodeWeight 29 6 : ℤ) * pairsWide 930 eigenCrossLitP29N6 +
          (gramNodeWeight 29 7 : ℤ) * pairsWide 930 eigenCrossLitP29N7 +
          (gramNodeWeight 29 8 : ℤ) * pairsWide 930 eigenCrossLitP29N8 +
          (gramNodeWeight 29 9 : ℤ) * pairsWide 930 eigenCrossLitP29N9 +
          (gramNodeWeight 29 10 : ℤ) * pairsWide 930 eigenCrossLitP29N10 +
          (gramNodeWeight 29 11 : ℤ) * pairsWide 930 eigenCrossLitP29N11 +
          (gramNodeWeight 29 12 : ℤ) * pairsWide 930 eigenCrossLitP29N12 +
          (gramNodeWeight 29 13 : ℤ) * pairsWide 930 eigenCrossLitP29N13 +
          (gramNodeWeight 29 14 : ℤ) * pairsWide 930 eigenCrossLitP29N14 +
          (gramNodeWeight 29 15 : ℤ) * pairsWide 930 eigenCrossLitP29N15 +
          (gramNodeWeight 29 16 : ℤ) * pairsWide 930 eigenCrossLitP29N16 +
          (gramNodeWeight 29 17 : ℤ) * pairsWide 930 eigenCrossLitP29N17 +
          (gramNodeWeight 29 18 : ℤ) * pairsWide 930 eigenCrossLitP29N18 +
          (gramNodeWeight 29 19 : ℤ) * pairsWide 930 eigenCrossLitP29N19 +
          (gramNodeWeight 29 20 : ℤ) * pairsWide 930 eigenCrossLitP29N20 +
          (gramNodeWeight 29 21 : ℤ) * pairsWide 930 eigenCrossLitP29N21 +
          (gramNodeWeight 29 22 : ℤ) * pairsWide 930 eigenCrossLitP29N22 +
          (gramNodeWeight 29 23 : ℤ) * pairsWide 930 eigenCrossLitP29N23 +
          (gramNodeWeight 29 24 : ℤ) * pairsWide 930 eigenCrossLitP29N24 +
          (gramNodeWeight 29 25 : ℤ) * pairsWide 930 eigenCrossLitP29N25 +
          (gramNodeWeight 29 26 : ℤ) * pairsWide 930 eigenCrossLitP29N26 +
          (gramNodeWeight 29 27 : ℤ) * pairsWide 930 eigenCrossLitP29N27 +
          (gramNodeWeight 29 28 : ℤ) * pairsWide 930 eigenCrossLitP29N28 +
          (gramNodeWeight 29 29 : ℤ) * pairsWide 930 eigenCrossLitP29N29 +
          (gramNodeWeight 29 30 : ℤ) * pairsWide 930 eigenCrossLitP29N30 +
          (gramNodeWeight 29 31 : ℤ) * pairsWide 930 eigenCrossLitP29N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP29N0.1, eigenCrossP29N1.1, eigenCrossP29N2.1,
    eigenCrossP29N3.1, eigenCrossP29N4.1, eigenCrossP29N5.1,
    eigenCrossP29N6.1, eigenCrossP29N7.1, eigenCrossP29N8.1,
    eigenCrossP29N9.1, eigenCrossP29N10.1, eigenCrossP29N11.1,
    eigenCrossP29N12.1, eigenCrossP29N13.1, eigenCrossP29N14.1,
    eigenCrossP29N15.1, eigenCrossP29N16.1, eigenCrossP29N17.1,
    eigenCrossP29N18.1, eigenCrossP29N19.1, eigenCrossP29N20.1,
    eigenCrossP29N21.1, eigenCrossP29N22.1, eigenCrossP29N23.1,
    eigenCrossP29N24.1, eigenCrossP29N25.1, eigenCrossP29N26.1,
    eigenCrossP29N27.1, eigenCrossP29N28.1, eigenCrossP29N29.1,
    eigenCrossP29N30.1, eigenCrossP29N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
