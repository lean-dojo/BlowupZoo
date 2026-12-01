/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P11A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P11B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P11A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P11B

/-!
# The kernel of the block of the eigenfunction on panel `11`

## Motivation

What do the `32` nodes of panel `11` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP11`, `eigenCrossAbsP11` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP11`, `eigenCrossPanelP11` (one example): the literal is
  `eigenCrossPanelSum 11` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P11A.lean` and `P11B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `11` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP11 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 11 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP11N0, eigenCrossFlagP11N1, eigenCrossFlagP11N2,
    eigenCrossFlagP11N3, eigenCrossFlagP11N4, eigenCrossFlagP11N5,
    eigenCrossFlagP11N6, eigenCrossFlagP11N7, eigenCrossFlagP11N8,
    eigenCrossFlagP11N9, eigenCrossFlagP11N10, eigenCrossFlagP11N11,
    eigenCrossFlagP11N12, eigenCrossFlagP11N13, eigenCrossFlagP11N14,
    eigenCrossFlagP11N15, eigenCrossFlagP11N16, eigenCrossFlagP11N17,
    eigenCrossFlagP11N18, eigenCrossFlagP11N19, eigenCrossFlagP11N20,
    eigenCrossFlagP11N21, eigenCrossFlagP11N22, eigenCrossFlagP11N23,
    eigenCrossFlagP11N24, eigenCrossFlagP11N25, eigenCrossFlagP11N26,
    eigenCrossFlagP11N27, eigenCrossFlagP11N28, eigenCrossFlagP11N29,
    eigenCrossFlagP11N30, eigenCrossFlagP11N31]

/-- At all `32` nodes of panel `11` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP11 : ∀ i < 32, eigenCrossAbsOk 11 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP11N0.2, eigenCrossP11N1.2, eigenCrossP11N2.2,
    eigenCrossP11N3.2, eigenCrossP11N4.2, eigenCrossP11N5.2,
    eigenCrossP11N6.2, eigenCrossP11N7.2, eigenCrossP11N8.2,
    eigenCrossP11N9.2, eigenCrossP11N10.2, eigenCrossP11N11.2,
    eigenCrossP11N12.2, eigenCrossP11N13.2, eigenCrossP11N14.2,
    eigenCrossP11N15.2, eigenCrossP11N16.2, eigenCrossP11N17.2,
    eigenCrossP11N18.2, eigenCrossP11N19.2, eigenCrossP11N20.2,
    eigenCrossP11N21.2, eigenCrossP11N22.2, eigenCrossP11N23.2,
    eigenCrossP11N24.2, eigenCrossP11N25.2, eigenCrossP11N26.2,
    eigenCrossP11N27.2, eigenCrossP11N28.2, eigenCrossP11N29.2,
    eigenCrossP11N30.2, eigenCrossP11N31.2]

/-- The pair rows of the `32` nodes of panel `11` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP11 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 11 0 : ℤ) * pairsWide 930 eigenCrossLitP11N0 +
      (gramNodeWeight 11 1 : ℤ) * pairsWide 930 eigenCrossLitP11N1 +
      (gramNodeWeight 11 2 : ℤ) * pairsWide 930 eigenCrossLitP11N2 +
      (gramNodeWeight 11 3 : ℤ) * pairsWide 930 eigenCrossLitP11N3 +
      (gramNodeWeight 11 4 : ℤ) * pairsWide 930 eigenCrossLitP11N4 +
      (gramNodeWeight 11 5 : ℤ) * pairsWide 930 eigenCrossLitP11N5 +
      (gramNodeWeight 11 6 : ℤ) * pairsWide 930 eigenCrossLitP11N6 +
      (gramNodeWeight 11 7 : ℤ) * pairsWide 930 eigenCrossLitP11N7 +
      (gramNodeWeight 11 8 : ℤ) * pairsWide 930 eigenCrossLitP11N8 +
      (gramNodeWeight 11 9 : ℤ) * pairsWide 930 eigenCrossLitP11N9 +
      (gramNodeWeight 11 10 : ℤ) * pairsWide 930 eigenCrossLitP11N10 +
      (gramNodeWeight 11 11 : ℤ) * pairsWide 930 eigenCrossLitP11N11 +
      (gramNodeWeight 11 12 : ℤ) * pairsWide 930 eigenCrossLitP11N12 +
      (gramNodeWeight 11 13 : ℤ) * pairsWide 930 eigenCrossLitP11N13 +
      (gramNodeWeight 11 14 : ℤ) * pairsWide 930 eigenCrossLitP11N14 +
      (gramNodeWeight 11 15 : ℤ) * pairsWide 930 eigenCrossLitP11N15 +
      (gramNodeWeight 11 16 : ℤ) * pairsWide 930 eigenCrossLitP11N16 +
      (gramNodeWeight 11 17 : ℤ) * pairsWide 930 eigenCrossLitP11N17 +
      (gramNodeWeight 11 18 : ℤ) * pairsWide 930 eigenCrossLitP11N18 +
      (gramNodeWeight 11 19 : ℤ) * pairsWide 930 eigenCrossLitP11N19 +
      (gramNodeWeight 11 20 : ℤ) * pairsWide 930 eigenCrossLitP11N20 +
      (gramNodeWeight 11 21 : ℤ) * pairsWide 930 eigenCrossLitP11N21 +
      (gramNodeWeight 11 22 : ℤ) * pairsWide 930 eigenCrossLitP11N22 +
      (gramNodeWeight 11 23 : ℤ) * pairsWide 930 eigenCrossLitP11N23 +
      (gramNodeWeight 11 24 : ℤ) * pairsWide 930 eigenCrossLitP11N24 +
      (gramNodeWeight 11 25 : ℤ) * pairsWide 930 eigenCrossLitP11N25 +
      (gramNodeWeight 11 26 : ℤ) * pairsWide 930 eigenCrossLitP11N26 +
      (gramNodeWeight 11 27 : ℤ) * pairsWide 930 eigenCrossLitP11N27 +
      (gramNodeWeight 11 28 : ℤ) * pairsWide 930 eigenCrossLitP11N28 +
      (gramNodeWeight 11 29 : ℤ) * pairsWide 930 eigenCrossLitP11N29 +
      (gramNodeWeight 11 30 : ℤ) * pairsWide 930 eigenCrossLitP11N30 +
      (gramNodeWeight 11 31 : ℤ) * pairsWide 930 eigenCrossLitP11N31 +
      zBias 256 930))

/-- The literal of panel `11` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP11 :
    (eigenCrossPanelLitP11 : ℤ) = eigenCrossPanelSum 11 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP11 : ℤ) =
      (gramNodeWeight 11 0 : ℤ) * pairsWide 930 eigenCrossLitP11N0 +
      (gramNodeWeight 11 1 : ℤ) * pairsWide 930 eigenCrossLitP11N1 +
      (gramNodeWeight 11 2 : ℤ) * pairsWide 930 eigenCrossLitP11N2 +
      (gramNodeWeight 11 3 : ℤ) * pairsWide 930 eigenCrossLitP11N3 +
      (gramNodeWeight 11 4 : ℤ) * pairsWide 930 eigenCrossLitP11N4 +
      (gramNodeWeight 11 5 : ℤ) * pairsWide 930 eigenCrossLitP11N5 +
      (gramNodeWeight 11 6 : ℤ) * pairsWide 930 eigenCrossLitP11N6 +
      (gramNodeWeight 11 7 : ℤ) * pairsWide 930 eigenCrossLitP11N7 +
      (gramNodeWeight 11 8 : ℤ) * pairsWide 930 eigenCrossLitP11N8 +
      (gramNodeWeight 11 9 : ℤ) * pairsWide 930 eigenCrossLitP11N9 +
      (gramNodeWeight 11 10 : ℤ) * pairsWide 930 eigenCrossLitP11N10 +
      (gramNodeWeight 11 11 : ℤ) * pairsWide 930 eigenCrossLitP11N11 +
      (gramNodeWeight 11 12 : ℤ) * pairsWide 930 eigenCrossLitP11N12 +
      (gramNodeWeight 11 13 : ℤ) * pairsWide 930 eigenCrossLitP11N13 +
      (gramNodeWeight 11 14 : ℤ) * pairsWide 930 eigenCrossLitP11N14 +
      (gramNodeWeight 11 15 : ℤ) * pairsWide 930 eigenCrossLitP11N15 +
      (gramNodeWeight 11 16 : ℤ) * pairsWide 930 eigenCrossLitP11N16 +
      (gramNodeWeight 11 17 : ℤ) * pairsWide 930 eigenCrossLitP11N17 +
      (gramNodeWeight 11 18 : ℤ) * pairsWide 930 eigenCrossLitP11N18 +
      (gramNodeWeight 11 19 : ℤ) * pairsWide 930 eigenCrossLitP11N19 +
      (gramNodeWeight 11 20 : ℤ) * pairsWide 930 eigenCrossLitP11N20 +
      (gramNodeWeight 11 21 : ℤ) * pairsWide 930 eigenCrossLitP11N21 +
      (gramNodeWeight 11 22 : ℤ) * pairsWide 930 eigenCrossLitP11N22 +
      (gramNodeWeight 11 23 : ℤ) * pairsWide 930 eigenCrossLitP11N23 +
      (gramNodeWeight 11 24 : ℤ) * pairsWide 930 eigenCrossLitP11N24 +
      (gramNodeWeight 11 25 : ℤ) * pairsWide 930 eigenCrossLitP11N25 +
      (gramNodeWeight 11 26 : ℤ) * pairsWide 930 eigenCrossLitP11N26 +
      (gramNodeWeight 11 27 : ℤ) * pairsWide 930 eigenCrossLitP11N27 +
      (gramNodeWeight 11 28 : ℤ) * pairsWide 930 eigenCrossLitP11N28 +
      (gramNodeWeight 11 29 : ℤ) * pairsWide 930 eigenCrossLitP11N29 +
      (gramNodeWeight 11 30 : ℤ) * pairsWide 930 eigenCrossLitP11N30 +
      (gramNodeWeight 11 31 : ℤ) * pairsWide 930 eigenCrossLitP11N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP11 : ℤ) =
          (gramNodeWeight 11 0 : ℤ) * pairsWide 930 eigenCrossLitP11N0 +
          (gramNodeWeight 11 1 : ℤ) * pairsWide 930 eigenCrossLitP11N1 +
          (gramNodeWeight 11 2 : ℤ) * pairsWide 930 eigenCrossLitP11N2 +
          (gramNodeWeight 11 3 : ℤ) * pairsWide 930 eigenCrossLitP11N3 +
          (gramNodeWeight 11 4 : ℤ) * pairsWide 930 eigenCrossLitP11N4 +
          (gramNodeWeight 11 5 : ℤ) * pairsWide 930 eigenCrossLitP11N5 +
          (gramNodeWeight 11 6 : ℤ) * pairsWide 930 eigenCrossLitP11N6 +
          (gramNodeWeight 11 7 : ℤ) * pairsWide 930 eigenCrossLitP11N7 +
          (gramNodeWeight 11 8 : ℤ) * pairsWide 930 eigenCrossLitP11N8 +
          (gramNodeWeight 11 9 : ℤ) * pairsWide 930 eigenCrossLitP11N9 +
          (gramNodeWeight 11 10 : ℤ) * pairsWide 930 eigenCrossLitP11N10 +
          (gramNodeWeight 11 11 : ℤ) * pairsWide 930 eigenCrossLitP11N11 +
          (gramNodeWeight 11 12 : ℤ) * pairsWide 930 eigenCrossLitP11N12 +
          (gramNodeWeight 11 13 : ℤ) * pairsWide 930 eigenCrossLitP11N13 +
          (gramNodeWeight 11 14 : ℤ) * pairsWide 930 eigenCrossLitP11N14 +
          (gramNodeWeight 11 15 : ℤ) * pairsWide 930 eigenCrossLitP11N15 +
          (gramNodeWeight 11 16 : ℤ) * pairsWide 930 eigenCrossLitP11N16 +
          (gramNodeWeight 11 17 : ℤ) * pairsWide 930 eigenCrossLitP11N17 +
          (gramNodeWeight 11 18 : ℤ) * pairsWide 930 eigenCrossLitP11N18 +
          (gramNodeWeight 11 19 : ℤ) * pairsWide 930 eigenCrossLitP11N19 +
          (gramNodeWeight 11 20 : ℤ) * pairsWide 930 eigenCrossLitP11N20 +
          (gramNodeWeight 11 21 : ℤ) * pairsWide 930 eigenCrossLitP11N21 +
          (gramNodeWeight 11 22 : ℤ) * pairsWide 930 eigenCrossLitP11N22 +
          (gramNodeWeight 11 23 : ℤ) * pairsWide 930 eigenCrossLitP11N23 +
          (gramNodeWeight 11 24 : ℤ) * pairsWide 930 eigenCrossLitP11N24 +
          (gramNodeWeight 11 25 : ℤ) * pairsWide 930 eigenCrossLitP11N25 +
          (gramNodeWeight 11 26 : ℤ) * pairsWide 930 eigenCrossLitP11N26 +
          (gramNodeWeight 11 27 : ℤ) * pairsWide 930 eigenCrossLitP11N27 +
          (gramNodeWeight 11 28 : ℤ) * pairsWide 930 eigenCrossLitP11N28 +
          (gramNodeWeight 11 29 : ℤ) * pairsWide 930 eigenCrossLitP11N29 +
          (gramNodeWeight 11 30 : ℤ) * pairsWide 930 eigenCrossLitP11N30 +
          (gramNodeWeight 11 31 : ℤ) * pairsWide 930 eigenCrossLitP11N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP11N0.1, eigenCrossP11N1.1, eigenCrossP11N2.1,
    eigenCrossP11N3.1, eigenCrossP11N4.1, eigenCrossP11N5.1,
    eigenCrossP11N6.1, eigenCrossP11N7.1, eigenCrossP11N8.1,
    eigenCrossP11N9.1, eigenCrossP11N10.1, eigenCrossP11N11.1,
    eigenCrossP11N12.1, eigenCrossP11N13.1, eigenCrossP11N14.1,
    eigenCrossP11N15.1, eigenCrossP11N16.1, eigenCrossP11N17.1,
    eigenCrossP11N18.1, eigenCrossP11N19.1, eigenCrossP11N20.1,
    eigenCrossP11N21.1, eigenCrossP11N22.1, eigenCrossP11N23.1,
    eigenCrossP11N24.1, eigenCrossP11N25.1, eigenCrossP11N26.1,
    eigenCrossP11N27.1, eigenCrossP11N28.1, eigenCrossP11N29.1,
    eigenCrossP11N30.1, eigenCrossP11N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
