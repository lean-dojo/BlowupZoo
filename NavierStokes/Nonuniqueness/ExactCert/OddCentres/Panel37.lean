/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P37A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P37B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P37A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P37B

/-!
# The kernel of the block of the eigenfunction on panel `37`

## Motivation

What do the `32` nodes of panel `37` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP37`, `eigenCrossAbsP37` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP37`, `eigenCrossPanelP37` (one example): the literal is
  `eigenCrossPanelSum 37` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P37A.lean` and `P37B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `37` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP37 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 37 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP37N0, eigenCrossFlagP37N1, eigenCrossFlagP37N2,
    eigenCrossFlagP37N3, eigenCrossFlagP37N4, eigenCrossFlagP37N5,
    eigenCrossFlagP37N6, eigenCrossFlagP37N7, eigenCrossFlagP37N8,
    eigenCrossFlagP37N9, eigenCrossFlagP37N10, eigenCrossFlagP37N11,
    eigenCrossFlagP37N12, eigenCrossFlagP37N13, eigenCrossFlagP37N14,
    eigenCrossFlagP37N15, eigenCrossFlagP37N16, eigenCrossFlagP37N17,
    eigenCrossFlagP37N18, eigenCrossFlagP37N19, eigenCrossFlagP37N20,
    eigenCrossFlagP37N21, eigenCrossFlagP37N22, eigenCrossFlagP37N23,
    eigenCrossFlagP37N24, eigenCrossFlagP37N25, eigenCrossFlagP37N26,
    eigenCrossFlagP37N27, eigenCrossFlagP37N28, eigenCrossFlagP37N29,
    eigenCrossFlagP37N30, eigenCrossFlagP37N31]

/-- At all `32` nodes of panel `37` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP37 : ∀ i < 32, eigenCrossAbsOk 37 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP37N0.2, eigenCrossP37N1.2, eigenCrossP37N2.2,
    eigenCrossP37N3.2, eigenCrossP37N4.2, eigenCrossP37N5.2,
    eigenCrossP37N6.2, eigenCrossP37N7.2, eigenCrossP37N8.2,
    eigenCrossP37N9.2, eigenCrossP37N10.2, eigenCrossP37N11.2,
    eigenCrossP37N12.2, eigenCrossP37N13.2, eigenCrossP37N14.2,
    eigenCrossP37N15.2, eigenCrossP37N16.2, eigenCrossP37N17.2,
    eigenCrossP37N18.2, eigenCrossP37N19.2, eigenCrossP37N20.2,
    eigenCrossP37N21.2, eigenCrossP37N22.2, eigenCrossP37N23.2,
    eigenCrossP37N24.2, eigenCrossP37N25.2, eigenCrossP37N26.2,
    eigenCrossP37N27.2, eigenCrossP37N28.2, eigenCrossP37N29.2,
    eigenCrossP37N30.2, eigenCrossP37N31.2]

/-- The pair rows of the `32` nodes of panel `37` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP37 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 37 0 : ℤ) * pairsWide 930 eigenCrossLitP37N0 +
      (gramNodeWeight 37 1 : ℤ) * pairsWide 930 eigenCrossLitP37N1 +
      (gramNodeWeight 37 2 : ℤ) * pairsWide 930 eigenCrossLitP37N2 +
      (gramNodeWeight 37 3 : ℤ) * pairsWide 930 eigenCrossLitP37N3 +
      (gramNodeWeight 37 4 : ℤ) * pairsWide 930 eigenCrossLitP37N4 +
      (gramNodeWeight 37 5 : ℤ) * pairsWide 930 eigenCrossLitP37N5 +
      (gramNodeWeight 37 6 : ℤ) * pairsWide 930 eigenCrossLitP37N6 +
      (gramNodeWeight 37 7 : ℤ) * pairsWide 930 eigenCrossLitP37N7 +
      (gramNodeWeight 37 8 : ℤ) * pairsWide 930 eigenCrossLitP37N8 +
      (gramNodeWeight 37 9 : ℤ) * pairsWide 930 eigenCrossLitP37N9 +
      (gramNodeWeight 37 10 : ℤ) * pairsWide 930 eigenCrossLitP37N10 +
      (gramNodeWeight 37 11 : ℤ) * pairsWide 930 eigenCrossLitP37N11 +
      (gramNodeWeight 37 12 : ℤ) * pairsWide 930 eigenCrossLitP37N12 +
      (gramNodeWeight 37 13 : ℤ) * pairsWide 930 eigenCrossLitP37N13 +
      (gramNodeWeight 37 14 : ℤ) * pairsWide 930 eigenCrossLitP37N14 +
      (gramNodeWeight 37 15 : ℤ) * pairsWide 930 eigenCrossLitP37N15 +
      (gramNodeWeight 37 16 : ℤ) * pairsWide 930 eigenCrossLitP37N16 +
      (gramNodeWeight 37 17 : ℤ) * pairsWide 930 eigenCrossLitP37N17 +
      (gramNodeWeight 37 18 : ℤ) * pairsWide 930 eigenCrossLitP37N18 +
      (gramNodeWeight 37 19 : ℤ) * pairsWide 930 eigenCrossLitP37N19 +
      (gramNodeWeight 37 20 : ℤ) * pairsWide 930 eigenCrossLitP37N20 +
      (gramNodeWeight 37 21 : ℤ) * pairsWide 930 eigenCrossLitP37N21 +
      (gramNodeWeight 37 22 : ℤ) * pairsWide 930 eigenCrossLitP37N22 +
      (gramNodeWeight 37 23 : ℤ) * pairsWide 930 eigenCrossLitP37N23 +
      (gramNodeWeight 37 24 : ℤ) * pairsWide 930 eigenCrossLitP37N24 +
      (gramNodeWeight 37 25 : ℤ) * pairsWide 930 eigenCrossLitP37N25 +
      (gramNodeWeight 37 26 : ℤ) * pairsWide 930 eigenCrossLitP37N26 +
      (gramNodeWeight 37 27 : ℤ) * pairsWide 930 eigenCrossLitP37N27 +
      (gramNodeWeight 37 28 : ℤ) * pairsWide 930 eigenCrossLitP37N28 +
      (gramNodeWeight 37 29 : ℤ) * pairsWide 930 eigenCrossLitP37N29 +
      (gramNodeWeight 37 30 : ℤ) * pairsWide 930 eigenCrossLitP37N30 +
      (gramNodeWeight 37 31 : ℤ) * pairsWide 930 eigenCrossLitP37N31 +
      zBias 256 930))

/-- The literal of panel `37` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP37 :
    (eigenCrossPanelLitP37 : ℤ) = eigenCrossPanelSum 37 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP37 : ℤ) =
      (gramNodeWeight 37 0 : ℤ) * pairsWide 930 eigenCrossLitP37N0 +
      (gramNodeWeight 37 1 : ℤ) * pairsWide 930 eigenCrossLitP37N1 +
      (gramNodeWeight 37 2 : ℤ) * pairsWide 930 eigenCrossLitP37N2 +
      (gramNodeWeight 37 3 : ℤ) * pairsWide 930 eigenCrossLitP37N3 +
      (gramNodeWeight 37 4 : ℤ) * pairsWide 930 eigenCrossLitP37N4 +
      (gramNodeWeight 37 5 : ℤ) * pairsWide 930 eigenCrossLitP37N5 +
      (gramNodeWeight 37 6 : ℤ) * pairsWide 930 eigenCrossLitP37N6 +
      (gramNodeWeight 37 7 : ℤ) * pairsWide 930 eigenCrossLitP37N7 +
      (gramNodeWeight 37 8 : ℤ) * pairsWide 930 eigenCrossLitP37N8 +
      (gramNodeWeight 37 9 : ℤ) * pairsWide 930 eigenCrossLitP37N9 +
      (gramNodeWeight 37 10 : ℤ) * pairsWide 930 eigenCrossLitP37N10 +
      (gramNodeWeight 37 11 : ℤ) * pairsWide 930 eigenCrossLitP37N11 +
      (gramNodeWeight 37 12 : ℤ) * pairsWide 930 eigenCrossLitP37N12 +
      (gramNodeWeight 37 13 : ℤ) * pairsWide 930 eigenCrossLitP37N13 +
      (gramNodeWeight 37 14 : ℤ) * pairsWide 930 eigenCrossLitP37N14 +
      (gramNodeWeight 37 15 : ℤ) * pairsWide 930 eigenCrossLitP37N15 +
      (gramNodeWeight 37 16 : ℤ) * pairsWide 930 eigenCrossLitP37N16 +
      (gramNodeWeight 37 17 : ℤ) * pairsWide 930 eigenCrossLitP37N17 +
      (gramNodeWeight 37 18 : ℤ) * pairsWide 930 eigenCrossLitP37N18 +
      (gramNodeWeight 37 19 : ℤ) * pairsWide 930 eigenCrossLitP37N19 +
      (gramNodeWeight 37 20 : ℤ) * pairsWide 930 eigenCrossLitP37N20 +
      (gramNodeWeight 37 21 : ℤ) * pairsWide 930 eigenCrossLitP37N21 +
      (gramNodeWeight 37 22 : ℤ) * pairsWide 930 eigenCrossLitP37N22 +
      (gramNodeWeight 37 23 : ℤ) * pairsWide 930 eigenCrossLitP37N23 +
      (gramNodeWeight 37 24 : ℤ) * pairsWide 930 eigenCrossLitP37N24 +
      (gramNodeWeight 37 25 : ℤ) * pairsWide 930 eigenCrossLitP37N25 +
      (gramNodeWeight 37 26 : ℤ) * pairsWide 930 eigenCrossLitP37N26 +
      (gramNodeWeight 37 27 : ℤ) * pairsWide 930 eigenCrossLitP37N27 +
      (gramNodeWeight 37 28 : ℤ) * pairsWide 930 eigenCrossLitP37N28 +
      (gramNodeWeight 37 29 : ℤ) * pairsWide 930 eigenCrossLitP37N29 +
      (gramNodeWeight 37 30 : ℤ) * pairsWide 930 eigenCrossLitP37N30 +
      (gramNodeWeight 37 31 : ℤ) * pairsWide 930 eigenCrossLitP37N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP37 : ℤ) =
          (gramNodeWeight 37 0 : ℤ) * pairsWide 930 eigenCrossLitP37N0 +
          (gramNodeWeight 37 1 : ℤ) * pairsWide 930 eigenCrossLitP37N1 +
          (gramNodeWeight 37 2 : ℤ) * pairsWide 930 eigenCrossLitP37N2 +
          (gramNodeWeight 37 3 : ℤ) * pairsWide 930 eigenCrossLitP37N3 +
          (gramNodeWeight 37 4 : ℤ) * pairsWide 930 eigenCrossLitP37N4 +
          (gramNodeWeight 37 5 : ℤ) * pairsWide 930 eigenCrossLitP37N5 +
          (gramNodeWeight 37 6 : ℤ) * pairsWide 930 eigenCrossLitP37N6 +
          (gramNodeWeight 37 7 : ℤ) * pairsWide 930 eigenCrossLitP37N7 +
          (gramNodeWeight 37 8 : ℤ) * pairsWide 930 eigenCrossLitP37N8 +
          (gramNodeWeight 37 9 : ℤ) * pairsWide 930 eigenCrossLitP37N9 +
          (gramNodeWeight 37 10 : ℤ) * pairsWide 930 eigenCrossLitP37N10 +
          (gramNodeWeight 37 11 : ℤ) * pairsWide 930 eigenCrossLitP37N11 +
          (gramNodeWeight 37 12 : ℤ) * pairsWide 930 eigenCrossLitP37N12 +
          (gramNodeWeight 37 13 : ℤ) * pairsWide 930 eigenCrossLitP37N13 +
          (gramNodeWeight 37 14 : ℤ) * pairsWide 930 eigenCrossLitP37N14 +
          (gramNodeWeight 37 15 : ℤ) * pairsWide 930 eigenCrossLitP37N15 +
          (gramNodeWeight 37 16 : ℤ) * pairsWide 930 eigenCrossLitP37N16 +
          (gramNodeWeight 37 17 : ℤ) * pairsWide 930 eigenCrossLitP37N17 +
          (gramNodeWeight 37 18 : ℤ) * pairsWide 930 eigenCrossLitP37N18 +
          (gramNodeWeight 37 19 : ℤ) * pairsWide 930 eigenCrossLitP37N19 +
          (gramNodeWeight 37 20 : ℤ) * pairsWide 930 eigenCrossLitP37N20 +
          (gramNodeWeight 37 21 : ℤ) * pairsWide 930 eigenCrossLitP37N21 +
          (gramNodeWeight 37 22 : ℤ) * pairsWide 930 eigenCrossLitP37N22 +
          (gramNodeWeight 37 23 : ℤ) * pairsWide 930 eigenCrossLitP37N23 +
          (gramNodeWeight 37 24 : ℤ) * pairsWide 930 eigenCrossLitP37N24 +
          (gramNodeWeight 37 25 : ℤ) * pairsWide 930 eigenCrossLitP37N25 +
          (gramNodeWeight 37 26 : ℤ) * pairsWide 930 eigenCrossLitP37N26 +
          (gramNodeWeight 37 27 : ℤ) * pairsWide 930 eigenCrossLitP37N27 +
          (gramNodeWeight 37 28 : ℤ) * pairsWide 930 eigenCrossLitP37N28 +
          (gramNodeWeight 37 29 : ℤ) * pairsWide 930 eigenCrossLitP37N29 +
          (gramNodeWeight 37 30 : ℤ) * pairsWide 930 eigenCrossLitP37N30 +
          (gramNodeWeight 37 31 : ℤ) * pairsWide 930 eigenCrossLitP37N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP37N0.1, eigenCrossP37N1.1, eigenCrossP37N2.1,
    eigenCrossP37N3.1, eigenCrossP37N4.1, eigenCrossP37N5.1,
    eigenCrossP37N6.1, eigenCrossP37N7.1, eigenCrossP37N8.1,
    eigenCrossP37N9.1, eigenCrossP37N10.1, eigenCrossP37N11.1,
    eigenCrossP37N12.1, eigenCrossP37N13.1, eigenCrossP37N14.1,
    eigenCrossP37N15.1, eigenCrossP37N16.1, eigenCrossP37N17.1,
    eigenCrossP37N18.1, eigenCrossP37N19.1, eigenCrossP37N20.1,
    eigenCrossP37N21.1, eigenCrossP37N22.1, eigenCrossP37N23.1,
    eigenCrossP37N24.1, eigenCrossP37N25.1, eigenCrossP37N26.1,
    eigenCrossP37N27.1, eigenCrossP37N28.1, eigenCrossP37N29.1,
    eigenCrossP37N30.1, eigenCrossP37N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
