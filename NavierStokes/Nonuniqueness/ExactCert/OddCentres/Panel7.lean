/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P7A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P7B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P7A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P7B

/-!
# The kernel of the block of the eigenfunction on panel `7`

## Motivation

What do the `32` nodes of panel `7` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP7`, `eigenCrossAbsP7` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP7`, `eigenCrossPanelP7` (one example): the literal is `eigenCrossPanelSum 7`
  plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P7A.lean` and `P7B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `7` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP7 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 7 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP7N0, eigenCrossFlagP7N1, eigenCrossFlagP7N2,
    eigenCrossFlagP7N3, eigenCrossFlagP7N4, eigenCrossFlagP7N5,
    eigenCrossFlagP7N6, eigenCrossFlagP7N7, eigenCrossFlagP7N8,
    eigenCrossFlagP7N9, eigenCrossFlagP7N10, eigenCrossFlagP7N11,
    eigenCrossFlagP7N12, eigenCrossFlagP7N13, eigenCrossFlagP7N14,
    eigenCrossFlagP7N15, eigenCrossFlagP7N16, eigenCrossFlagP7N17,
    eigenCrossFlagP7N18, eigenCrossFlagP7N19, eigenCrossFlagP7N20,
    eigenCrossFlagP7N21, eigenCrossFlagP7N22, eigenCrossFlagP7N23,
    eigenCrossFlagP7N24, eigenCrossFlagP7N25, eigenCrossFlagP7N26,
    eigenCrossFlagP7N27, eigenCrossFlagP7N28, eigenCrossFlagP7N29,
    eigenCrossFlagP7N30, eigenCrossFlagP7N31]

/-- At all `32` nodes of panel `7` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP7 : ∀ i < 32, eigenCrossAbsOk 7 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP7N0.2, eigenCrossP7N1.2, eigenCrossP7N2.2,
    eigenCrossP7N3.2, eigenCrossP7N4.2, eigenCrossP7N5.2,
    eigenCrossP7N6.2, eigenCrossP7N7.2, eigenCrossP7N8.2,
    eigenCrossP7N9.2, eigenCrossP7N10.2, eigenCrossP7N11.2,
    eigenCrossP7N12.2, eigenCrossP7N13.2, eigenCrossP7N14.2,
    eigenCrossP7N15.2, eigenCrossP7N16.2, eigenCrossP7N17.2,
    eigenCrossP7N18.2, eigenCrossP7N19.2, eigenCrossP7N20.2,
    eigenCrossP7N21.2, eigenCrossP7N22.2, eigenCrossP7N23.2,
    eigenCrossP7N24.2, eigenCrossP7N25.2, eigenCrossP7N26.2,
    eigenCrossP7N27.2, eigenCrossP7N28.2, eigenCrossP7N29.2,
    eigenCrossP7N30.2, eigenCrossP7N31.2]

/-- The pair rows of the `32` nodes of panel `7` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP7 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 7 0 : ℤ) * pairsWide 930 eigenCrossLitP7N0 +
      (gramNodeWeight 7 1 : ℤ) * pairsWide 930 eigenCrossLitP7N1 +
      (gramNodeWeight 7 2 : ℤ) * pairsWide 930 eigenCrossLitP7N2 +
      (gramNodeWeight 7 3 : ℤ) * pairsWide 930 eigenCrossLitP7N3 +
      (gramNodeWeight 7 4 : ℤ) * pairsWide 930 eigenCrossLitP7N4 +
      (gramNodeWeight 7 5 : ℤ) * pairsWide 930 eigenCrossLitP7N5 +
      (gramNodeWeight 7 6 : ℤ) * pairsWide 930 eigenCrossLitP7N6 +
      (gramNodeWeight 7 7 : ℤ) * pairsWide 930 eigenCrossLitP7N7 +
      (gramNodeWeight 7 8 : ℤ) * pairsWide 930 eigenCrossLitP7N8 +
      (gramNodeWeight 7 9 : ℤ) * pairsWide 930 eigenCrossLitP7N9 +
      (gramNodeWeight 7 10 : ℤ) * pairsWide 930 eigenCrossLitP7N10 +
      (gramNodeWeight 7 11 : ℤ) * pairsWide 930 eigenCrossLitP7N11 +
      (gramNodeWeight 7 12 : ℤ) * pairsWide 930 eigenCrossLitP7N12 +
      (gramNodeWeight 7 13 : ℤ) * pairsWide 930 eigenCrossLitP7N13 +
      (gramNodeWeight 7 14 : ℤ) * pairsWide 930 eigenCrossLitP7N14 +
      (gramNodeWeight 7 15 : ℤ) * pairsWide 930 eigenCrossLitP7N15 +
      (gramNodeWeight 7 16 : ℤ) * pairsWide 930 eigenCrossLitP7N16 +
      (gramNodeWeight 7 17 : ℤ) * pairsWide 930 eigenCrossLitP7N17 +
      (gramNodeWeight 7 18 : ℤ) * pairsWide 930 eigenCrossLitP7N18 +
      (gramNodeWeight 7 19 : ℤ) * pairsWide 930 eigenCrossLitP7N19 +
      (gramNodeWeight 7 20 : ℤ) * pairsWide 930 eigenCrossLitP7N20 +
      (gramNodeWeight 7 21 : ℤ) * pairsWide 930 eigenCrossLitP7N21 +
      (gramNodeWeight 7 22 : ℤ) * pairsWide 930 eigenCrossLitP7N22 +
      (gramNodeWeight 7 23 : ℤ) * pairsWide 930 eigenCrossLitP7N23 +
      (gramNodeWeight 7 24 : ℤ) * pairsWide 930 eigenCrossLitP7N24 +
      (gramNodeWeight 7 25 : ℤ) * pairsWide 930 eigenCrossLitP7N25 +
      (gramNodeWeight 7 26 : ℤ) * pairsWide 930 eigenCrossLitP7N26 +
      (gramNodeWeight 7 27 : ℤ) * pairsWide 930 eigenCrossLitP7N27 +
      (gramNodeWeight 7 28 : ℤ) * pairsWide 930 eigenCrossLitP7N28 +
      (gramNodeWeight 7 29 : ℤ) * pairsWide 930 eigenCrossLitP7N29 +
      (gramNodeWeight 7 30 : ℤ) * pairsWide 930 eigenCrossLitP7N30 +
      (gramNodeWeight 7 31 : ℤ) * pairsWide 930 eigenCrossLitP7N31 +
      zBias 256 930))

/-- The literal of panel `7` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP7 :
    (eigenCrossPanelLitP7 : ℤ) = eigenCrossPanelSum 7 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP7 : ℤ) =
      (gramNodeWeight 7 0 : ℤ) * pairsWide 930 eigenCrossLitP7N0 +
      (gramNodeWeight 7 1 : ℤ) * pairsWide 930 eigenCrossLitP7N1 +
      (gramNodeWeight 7 2 : ℤ) * pairsWide 930 eigenCrossLitP7N2 +
      (gramNodeWeight 7 3 : ℤ) * pairsWide 930 eigenCrossLitP7N3 +
      (gramNodeWeight 7 4 : ℤ) * pairsWide 930 eigenCrossLitP7N4 +
      (gramNodeWeight 7 5 : ℤ) * pairsWide 930 eigenCrossLitP7N5 +
      (gramNodeWeight 7 6 : ℤ) * pairsWide 930 eigenCrossLitP7N6 +
      (gramNodeWeight 7 7 : ℤ) * pairsWide 930 eigenCrossLitP7N7 +
      (gramNodeWeight 7 8 : ℤ) * pairsWide 930 eigenCrossLitP7N8 +
      (gramNodeWeight 7 9 : ℤ) * pairsWide 930 eigenCrossLitP7N9 +
      (gramNodeWeight 7 10 : ℤ) * pairsWide 930 eigenCrossLitP7N10 +
      (gramNodeWeight 7 11 : ℤ) * pairsWide 930 eigenCrossLitP7N11 +
      (gramNodeWeight 7 12 : ℤ) * pairsWide 930 eigenCrossLitP7N12 +
      (gramNodeWeight 7 13 : ℤ) * pairsWide 930 eigenCrossLitP7N13 +
      (gramNodeWeight 7 14 : ℤ) * pairsWide 930 eigenCrossLitP7N14 +
      (gramNodeWeight 7 15 : ℤ) * pairsWide 930 eigenCrossLitP7N15 +
      (gramNodeWeight 7 16 : ℤ) * pairsWide 930 eigenCrossLitP7N16 +
      (gramNodeWeight 7 17 : ℤ) * pairsWide 930 eigenCrossLitP7N17 +
      (gramNodeWeight 7 18 : ℤ) * pairsWide 930 eigenCrossLitP7N18 +
      (gramNodeWeight 7 19 : ℤ) * pairsWide 930 eigenCrossLitP7N19 +
      (gramNodeWeight 7 20 : ℤ) * pairsWide 930 eigenCrossLitP7N20 +
      (gramNodeWeight 7 21 : ℤ) * pairsWide 930 eigenCrossLitP7N21 +
      (gramNodeWeight 7 22 : ℤ) * pairsWide 930 eigenCrossLitP7N22 +
      (gramNodeWeight 7 23 : ℤ) * pairsWide 930 eigenCrossLitP7N23 +
      (gramNodeWeight 7 24 : ℤ) * pairsWide 930 eigenCrossLitP7N24 +
      (gramNodeWeight 7 25 : ℤ) * pairsWide 930 eigenCrossLitP7N25 +
      (gramNodeWeight 7 26 : ℤ) * pairsWide 930 eigenCrossLitP7N26 +
      (gramNodeWeight 7 27 : ℤ) * pairsWide 930 eigenCrossLitP7N27 +
      (gramNodeWeight 7 28 : ℤ) * pairsWide 930 eigenCrossLitP7N28 +
      (gramNodeWeight 7 29 : ℤ) * pairsWide 930 eigenCrossLitP7N29 +
      (gramNodeWeight 7 30 : ℤ) * pairsWide 930 eigenCrossLitP7N30 +
      (gramNodeWeight 7 31 : ℤ) * pairsWide 930 eigenCrossLitP7N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP7 : ℤ) =
          (gramNodeWeight 7 0 : ℤ) * pairsWide 930 eigenCrossLitP7N0 +
          (gramNodeWeight 7 1 : ℤ) * pairsWide 930 eigenCrossLitP7N1 +
          (gramNodeWeight 7 2 : ℤ) * pairsWide 930 eigenCrossLitP7N2 +
          (gramNodeWeight 7 3 : ℤ) * pairsWide 930 eigenCrossLitP7N3 +
          (gramNodeWeight 7 4 : ℤ) * pairsWide 930 eigenCrossLitP7N4 +
          (gramNodeWeight 7 5 : ℤ) * pairsWide 930 eigenCrossLitP7N5 +
          (gramNodeWeight 7 6 : ℤ) * pairsWide 930 eigenCrossLitP7N6 +
          (gramNodeWeight 7 7 : ℤ) * pairsWide 930 eigenCrossLitP7N7 +
          (gramNodeWeight 7 8 : ℤ) * pairsWide 930 eigenCrossLitP7N8 +
          (gramNodeWeight 7 9 : ℤ) * pairsWide 930 eigenCrossLitP7N9 +
          (gramNodeWeight 7 10 : ℤ) * pairsWide 930 eigenCrossLitP7N10 +
          (gramNodeWeight 7 11 : ℤ) * pairsWide 930 eigenCrossLitP7N11 +
          (gramNodeWeight 7 12 : ℤ) * pairsWide 930 eigenCrossLitP7N12 +
          (gramNodeWeight 7 13 : ℤ) * pairsWide 930 eigenCrossLitP7N13 +
          (gramNodeWeight 7 14 : ℤ) * pairsWide 930 eigenCrossLitP7N14 +
          (gramNodeWeight 7 15 : ℤ) * pairsWide 930 eigenCrossLitP7N15 +
          (gramNodeWeight 7 16 : ℤ) * pairsWide 930 eigenCrossLitP7N16 +
          (gramNodeWeight 7 17 : ℤ) * pairsWide 930 eigenCrossLitP7N17 +
          (gramNodeWeight 7 18 : ℤ) * pairsWide 930 eigenCrossLitP7N18 +
          (gramNodeWeight 7 19 : ℤ) * pairsWide 930 eigenCrossLitP7N19 +
          (gramNodeWeight 7 20 : ℤ) * pairsWide 930 eigenCrossLitP7N20 +
          (gramNodeWeight 7 21 : ℤ) * pairsWide 930 eigenCrossLitP7N21 +
          (gramNodeWeight 7 22 : ℤ) * pairsWide 930 eigenCrossLitP7N22 +
          (gramNodeWeight 7 23 : ℤ) * pairsWide 930 eigenCrossLitP7N23 +
          (gramNodeWeight 7 24 : ℤ) * pairsWide 930 eigenCrossLitP7N24 +
          (gramNodeWeight 7 25 : ℤ) * pairsWide 930 eigenCrossLitP7N25 +
          (gramNodeWeight 7 26 : ℤ) * pairsWide 930 eigenCrossLitP7N26 +
          (gramNodeWeight 7 27 : ℤ) * pairsWide 930 eigenCrossLitP7N27 +
          (gramNodeWeight 7 28 : ℤ) * pairsWide 930 eigenCrossLitP7N28 +
          (gramNodeWeight 7 29 : ℤ) * pairsWide 930 eigenCrossLitP7N29 +
          (gramNodeWeight 7 30 : ℤ) * pairsWide 930 eigenCrossLitP7N30 +
          (gramNodeWeight 7 31 : ℤ) * pairsWide 930 eigenCrossLitP7N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP7N0.1, eigenCrossP7N1.1, eigenCrossP7N2.1,
    eigenCrossP7N3.1, eigenCrossP7N4.1, eigenCrossP7N5.1,
    eigenCrossP7N6.1, eigenCrossP7N7.1, eigenCrossP7N8.1,
    eigenCrossP7N9.1, eigenCrossP7N10.1, eigenCrossP7N11.1,
    eigenCrossP7N12.1, eigenCrossP7N13.1, eigenCrossP7N14.1,
    eigenCrossP7N15.1, eigenCrossP7N16.1, eigenCrossP7N17.1,
    eigenCrossP7N18.1, eigenCrossP7N19.1, eigenCrossP7N20.1,
    eigenCrossP7N21.1, eigenCrossP7N22.1, eigenCrossP7N23.1,
    eigenCrossP7N24.1, eigenCrossP7N25.1, eigenCrossP7N26.1,
    eigenCrossP7N27.1, eigenCrossP7N28.1, eigenCrossP7N29.1,
    eigenCrossP7N30.1, eigenCrossP7N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
