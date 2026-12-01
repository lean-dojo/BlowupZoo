/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P9A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P9B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P9A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P9B

/-!
# The kernel of the block of the eigenfunction on panel `9`

## Motivation

What do the `32` nodes of panel `9` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP9`, `eigenCrossAbsP9` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP9`, `eigenCrossPanelP9` (one example): the literal is `eigenCrossPanelSum 9`
  plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P9A.lean` and `P9B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `9` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP9 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 9 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP9N0, eigenCrossFlagP9N1, eigenCrossFlagP9N2,
    eigenCrossFlagP9N3, eigenCrossFlagP9N4, eigenCrossFlagP9N5,
    eigenCrossFlagP9N6, eigenCrossFlagP9N7, eigenCrossFlagP9N8,
    eigenCrossFlagP9N9, eigenCrossFlagP9N10, eigenCrossFlagP9N11,
    eigenCrossFlagP9N12, eigenCrossFlagP9N13, eigenCrossFlagP9N14,
    eigenCrossFlagP9N15, eigenCrossFlagP9N16, eigenCrossFlagP9N17,
    eigenCrossFlagP9N18, eigenCrossFlagP9N19, eigenCrossFlagP9N20,
    eigenCrossFlagP9N21, eigenCrossFlagP9N22, eigenCrossFlagP9N23,
    eigenCrossFlagP9N24, eigenCrossFlagP9N25, eigenCrossFlagP9N26,
    eigenCrossFlagP9N27, eigenCrossFlagP9N28, eigenCrossFlagP9N29,
    eigenCrossFlagP9N30, eigenCrossFlagP9N31]

/-- At all `32` nodes of panel `9` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP9 : ∀ i < 32, eigenCrossAbsOk 9 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP9N0.2, eigenCrossP9N1.2, eigenCrossP9N2.2,
    eigenCrossP9N3.2, eigenCrossP9N4.2, eigenCrossP9N5.2,
    eigenCrossP9N6.2, eigenCrossP9N7.2, eigenCrossP9N8.2,
    eigenCrossP9N9.2, eigenCrossP9N10.2, eigenCrossP9N11.2,
    eigenCrossP9N12.2, eigenCrossP9N13.2, eigenCrossP9N14.2,
    eigenCrossP9N15.2, eigenCrossP9N16.2, eigenCrossP9N17.2,
    eigenCrossP9N18.2, eigenCrossP9N19.2, eigenCrossP9N20.2,
    eigenCrossP9N21.2, eigenCrossP9N22.2, eigenCrossP9N23.2,
    eigenCrossP9N24.2, eigenCrossP9N25.2, eigenCrossP9N26.2,
    eigenCrossP9N27.2, eigenCrossP9N28.2, eigenCrossP9N29.2,
    eigenCrossP9N30.2, eigenCrossP9N31.2]

/-- The pair rows of the `32` nodes of panel `9` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP9 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 9 0 : ℤ) * pairsWide 930 eigenCrossLitP9N0 +
      (gramNodeWeight 9 1 : ℤ) * pairsWide 930 eigenCrossLitP9N1 +
      (gramNodeWeight 9 2 : ℤ) * pairsWide 930 eigenCrossLitP9N2 +
      (gramNodeWeight 9 3 : ℤ) * pairsWide 930 eigenCrossLitP9N3 +
      (gramNodeWeight 9 4 : ℤ) * pairsWide 930 eigenCrossLitP9N4 +
      (gramNodeWeight 9 5 : ℤ) * pairsWide 930 eigenCrossLitP9N5 +
      (gramNodeWeight 9 6 : ℤ) * pairsWide 930 eigenCrossLitP9N6 +
      (gramNodeWeight 9 7 : ℤ) * pairsWide 930 eigenCrossLitP9N7 +
      (gramNodeWeight 9 8 : ℤ) * pairsWide 930 eigenCrossLitP9N8 +
      (gramNodeWeight 9 9 : ℤ) * pairsWide 930 eigenCrossLitP9N9 +
      (gramNodeWeight 9 10 : ℤ) * pairsWide 930 eigenCrossLitP9N10 +
      (gramNodeWeight 9 11 : ℤ) * pairsWide 930 eigenCrossLitP9N11 +
      (gramNodeWeight 9 12 : ℤ) * pairsWide 930 eigenCrossLitP9N12 +
      (gramNodeWeight 9 13 : ℤ) * pairsWide 930 eigenCrossLitP9N13 +
      (gramNodeWeight 9 14 : ℤ) * pairsWide 930 eigenCrossLitP9N14 +
      (gramNodeWeight 9 15 : ℤ) * pairsWide 930 eigenCrossLitP9N15 +
      (gramNodeWeight 9 16 : ℤ) * pairsWide 930 eigenCrossLitP9N16 +
      (gramNodeWeight 9 17 : ℤ) * pairsWide 930 eigenCrossLitP9N17 +
      (gramNodeWeight 9 18 : ℤ) * pairsWide 930 eigenCrossLitP9N18 +
      (gramNodeWeight 9 19 : ℤ) * pairsWide 930 eigenCrossLitP9N19 +
      (gramNodeWeight 9 20 : ℤ) * pairsWide 930 eigenCrossLitP9N20 +
      (gramNodeWeight 9 21 : ℤ) * pairsWide 930 eigenCrossLitP9N21 +
      (gramNodeWeight 9 22 : ℤ) * pairsWide 930 eigenCrossLitP9N22 +
      (gramNodeWeight 9 23 : ℤ) * pairsWide 930 eigenCrossLitP9N23 +
      (gramNodeWeight 9 24 : ℤ) * pairsWide 930 eigenCrossLitP9N24 +
      (gramNodeWeight 9 25 : ℤ) * pairsWide 930 eigenCrossLitP9N25 +
      (gramNodeWeight 9 26 : ℤ) * pairsWide 930 eigenCrossLitP9N26 +
      (gramNodeWeight 9 27 : ℤ) * pairsWide 930 eigenCrossLitP9N27 +
      (gramNodeWeight 9 28 : ℤ) * pairsWide 930 eigenCrossLitP9N28 +
      (gramNodeWeight 9 29 : ℤ) * pairsWide 930 eigenCrossLitP9N29 +
      (gramNodeWeight 9 30 : ℤ) * pairsWide 930 eigenCrossLitP9N30 +
      (gramNodeWeight 9 31 : ℤ) * pairsWide 930 eigenCrossLitP9N31 +
      zBias 256 930))

/-- The literal of panel `9` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP9 :
    (eigenCrossPanelLitP9 : ℤ) = eigenCrossPanelSum 9 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP9 : ℤ) =
      (gramNodeWeight 9 0 : ℤ) * pairsWide 930 eigenCrossLitP9N0 +
      (gramNodeWeight 9 1 : ℤ) * pairsWide 930 eigenCrossLitP9N1 +
      (gramNodeWeight 9 2 : ℤ) * pairsWide 930 eigenCrossLitP9N2 +
      (gramNodeWeight 9 3 : ℤ) * pairsWide 930 eigenCrossLitP9N3 +
      (gramNodeWeight 9 4 : ℤ) * pairsWide 930 eigenCrossLitP9N4 +
      (gramNodeWeight 9 5 : ℤ) * pairsWide 930 eigenCrossLitP9N5 +
      (gramNodeWeight 9 6 : ℤ) * pairsWide 930 eigenCrossLitP9N6 +
      (gramNodeWeight 9 7 : ℤ) * pairsWide 930 eigenCrossLitP9N7 +
      (gramNodeWeight 9 8 : ℤ) * pairsWide 930 eigenCrossLitP9N8 +
      (gramNodeWeight 9 9 : ℤ) * pairsWide 930 eigenCrossLitP9N9 +
      (gramNodeWeight 9 10 : ℤ) * pairsWide 930 eigenCrossLitP9N10 +
      (gramNodeWeight 9 11 : ℤ) * pairsWide 930 eigenCrossLitP9N11 +
      (gramNodeWeight 9 12 : ℤ) * pairsWide 930 eigenCrossLitP9N12 +
      (gramNodeWeight 9 13 : ℤ) * pairsWide 930 eigenCrossLitP9N13 +
      (gramNodeWeight 9 14 : ℤ) * pairsWide 930 eigenCrossLitP9N14 +
      (gramNodeWeight 9 15 : ℤ) * pairsWide 930 eigenCrossLitP9N15 +
      (gramNodeWeight 9 16 : ℤ) * pairsWide 930 eigenCrossLitP9N16 +
      (gramNodeWeight 9 17 : ℤ) * pairsWide 930 eigenCrossLitP9N17 +
      (gramNodeWeight 9 18 : ℤ) * pairsWide 930 eigenCrossLitP9N18 +
      (gramNodeWeight 9 19 : ℤ) * pairsWide 930 eigenCrossLitP9N19 +
      (gramNodeWeight 9 20 : ℤ) * pairsWide 930 eigenCrossLitP9N20 +
      (gramNodeWeight 9 21 : ℤ) * pairsWide 930 eigenCrossLitP9N21 +
      (gramNodeWeight 9 22 : ℤ) * pairsWide 930 eigenCrossLitP9N22 +
      (gramNodeWeight 9 23 : ℤ) * pairsWide 930 eigenCrossLitP9N23 +
      (gramNodeWeight 9 24 : ℤ) * pairsWide 930 eigenCrossLitP9N24 +
      (gramNodeWeight 9 25 : ℤ) * pairsWide 930 eigenCrossLitP9N25 +
      (gramNodeWeight 9 26 : ℤ) * pairsWide 930 eigenCrossLitP9N26 +
      (gramNodeWeight 9 27 : ℤ) * pairsWide 930 eigenCrossLitP9N27 +
      (gramNodeWeight 9 28 : ℤ) * pairsWide 930 eigenCrossLitP9N28 +
      (gramNodeWeight 9 29 : ℤ) * pairsWide 930 eigenCrossLitP9N29 +
      (gramNodeWeight 9 30 : ℤ) * pairsWide 930 eigenCrossLitP9N30 +
      (gramNodeWeight 9 31 : ℤ) * pairsWide 930 eigenCrossLitP9N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP9 : ℤ) =
          (gramNodeWeight 9 0 : ℤ) * pairsWide 930 eigenCrossLitP9N0 +
          (gramNodeWeight 9 1 : ℤ) * pairsWide 930 eigenCrossLitP9N1 +
          (gramNodeWeight 9 2 : ℤ) * pairsWide 930 eigenCrossLitP9N2 +
          (gramNodeWeight 9 3 : ℤ) * pairsWide 930 eigenCrossLitP9N3 +
          (gramNodeWeight 9 4 : ℤ) * pairsWide 930 eigenCrossLitP9N4 +
          (gramNodeWeight 9 5 : ℤ) * pairsWide 930 eigenCrossLitP9N5 +
          (gramNodeWeight 9 6 : ℤ) * pairsWide 930 eigenCrossLitP9N6 +
          (gramNodeWeight 9 7 : ℤ) * pairsWide 930 eigenCrossLitP9N7 +
          (gramNodeWeight 9 8 : ℤ) * pairsWide 930 eigenCrossLitP9N8 +
          (gramNodeWeight 9 9 : ℤ) * pairsWide 930 eigenCrossLitP9N9 +
          (gramNodeWeight 9 10 : ℤ) * pairsWide 930 eigenCrossLitP9N10 +
          (gramNodeWeight 9 11 : ℤ) * pairsWide 930 eigenCrossLitP9N11 +
          (gramNodeWeight 9 12 : ℤ) * pairsWide 930 eigenCrossLitP9N12 +
          (gramNodeWeight 9 13 : ℤ) * pairsWide 930 eigenCrossLitP9N13 +
          (gramNodeWeight 9 14 : ℤ) * pairsWide 930 eigenCrossLitP9N14 +
          (gramNodeWeight 9 15 : ℤ) * pairsWide 930 eigenCrossLitP9N15 +
          (gramNodeWeight 9 16 : ℤ) * pairsWide 930 eigenCrossLitP9N16 +
          (gramNodeWeight 9 17 : ℤ) * pairsWide 930 eigenCrossLitP9N17 +
          (gramNodeWeight 9 18 : ℤ) * pairsWide 930 eigenCrossLitP9N18 +
          (gramNodeWeight 9 19 : ℤ) * pairsWide 930 eigenCrossLitP9N19 +
          (gramNodeWeight 9 20 : ℤ) * pairsWide 930 eigenCrossLitP9N20 +
          (gramNodeWeight 9 21 : ℤ) * pairsWide 930 eigenCrossLitP9N21 +
          (gramNodeWeight 9 22 : ℤ) * pairsWide 930 eigenCrossLitP9N22 +
          (gramNodeWeight 9 23 : ℤ) * pairsWide 930 eigenCrossLitP9N23 +
          (gramNodeWeight 9 24 : ℤ) * pairsWide 930 eigenCrossLitP9N24 +
          (gramNodeWeight 9 25 : ℤ) * pairsWide 930 eigenCrossLitP9N25 +
          (gramNodeWeight 9 26 : ℤ) * pairsWide 930 eigenCrossLitP9N26 +
          (gramNodeWeight 9 27 : ℤ) * pairsWide 930 eigenCrossLitP9N27 +
          (gramNodeWeight 9 28 : ℤ) * pairsWide 930 eigenCrossLitP9N28 +
          (gramNodeWeight 9 29 : ℤ) * pairsWide 930 eigenCrossLitP9N29 +
          (gramNodeWeight 9 30 : ℤ) * pairsWide 930 eigenCrossLitP9N30 +
          (gramNodeWeight 9 31 : ℤ) * pairsWide 930 eigenCrossLitP9N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP9N0.1, eigenCrossP9N1.1, eigenCrossP9N2.1,
    eigenCrossP9N3.1, eigenCrossP9N4.1, eigenCrossP9N5.1,
    eigenCrossP9N6.1, eigenCrossP9N7.1, eigenCrossP9N8.1,
    eigenCrossP9N9.1, eigenCrossP9N10.1, eigenCrossP9N11.1,
    eigenCrossP9N12.1, eigenCrossP9N13.1, eigenCrossP9N14.1,
    eigenCrossP9N15.1, eigenCrossP9N16.1, eigenCrossP9N17.1,
    eigenCrossP9N18.1, eigenCrossP9N19.1, eigenCrossP9N20.1,
    eigenCrossP9N21.1, eigenCrossP9N22.1, eigenCrossP9N23.1,
    eigenCrossP9N24.1, eigenCrossP9N25.1, eigenCrossP9N26.1,
    eigenCrossP9N27.1, eigenCrossP9N28.1, eigenCrossP9N29.1,
    eigenCrossP9N30.1, eigenCrossP9N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
