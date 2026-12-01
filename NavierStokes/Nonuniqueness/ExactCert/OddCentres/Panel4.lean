/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P4A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P4B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P4A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P4B

/-!
# The kernel of the block of the eigenfunction on panel `4`

## Motivation

What do the `32` nodes of panel `4` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP4`, `eigenCrossAbsP4` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP4`, `eigenCrossPanelP4` (one example): the literal is `eigenCrossPanelSum 4`
  plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P4A.lean` and `P4B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `4` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP4 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 4 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP4N0, eigenCrossFlagP4N1, eigenCrossFlagP4N2,
    eigenCrossFlagP4N3, eigenCrossFlagP4N4, eigenCrossFlagP4N5,
    eigenCrossFlagP4N6, eigenCrossFlagP4N7, eigenCrossFlagP4N8,
    eigenCrossFlagP4N9, eigenCrossFlagP4N10, eigenCrossFlagP4N11,
    eigenCrossFlagP4N12, eigenCrossFlagP4N13, eigenCrossFlagP4N14,
    eigenCrossFlagP4N15, eigenCrossFlagP4N16, eigenCrossFlagP4N17,
    eigenCrossFlagP4N18, eigenCrossFlagP4N19, eigenCrossFlagP4N20,
    eigenCrossFlagP4N21, eigenCrossFlagP4N22, eigenCrossFlagP4N23,
    eigenCrossFlagP4N24, eigenCrossFlagP4N25, eigenCrossFlagP4N26,
    eigenCrossFlagP4N27, eigenCrossFlagP4N28, eigenCrossFlagP4N29,
    eigenCrossFlagP4N30, eigenCrossFlagP4N31]

/-- At all `32` nodes of panel `4` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP4 : ∀ i < 32, eigenCrossAbsOk 4 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP4N0.2, eigenCrossP4N1.2, eigenCrossP4N2.2,
    eigenCrossP4N3.2, eigenCrossP4N4.2, eigenCrossP4N5.2,
    eigenCrossP4N6.2, eigenCrossP4N7.2, eigenCrossP4N8.2,
    eigenCrossP4N9.2, eigenCrossP4N10.2, eigenCrossP4N11.2,
    eigenCrossP4N12.2, eigenCrossP4N13.2, eigenCrossP4N14.2,
    eigenCrossP4N15.2, eigenCrossP4N16.2, eigenCrossP4N17.2,
    eigenCrossP4N18.2, eigenCrossP4N19.2, eigenCrossP4N20.2,
    eigenCrossP4N21.2, eigenCrossP4N22.2, eigenCrossP4N23.2,
    eigenCrossP4N24.2, eigenCrossP4N25.2, eigenCrossP4N26.2,
    eigenCrossP4N27.2, eigenCrossP4N28.2, eigenCrossP4N29.2,
    eigenCrossP4N30.2, eigenCrossP4N31.2]

/-- The pair rows of the `32` nodes of panel `4` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP4 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 4 0 : ℤ) * pairsWide 930 eigenCrossLitP4N0 +
      (gramNodeWeight 4 1 : ℤ) * pairsWide 930 eigenCrossLitP4N1 +
      (gramNodeWeight 4 2 : ℤ) * pairsWide 930 eigenCrossLitP4N2 +
      (gramNodeWeight 4 3 : ℤ) * pairsWide 930 eigenCrossLitP4N3 +
      (gramNodeWeight 4 4 : ℤ) * pairsWide 930 eigenCrossLitP4N4 +
      (gramNodeWeight 4 5 : ℤ) * pairsWide 930 eigenCrossLitP4N5 +
      (gramNodeWeight 4 6 : ℤ) * pairsWide 930 eigenCrossLitP4N6 +
      (gramNodeWeight 4 7 : ℤ) * pairsWide 930 eigenCrossLitP4N7 +
      (gramNodeWeight 4 8 : ℤ) * pairsWide 930 eigenCrossLitP4N8 +
      (gramNodeWeight 4 9 : ℤ) * pairsWide 930 eigenCrossLitP4N9 +
      (gramNodeWeight 4 10 : ℤ) * pairsWide 930 eigenCrossLitP4N10 +
      (gramNodeWeight 4 11 : ℤ) * pairsWide 930 eigenCrossLitP4N11 +
      (gramNodeWeight 4 12 : ℤ) * pairsWide 930 eigenCrossLitP4N12 +
      (gramNodeWeight 4 13 : ℤ) * pairsWide 930 eigenCrossLitP4N13 +
      (gramNodeWeight 4 14 : ℤ) * pairsWide 930 eigenCrossLitP4N14 +
      (gramNodeWeight 4 15 : ℤ) * pairsWide 930 eigenCrossLitP4N15 +
      (gramNodeWeight 4 16 : ℤ) * pairsWide 930 eigenCrossLitP4N16 +
      (gramNodeWeight 4 17 : ℤ) * pairsWide 930 eigenCrossLitP4N17 +
      (gramNodeWeight 4 18 : ℤ) * pairsWide 930 eigenCrossLitP4N18 +
      (gramNodeWeight 4 19 : ℤ) * pairsWide 930 eigenCrossLitP4N19 +
      (gramNodeWeight 4 20 : ℤ) * pairsWide 930 eigenCrossLitP4N20 +
      (gramNodeWeight 4 21 : ℤ) * pairsWide 930 eigenCrossLitP4N21 +
      (gramNodeWeight 4 22 : ℤ) * pairsWide 930 eigenCrossLitP4N22 +
      (gramNodeWeight 4 23 : ℤ) * pairsWide 930 eigenCrossLitP4N23 +
      (gramNodeWeight 4 24 : ℤ) * pairsWide 930 eigenCrossLitP4N24 +
      (gramNodeWeight 4 25 : ℤ) * pairsWide 930 eigenCrossLitP4N25 +
      (gramNodeWeight 4 26 : ℤ) * pairsWide 930 eigenCrossLitP4N26 +
      (gramNodeWeight 4 27 : ℤ) * pairsWide 930 eigenCrossLitP4N27 +
      (gramNodeWeight 4 28 : ℤ) * pairsWide 930 eigenCrossLitP4N28 +
      (gramNodeWeight 4 29 : ℤ) * pairsWide 930 eigenCrossLitP4N29 +
      (gramNodeWeight 4 30 : ℤ) * pairsWide 930 eigenCrossLitP4N30 +
      (gramNodeWeight 4 31 : ℤ) * pairsWide 930 eigenCrossLitP4N31 +
      zBias 256 930))

/-- The literal of panel `4` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP4 :
    (eigenCrossPanelLitP4 : ℤ) = eigenCrossPanelSum 4 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP4 : ℤ) =
      (gramNodeWeight 4 0 : ℤ) * pairsWide 930 eigenCrossLitP4N0 +
      (gramNodeWeight 4 1 : ℤ) * pairsWide 930 eigenCrossLitP4N1 +
      (gramNodeWeight 4 2 : ℤ) * pairsWide 930 eigenCrossLitP4N2 +
      (gramNodeWeight 4 3 : ℤ) * pairsWide 930 eigenCrossLitP4N3 +
      (gramNodeWeight 4 4 : ℤ) * pairsWide 930 eigenCrossLitP4N4 +
      (gramNodeWeight 4 5 : ℤ) * pairsWide 930 eigenCrossLitP4N5 +
      (gramNodeWeight 4 6 : ℤ) * pairsWide 930 eigenCrossLitP4N6 +
      (gramNodeWeight 4 7 : ℤ) * pairsWide 930 eigenCrossLitP4N7 +
      (gramNodeWeight 4 8 : ℤ) * pairsWide 930 eigenCrossLitP4N8 +
      (gramNodeWeight 4 9 : ℤ) * pairsWide 930 eigenCrossLitP4N9 +
      (gramNodeWeight 4 10 : ℤ) * pairsWide 930 eigenCrossLitP4N10 +
      (gramNodeWeight 4 11 : ℤ) * pairsWide 930 eigenCrossLitP4N11 +
      (gramNodeWeight 4 12 : ℤ) * pairsWide 930 eigenCrossLitP4N12 +
      (gramNodeWeight 4 13 : ℤ) * pairsWide 930 eigenCrossLitP4N13 +
      (gramNodeWeight 4 14 : ℤ) * pairsWide 930 eigenCrossLitP4N14 +
      (gramNodeWeight 4 15 : ℤ) * pairsWide 930 eigenCrossLitP4N15 +
      (gramNodeWeight 4 16 : ℤ) * pairsWide 930 eigenCrossLitP4N16 +
      (gramNodeWeight 4 17 : ℤ) * pairsWide 930 eigenCrossLitP4N17 +
      (gramNodeWeight 4 18 : ℤ) * pairsWide 930 eigenCrossLitP4N18 +
      (gramNodeWeight 4 19 : ℤ) * pairsWide 930 eigenCrossLitP4N19 +
      (gramNodeWeight 4 20 : ℤ) * pairsWide 930 eigenCrossLitP4N20 +
      (gramNodeWeight 4 21 : ℤ) * pairsWide 930 eigenCrossLitP4N21 +
      (gramNodeWeight 4 22 : ℤ) * pairsWide 930 eigenCrossLitP4N22 +
      (gramNodeWeight 4 23 : ℤ) * pairsWide 930 eigenCrossLitP4N23 +
      (gramNodeWeight 4 24 : ℤ) * pairsWide 930 eigenCrossLitP4N24 +
      (gramNodeWeight 4 25 : ℤ) * pairsWide 930 eigenCrossLitP4N25 +
      (gramNodeWeight 4 26 : ℤ) * pairsWide 930 eigenCrossLitP4N26 +
      (gramNodeWeight 4 27 : ℤ) * pairsWide 930 eigenCrossLitP4N27 +
      (gramNodeWeight 4 28 : ℤ) * pairsWide 930 eigenCrossLitP4N28 +
      (gramNodeWeight 4 29 : ℤ) * pairsWide 930 eigenCrossLitP4N29 +
      (gramNodeWeight 4 30 : ℤ) * pairsWide 930 eigenCrossLitP4N30 +
      (gramNodeWeight 4 31 : ℤ) * pairsWide 930 eigenCrossLitP4N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP4 : ℤ) =
          (gramNodeWeight 4 0 : ℤ) * pairsWide 930 eigenCrossLitP4N0 +
          (gramNodeWeight 4 1 : ℤ) * pairsWide 930 eigenCrossLitP4N1 +
          (gramNodeWeight 4 2 : ℤ) * pairsWide 930 eigenCrossLitP4N2 +
          (gramNodeWeight 4 3 : ℤ) * pairsWide 930 eigenCrossLitP4N3 +
          (gramNodeWeight 4 4 : ℤ) * pairsWide 930 eigenCrossLitP4N4 +
          (gramNodeWeight 4 5 : ℤ) * pairsWide 930 eigenCrossLitP4N5 +
          (gramNodeWeight 4 6 : ℤ) * pairsWide 930 eigenCrossLitP4N6 +
          (gramNodeWeight 4 7 : ℤ) * pairsWide 930 eigenCrossLitP4N7 +
          (gramNodeWeight 4 8 : ℤ) * pairsWide 930 eigenCrossLitP4N8 +
          (gramNodeWeight 4 9 : ℤ) * pairsWide 930 eigenCrossLitP4N9 +
          (gramNodeWeight 4 10 : ℤ) * pairsWide 930 eigenCrossLitP4N10 +
          (gramNodeWeight 4 11 : ℤ) * pairsWide 930 eigenCrossLitP4N11 +
          (gramNodeWeight 4 12 : ℤ) * pairsWide 930 eigenCrossLitP4N12 +
          (gramNodeWeight 4 13 : ℤ) * pairsWide 930 eigenCrossLitP4N13 +
          (gramNodeWeight 4 14 : ℤ) * pairsWide 930 eigenCrossLitP4N14 +
          (gramNodeWeight 4 15 : ℤ) * pairsWide 930 eigenCrossLitP4N15 +
          (gramNodeWeight 4 16 : ℤ) * pairsWide 930 eigenCrossLitP4N16 +
          (gramNodeWeight 4 17 : ℤ) * pairsWide 930 eigenCrossLitP4N17 +
          (gramNodeWeight 4 18 : ℤ) * pairsWide 930 eigenCrossLitP4N18 +
          (gramNodeWeight 4 19 : ℤ) * pairsWide 930 eigenCrossLitP4N19 +
          (gramNodeWeight 4 20 : ℤ) * pairsWide 930 eigenCrossLitP4N20 +
          (gramNodeWeight 4 21 : ℤ) * pairsWide 930 eigenCrossLitP4N21 +
          (gramNodeWeight 4 22 : ℤ) * pairsWide 930 eigenCrossLitP4N22 +
          (gramNodeWeight 4 23 : ℤ) * pairsWide 930 eigenCrossLitP4N23 +
          (gramNodeWeight 4 24 : ℤ) * pairsWide 930 eigenCrossLitP4N24 +
          (gramNodeWeight 4 25 : ℤ) * pairsWide 930 eigenCrossLitP4N25 +
          (gramNodeWeight 4 26 : ℤ) * pairsWide 930 eigenCrossLitP4N26 +
          (gramNodeWeight 4 27 : ℤ) * pairsWide 930 eigenCrossLitP4N27 +
          (gramNodeWeight 4 28 : ℤ) * pairsWide 930 eigenCrossLitP4N28 +
          (gramNodeWeight 4 29 : ℤ) * pairsWide 930 eigenCrossLitP4N29 +
          (gramNodeWeight 4 30 : ℤ) * pairsWide 930 eigenCrossLitP4N30 +
          (gramNodeWeight 4 31 : ℤ) * pairsWide 930 eigenCrossLitP4N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP4N0.1, eigenCrossP4N1.1, eigenCrossP4N2.1,
    eigenCrossP4N3.1, eigenCrossP4N4.1, eigenCrossP4N5.1,
    eigenCrossP4N6.1, eigenCrossP4N7.1, eigenCrossP4N8.1,
    eigenCrossP4N9.1, eigenCrossP4N10.1, eigenCrossP4N11.1,
    eigenCrossP4N12.1, eigenCrossP4N13.1, eigenCrossP4N14.1,
    eigenCrossP4N15.1, eigenCrossP4N16.1, eigenCrossP4N17.1,
    eigenCrossP4N18.1, eigenCrossP4N19.1, eigenCrossP4N20.1,
    eigenCrossP4N21.1, eigenCrossP4N22.1, eigenCrossP4N23.1,
    eigenCrossP4N24.1, eigenCrossP4N25.1, eigenCrossP4N26.1,
    eigenCrossP4N27.1, eigenCrossP4N28.1, eigenCrossP4N29.1,
    eigenCrossP4N30.1, eigenCrossP4N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
