/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P36A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P36B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P36A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P36B

/-!
# The kernel of the block of the eigenfunction on panel `36`

## Motivation

What do the `32` nodes of panel `36` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP36`, `eigenCrossAbsP36` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP36`, `eigenCrossPanelP36` (one example): the literal is
  `eigenCrossPanelSum 36` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P36A.lean` and `P36B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `36` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP36 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 36 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP36N0, eigenCrossFlagP36N1, eigenCrossFlagP36N2,
    eigenCrossFlagP36N3, eigenCrossFlagP36N4, eigenCrossFlagP36N5,
    eigenCrossFlagP36N6, eigenCrossFlagP36N7, eigenCrossFlagP36N8,
    eigenCrossFlagP36N9, eigenCrossFlagP36N10, eigenCrossFlagP36N11,
    eigenCrossFlagP36N12, eigenCrossFlagP36N13, eigenCrossFlagP36N14,
    eigenCrossFlagP36N15, eigenCrossFlagP36N16, eigenCrossFlagP36N17,
    eigenCrossFlagP36N18, eigenCrossFlagP36N19, eigenCrossFlagP36N20,
    eigenCrossFlagP36N21, eigenCrossFlagP36N22, eigenCrossFlagP36N23,
    eigenCrossFlagP36N24, eigenCrossFlagP36N25, eigenCrossFlagP36N26,
    eigenCrossFlagP36N27, eigenCrossFlagP36N28, eigenCrossFlagP36N29,
    eigenCrossFlagP36N30, eigenCrossFlagP36N31]

/-- At all `32` nodes of panel `36` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP36 : ∀ i < 32, eigenCrossAbsOk 36 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP36N0.2, eigenCrossP36N1.2, eigenCrossP36N2.2,
    eigenCrossP36N3.2, eigenCrossP36N4.2, eigenCrossP36N5.2,
    eigenCrossP36N6.2, eigenCrossP36N7.2, eigenCrossP36N8.2,
    eigenCrossP36N9.2, eigenCrossP36N10.2, eigenCrossP36N11.2,
    eigenCrossP36N12.2, eigenCrossP36N13.2, eigenCrossP36N14.2,
    eigenCrossP36N15.2, eigenCrossP36N16.2, eigenCrossP36N17.2,
    eigenCrossP36N18.2, eigenCrossP36N19.2, eigenCrossP36N20.2,
    eigenCrossP36N21.2, eigenCrossP36N22.2, eigenCrossP36N23.2,
    eigenCrossP36N24.2, eigenCrossP36N25.2, eigenCrossP36N26.2,
    eigenCrossP36N27.2, eigenCrossP36N28.2, eigenCrossP36N29.2,
    eigenCrossP36N30.2, eigenCrossP36N31.2]

/-- The pair rows of the `32` nodes of panel `36` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP36 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 36 0 : ℤ) * pairsWide 930 eigenCrossLitP36N0 +
      (gramNodeWeight 36 1 : ℤ) * pairsWide 930 eigenCrossLitP36N1 +
      (gramNodeWeight 36 2 : ℤ) * pairsWide 930 eigenCrossLitP36N2 +
      (gramNodeWeight 36 3 : ℤ) * pairsWide 930 eigenCrossLitP36N3 +
      (gramNodeWeight 36 4 : ℤ) * pairsWide 930 eigenCrossLitP36N4 +
      (gramNodeWeight 36 5 : ℤ) * pairsWide 930 eigenCrossLitP36N5 +
      (gramNodeWeight 36 6 : ℤ) * pairsWide 930 eigenCrossLitP36N6 +
      (gramNodeWeight 36 7 : ℤ) * pairsWide 930 eigenCrossLitP36N7 +
      (gramNodeWeight 36 8 : ℤ) * pairsWide 930 eigenCrossLitP36N8 +
      (gramNodeWeight 36 9 : ℤ) * pairsWide 930 eigenCrossLitP36N9 +
      (gramNodeWeight 36 10 : ℤ) * pairsWide 930 eigenCrossLitP36N10 +
      (gramNodeWeight 36 11 : ℤ) * pairsWide 930 eigenCrossLitP36N11 +
      (gramNodeWeight 36 12 : ℤ) * pairsWide 930 eigenCrossLitP36N12 +
      (gramNodeWeight 36 13 : ℤ) * pairsWide 930 eigenCrossLitP36N13 +
      (gramNodeWeight 36 14 : ℤ) * pairsWide 930 eigenCrossLitP36N14 +
      (gramNodeWeight 36 15 : ℤ) * pairsWide 930 eigenCrossLitP36N15 +
      (gramNodeWeight 36 16 : ℤ) * pairsWide 930 eigenCrossLitP36N16 +
      (gramNodeWeight 36 17 : ℤ) * pairsWide 930 eigenCrossLitP36N17 +
      (gramNodeWeight 36 18 : ℤ) * pairsWide 930 eigenCrossLitP36N18 +
      (gramNodeWeight 36 19 : ℤ) * pairsWide 930 eigenCrossLitP36N19 +
      (gramNodeWeight 36 20 : ℤ) * pairsWide 930 eigenCrossLitP36N20 +
      (gramNodeWeight 36 21 : ℤ) * pairsWide 930 eigenCrossLitP36N21 +
      (gramNodeWeight 36 22 : ℤ) * pairsWide 930 eigenCrossLitP36N22 +
      (gramNodeWeight 36 23 : ℤ) * pairsWide 930 eigenCrossLitP36N23 +
      (gramNodeWeight 36 24 : ℤ) * pairsWide 930 eigenCrossLitP36N24 +
      (gramNodeWeight 36 25 : ℤ) * pairsWide 930 eigenCrossLitP36N25 +
      (gramNodeWeight 36 26 : ℤ) * pairsWide 930 eigenCrossLitP36N26 +
      (gramNodeWeight 36 27 : ℤ) * pairsWide 930 eigenCrossLitP36N27 +
      (gramNodeWeight 36 28 : ℤ) * pairsWide 930 eigenCrossLitP36N28 +
      (gramNodeWeight 36 29 : ℤ) * pairsWide 930 eigenCrossLitP36N29 +
      (gramNodeWeight 36 30 : ℤ) * pairsWide 930 eigenCrossLitP36N30 +
      (gramNodeWeight 36 31 : ℤ) * pairsWide 930 eigenCrossLitP36N31 +
      zBias 256 930))

/-- The literal of panel `36` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP36 :
    (eigenCrossPanelLitP36 : ℤ) = eigenCrossPanelSum 36 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP36 : ℤ) =
      (gramNodeWeight 36 0 : ℤ) * pairsWide 930 eigenCrossLitP36N0 +
      (gramNodeWeight 36 1 : ℤ) * pairsWide 930 eigenCrossLitP36N1 +
      (gramNodeWeight 36 2 : ℤ) * pairsWide 930 eigenCrossLitP36N2 +
      (gramNodeWeight 36 3 : ℤ) * pairsWide 930 eigenCrossLitP36N3 +
      (gramNodeWeight 36 4 : ℤ) * pairsWide 930 eigenCrossLitP36N4 +
      (gramNodeWeight 36 5 : ℤ) * pairsWide 930 eigenCrossLitP36N5 +
      (gramNodeWeight 36 6 : ℤ) * pairsWide 930 eigenCrossLitP36N6 +
      (gramNodeWeight 36 7 : ℤ) * pairsWide 930 eigenCrossLitP36N7 +
      (gramNodeWeight 36 8 : ℤ) * pairsWide 930 eigenCrossLitP36N8 +
      (gramNodeWeight 36 9 : ℤ) * pairsWide 930 eigenCrossLitP36N9 +
      (gramNodeWeight 36 10 : ℤ) * pairsWide 930 eigenCrossLitP36N10 +
      (gramNodeWeight 36 11 : ℤ) * pairsWide 930 eigenCrossLitP36N11 +
      (gramNodeWeight 36 12 : ℤ) * pairsWide 930 eigenCrossLitP36N12 +
      (gramNodeWeight 36 13 : ℤ) * pairsWide 930 eigenCrossLitP36N13 +
      (gramNodeWeight 36 14 : ℤ) * pairsWide 930 eigenCrossLitP36N14 +
      (gramNodeWeight 36 15 : ℤ) * pairsWide 930 eigenCrossLitP36N15 +
      (gramNodeWeight 36 16 : ℤ) * pairsWide 930 eigenCrossLitP36N16 +
      (gramNodeWeight 36 17 : ℤ) * pairsWide 930 eigenCrossLitP36N17 +
      (gramNodeWeight 36 18 : ℤ) * pairsWide 930 eigenCrossLitP36N18 +
      (gramNodeWeight 36 19 : ℤ) * pairsWide 930 eigenCrossLitP36N19 +
      (gramNodeWeight 36 20 : ℤ) * pairsWide 930 eigenCrossLitP36N20 +
      (gramNodeWeight 36 21 : ℤ) * pairsWide 930 eigenCrossLitP36N21 +
      (gramNodeWeight 36 22 : ℤ) * pairsWide 930 eigenCrossLitP36N22 +
      (gramNodeWeight 36 23 : ℤ) * pairsWide 930 eigenCrossLitP36N23 +
      (gramNodeWeight 36 24 : ℤ) * pairsWide 930 eigenCrossLitP36N24 +
      (gramNodeWeight 36 25 : ℤ) * pairsWide 930 eigenCrossLitP36N25 +
      (gramNodeWeight 36 26 : ℤ) * pairsWide 930 eigenCrossLitP36N26 +
      (gramNodeWeight 36 27 : ℤ) * pairsWide 930 eigenCrossLitP36N27 +
      (gramNodeWeight 36 28 : ℤ) * pairsWide 930 eigenCrossLitP36N28 +
      (gramNodeWeight 36 29 : ℤ) * pairsWide 930 eigenCrossLitP36N29 +
      (gramNodeWeight 36 30 : ℤ) * pairsWide 930 eigenCrossLitP36N30 +
      (gramNodeWeight 36 31 : ℤ) * pairsWide 930 eigenCrossLitP36N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP36 : ℤ) =
          (gramNodeWeight 36 0 : ℤ) * pairsWide 930 eigenCrossLitP36N0 +
          (gramNodeWeight 36 1 : ℤ) * pairsWide 930 eigenCrossLitP36N1 +
          (gramNodeWeight 36 2 : ℤ) * pairsWide 930 eigenCrossLitP36N2 +
          (gramNodeWeight 36 3 : ℤ) * pairsWide 930 eigenCrossLitP36N3 +
          (gramNodeWeight 36 4 : ℤ) * pairsWide 930 eigenCrossLitP36N4 +
          (gramNodeWeight 36 5 : ℤ) * pairsWide 930 eigenCrossLitP36N5 +
          (gramNodeWeight 36 6 : ℤ) * pairsWide 930 eigenCrossLitP36N6 +
          (gramNodeWeight 36 7 : ℤ) * pairsWide 930 eigenCrossLitP36N7 +
          (gramNodeWeight 36 8 : ℤ) * pairsWide 930 eigenCrossLitP36N8 +
          (gramNodeWeight 36 9 : ℤ) * pairsWide 930 eigenCrossLitP36N9 +
          (gramNodeWeight 36 10 : ℤ) * pairsWide 930 eigenCrossLitP36N10 +
          (gramNodeWeight 36 11 : ℤ) * pairsWide 930 eigenCrossLitP36N11 +
          (gramNodeWeight 36 12 : ℤ) * pairsWide 930 eigenCrossLitP36N12 +
          (gramNodeWeight 36 13 : ℤ) * pairsWide 930 eigenCrossLitP36N13 +
          (gramNodeWeight 36 14 : ℤ) * pairsWide 930 eigenCrossLitP36N14 +
          (gramNodeWeight 36 15 : ℤ) * pairsWide 930 eigenCrossLitP36N15 +
          (gramNodeWeight 36 16 : ℤ) * pairsWide 930 eigenCrossLitP36N16 +
          (gramNodeWeight 36 17 : ℤ) * pairsWide 930 eigenCrossLitP36N17 +
          (gramNodeWeight 36 18 : ℤ) * pairsWide 930 eigenCrossLitP36N18 +
          (gramNodeWeight 36 19 : ℤ) * pairsWide 930 eigenCrossLitP36N19 +
          (gramNodeWeight 36 20 : ℤ) * pairsWide 930 eigenCrossLitP36N20 +
          (gramNodeWeight 36 21 : ℤ) * pairsWide 930 eigenCrossLitP36N21 +
          (gramNodeWeight 36 22 : ℤ) * pairsWide 930 eigenCrossLitP36N22 +
          (gramNodeWeight 36 23 : ℤ) * pairsWide 930 eigenCrossLitP36N23 +
          (gramNodeWeight 36 24 : ℤ) * pairsWide 930 eigenCrossLitP36N24 +
          (gramNodeWeight 36 25 : ℤ) * pairsWide 930 eigenCrossLitP36N25 +
          (gramNodeWeight 36 26 : ℤ) * pairsWide 930 eigenCrossLitP36N26 +
          (gramNodeWeight 36 27 : ℤ) * pairsWide 930 eigenCrossLitP36N27 +
          (gramNodeWeight 36 28 : ℤ) * pairsWide 930 eigenCrossLitP36N28 +
          (gramNodeWeight 36 29 : ℤ) * pairsWide 930 eigenCrossLitP36N29 +
          (gramNodeWeight 36 30 : ℤ) * pairsWide 930 eigenCrossLitP36N30 +
          (gramNodeWeight 36 31 : ℤ) * pairsWide 930 eigenCrossLitP36N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP36N0.1, eigenCrossP36N1.1, eigenCrossP36N2.1,
    eigenCrossP36N3.1, eigenCrossP36N4.1, eigenCrossP36N5.1,
    eigenCrossP36N6.1, eigenCrossP36N7.1, eigenCrossP36N8.1,
    eigenCrossP36N9.1, eigenCrossP36N10.1, eigenCrossP36N11.1,
    eigenCrossP36N12.1, eigenCrossP36N13.1, eigenCrossP36N14.1,
    eigenCrossP36N15.1, eigenCrossP36N16.1, eigenCrossP36N17.1,
    eigenCrossP36N18.1, eigenCrossP36N19.1, eigenCrossP36N20.1,
    eigenCrossP36N21.1, eigenCrossP36N22.1, eigenCrossP36N23.1,
    eigenCrossP36N24.1, eigenCrossP36N25.1, eigenCrossP36N26.1,
    eigenCrossP36N27.1, eigenCrossP36N28.1, eigenCrossP36N29.1,
    eigenCrossP36N30.1, eigenCrossP36N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
