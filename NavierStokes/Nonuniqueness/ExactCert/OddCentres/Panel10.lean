/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P10A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P10B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P10A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P10B

/-!
# The kernel of the block of the eigenfunction on panel `10`

## Motivation

What do the `32` nodes of panel `10` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP10`, `eigenCrossAbsP10` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP10`, `eigenCrossPanelP10` (one example): the literal is
  `eigenCrossPanelSum 10` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P10A.lean` and `P10B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `10` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP10 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 10 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP10N0, eigenCrossFlagP10N1, eigenCrossFlagP10N2,
    eigenCrossFlagP10N3, eigenCrossFlagP10N4, eigenCrossFlagP10N5,
    eigenCrossFlagP10N6, eigenCrossFlagP10N7, eigenCrossFlagP10N8,
    eigenCrossFlagP10N9, eigenCrossFlagP10N10, eigenCrossFlagP10N11,
    eigenCrossFlagP10N12, eigenCrossFlagP10N13, eigenCrossFlagP10N14,
    eigenCrossFlagP10N15, eigenCrossFlagP10N16, eigenCrossFlagP10N17,
    eigenCrossFlagP10N18, eigenCrossFlagP10N19, eigenCrossFlagP10N20,
    eigenCrossFlagP10N21, eigenCrossFlagP10N22, eigenCrossFlagP10N23,
    eigenCrossFlagP10N24, eigenCrossFlagP10N25, eigenCrossFlagP10N26,
    eigenCrossFlagP10N27, eigenCrossFlagP10N28, eigenCrossFlagP10N29,
    eigenCrossFlagP10N30, eigenCrossFlagP10N31]

/-- At all `32` nodes of panel `10` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP10 : ∀ i < 32, eigenCrossAbsOk 10 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP10N0.2, eigenCrossP10N1.2, eigenCrossP10N2.2,
    eigenCrossP10N3.2, eigenCrossP10N4.2, eigenCrossP10N5.2,
    eigenCrossP10N6.2, eigenCrossP10N7.2, eigenCrossP10N8.2,
    eigenCrossP10N9.2, eigenCrossP10N10.2, eigenCrossP10N11.2,
    eigenCrossP10N12.2, eigenCrossP10N13.2, eigenCrossP10N14.2,
    eigenCrossP10N15.2, eigenCrossP10N16.2, eigenCrossP10N17.2,
    eigenCrossP10N18.2, eigenCrossP10N19.2, eigenCrossP10N20.2,
    eigenCrossP10N21.2, eigenCrossP10N22.2, eigenCrossP10N23.2,
    eigenCrossP10N24.2, eigenCrossP10N25.2, eigenCrossP10N26.2,
    eigenCrossP10N27.2, eigenCrossP10N28.2, eigenCrossP10N29.2,
    eigenCrossP10N30.2, eigenCrossP10N31.2]

/-- The pair rows of the `32` nodes of panel `10` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP10 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 10 0 : ℤ) * pairsWide 930 eigenCrossLitP10N0 +
      (gramNodeWeight 10 1 : ℤ) * pairsWide 930 eigenCrossLitP10N1 +
      (gramNodeWeight 10 2 : ℤ) * pairsWide 930 eigenCrossLitP10N2 +
      (gramNodeWeight 10 3 : ℤ) * pairsWide 930 eigenCrossLitP10N3 +
      (gramNodeWeight 10 4 : ℤ) * pairsWide 930 eigenCrossLitP10N4 +
      (gramNodeWeight 10 5 : ℤ) * pairsWide 930 eigenCrossLitP10N5 +
      (gramNodeWeight 10 6 : ℤ) * pairsWide 930 eigenCrossLitP10N6 +
      (gramNodeWeight 10 7 : ℤ) * pairsWide 930 eigenCrossLitP10N7 +
      (gramNodeWeight 10 8 : ℤ) * pairsWide 930 eigenCrossLitP10N8 +
      (gramNodeWeight 10 9 : ℤ) * pairsWide 930 eigenCrossLitP10N9 +
      (gramNodeWeight 10 10 : ℤ) * pairsWide 930 eigenCrossLitP10N10 +
      (gramNodeWeight 10 11 : ℤ) * pairsWide 930 eigenCrossLitP10N11 +
      (gramNodeWeight 10 12 : ℤ) * pairsWide 930 eigenCrossLitP10N12 +
      (gramNodeWeight 10 13 : ℤ) * pairsWide 930 eigenCrossLitP10N13 +
      (gramNodeWeight 10 14 : ℤ) * pairsWide 930 eigenCrossLitP10N14 +
      (gramNodeWeight 10 15 : ℤ) * pairsWide 930 eigenCrossLitP10N15 +
      (gramNodeWeight 10 16 : ℤ) * pairsWide 930 eigenCrossLitP10N16 +
      (gramNodeWeight 10 17 : ℤ) * pairsWide 930 eigenCrossLitP10N17 +
      (gramNodeWeight 10 18 : ℤ) * pairsWide 930 eigenCrossLitP10N18 +
      (gramNodeWeight 10 19 : ℤ) * pairsWide 930 eigenCrossLitP10N19 +
      (gramNodeWeight 10 20 : ℤ) * pairsWide 930 eigenCrossLitP10N20 +
      (gramNodeWeight 10 21 : ℤ) * pairsWide 930 eigenCrossLitP10N21 +
      (gramNodeWeight 10 22 : ℤ) * pairsWide 930 eigenCrossLitP10N22 +
      (gramNodeWeight 10 23 : ℤ) * pairsWide 930 eigenCrossLitP10N23 +
      (gramNodeWeight 10 24 : ℤ) * pairsWide 930 eigenCrossLitP10N24 +
      (gramNodeWeight 10 25 : ℤ) * pairsWide 930 eigenCrossLitP10N25 +
      (gramNodeWeight 10 26 : ℤ) * pairsWide 930 eigenCrossLitP10N26 +
      (gramNodeWeight 10 27 : ℤ) * pairsWide 930 eigenCrossLitP10N27 +
      (gramNodeWeight 10 28 : ℤ) * pairsWide 930 eigenCrossLitP10N28 +
      (gramNodeWeight 10 29 : ℤ) * pairsWide 930 eigenCrossLitP10N29 +
      (gramNodeWeight 10 30 : ℤ) * pairsWide 930 eigenCrossLitP10N30 +
      (gramNodeWeight 10 31 : ℤ) * pairsWide 930 eigenCrossLitP10N31 +
      zBias 256 930))

/-- The literal of panel `10` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP10 :
    (eigenCrossPanelLitP10 : ℤ) = eigenCrossPanelSum 10 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP10 : ℤ) =
      (gramNodeWeight 10 0 : ℤ) * pairsWide 930 eigenCrossLitP10N0 +
      (gramNodeWeight 10 1 : ℤ) * pairsWide 930 eigenCrossLitP10N1 +
      (gramNodeWeight 10 2 : ℤ) * pairsWide 930 eigenCrossLitP10N2 +
      (gramNodeWeight 10 3 : ℤ) * pairsWide 930 eigenCrossLitP10N3 +
      (gramNodeWeight 10 4 : ℤ) * pairsWide 930 eigenCrossLitP10N4 +
      (gramNodeWeight 10 5 : ℤ) * pairsWide 930 eigenCrossLitP10N5 +
      (gramNodeWeight 10 6 : ℤ) * pairsWide 930 eigenCrossLitP10N6 +
      (gramNodeWeight 10 7 : ℤ) * pairsWide 930 eigenCrossLitP10N7 +
      (gramNodeWeight 10 8 : ℤ) * pairsWide 930 eigenCrossLitP10N8 +
      (gramNodeWeight 10 9 : ℤ) * pairsWide 930 eigenCrossLitP10N9 +
      (gramNodeWeight 10 10 : ℤ) * pairsWide 930 eigenCrossLitP10N10 +
      (gramNodeWeight 10 11 : ℤ) * pairsWide 930 eigenCrossLitP10N11 +
      (gramNodeWeight 10 12 : ℤ) * pairsWide 930 eigenCrossLitP10N12 +
      (gramNodeWeight 10 13 : ℤ) * pairsWide 930 eigenCrossLitP10N13 +
      (gramNodeWeight 10 14 : ℤ) * pairsWide 930 eigenCrossLitP10N14 +
      (gramNodeWeight 10 15 : ℤ) * pairsWide 930 eigenCrossLitP10N15 +
      (gramNodeWeight 10 16 : ℤ) * pairsWide 930 eigenCrossLitP10N16 +
      (gramNodeWeight 10 17 : ℤ) * pairsWide 930 eigenCrossLitP10N17 +
      (gramNodeWeight 10 18 : ℤ) * pairsWide 930 eigenCrossLitP10N18 +
      (gramNodeWeight 10 19 : ℤ) * pairsWide 930 eigenCrossLitP10N19 +
      (gramNodeWeight 10 20 : ℤ) * pairsWide 930 eigenCrossLitP10N20 +
      (gramNodeWeight 10 21 : ℤ) * pairsWide 930 eigenCrossLitP10N21 +
      (gramNodeWeight 10 22 : ℤ) * pairsWide 930 eigenCrossLitP10N22 +
      (gramNodeWeight 10 23 : ℤ) * pairsWide 930 eigenCrossLitP10N23 +
      (gramNodeWeight 10 24 : ℤ) * pairsWide 930 eigenCrossLitP10N24 +
      (gramNodeWeight 10 25 : ℤ) * pairsWide 930 eigenCrossLitP10N25 +
      (gramNodeWeight 10 26 : ℤ) * pairsWide 930 eigenCrossLitP10N26 +
      (gramNodeWeight 10 27 : ℤ) * pairsWide 930 eigenCrossLitP10N27 +
      (gramNodeWeight 10 28 : ℤ) * pairsWide 930 eigenCrossLitP10N28 +
      (gramNodeWeight 10 29 : ℤ) * pairsWide 930 eigenCrossLitP10N29 +
      (gramNodeWeight 10 30 : ℤ) * pairsWide 930 eigenCrossLitP10N30 +
      (gramNodeWeight 10 31 : ℤ) * pairsWide 930 eigenCrossLitP10N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP10 : ℤ) =
          (gramNodeWeight 10 0 : ℤ) * pairsWide 930 eigenCrossLitP10N0 +
          (gramNodeWeight 10 1 : ℤ) * pairsWide 930 eigenCrossLitP10N1 +
          (gramNodeWeight 10 2 : ℤ) * pairsWide 930 eigenCrossLitP10N2 +
          (gramNodeWeight 10 3 : ℤ) * pairsWide 930 eigenCrossLitP10N3 +
          (gramNodeWeight 10 4 : ℤ) * pairsWide 930 eigenCrossLitP10N4 +
          (gramNodeWeight 10 5 : ℤ) * pairsWide 930 eigenCrossLitP10N5 +
          (gramNodeWeight 10 6 : ℤ) * pairsWide 930 eigenCrossLitP10N6 +
          (gramNodeWeight 10 7 : ℤ) * pairsWide 930 eigenCrossLitP10N7 +
          (gramNodeWeight 10 8 : ℤ) * pairsWide 930 eigenCrossLitP10N8 +
          (gramNodeWeight 10 9 : ℤ) * pairsWide 930 eigenCrossLitP10N9 +
          (gramNodeWeight 10 10 : ℤ) * pairsWide 930 eigenCrossLitP10N10 +
          (gramNodeWeight 10 11 : ℤ) * pairsWide 930 eigenCrossLitP10N11 +
          (gramNodeWeight 10 12 : ℤ) * pairsWide 930 eigenCrossLitP10N12 +
          (gramNodeWeight 10 13 : ℤ) * pairsWide 930 eigenCrossLitP10N13 +
          (gramNodeWeight 10 14 : ℤ) * pairsWide 930 eigenCrossLitP10N14 +
          (gramNodeWeight 10 15 : ℤ) * pairsWide 930 eigenCrossLitP10N15 +
          (gramNodeWeight 10 16 : ℤ) * pairsWide 930 eigenCrossLitP10N16 +
          (gramNodeWeight 10 17 : ℤ) * pairsWide 930 eigenCrossLitP10N17 +
          (gramNodeWeight 10 18 : ℤ) * pairsWide 930 eigenCrossLitP10N18 +
          (gramNodeWeight 10 19 : ℤ) * pairsWide 930 eigenCrossLitP10N19 +
          (gramNodeWeight 10 20 : ℤ) * pairsWide 930 eigenCrossLitP10N20 +
          (gramNodeWeight 10 21 : ℤ) * pairsWide 930 eigenCrossLitP10N21 +
          (gramNodeWeight 10 22 : ℤ) * pairsWide 930 eigenCrossLitP10N22 +
          (gramNodeWeight 10 23 : ℤ) * pairsWide 930 eigenCrossLitP10N23 +
          (gramNodeWeight 10 24 : ℤ) * pairsWide 930 eigenCrossLitP10N24 +
          (gramNodeWeight 10 25 : ℤ) * pairsWide 930 eigenCrossLitP10N25 +
          (gramNodeWeight 10 26 : ℤ) * pairsWide 930 eigenCrossLitP10N26 +
          (gramNodeWeight 10 27 : ℤ) * pairsWide 930 eigenCrossLitP10N27 +
          (gramNodeWeight 10 28 : ℤ) * pairsWide 930 eigenCrossLitP10N28 +
          (gramNodeWeight 10 29 : ℤ) * pairsWide 930 eigenCrossLitP10N29 +
          (gramNodeWeight 10 30 : ℤ) * pairsWide 930 eigenCrossLitP10N30 +
          (gramNodeWeight 10 31 : ℤ) * pairsWide 930 eigenCrossLitP10N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP10N0.1, eigenCrossP10N1.1, eigenCrossP10N2.1,
    eigenCrossP10N3.1, eigenCrossP10N4.1, eigenCrossP10N5.1,
    eigenCrossP10N6.1, eigenCrossP10N7.1, eigenCrossP10N8.1,
    eigenCrossP10N9.1, eigenCrossP10N10.1, eigenCrossP10N11.1,
    eigenCrossP10N12.1, eigenCrossP10N13.1, eigenCrossP10N14.1,
    eigenCrossP10N15.1, eigenCrossP10N16.1, eigenCrossP10N17.1,
    eigenCrossP10N18.1, eigenCrossP10N19.1, eigenCrossP10N20.1,
    eigenCrossP10N21.1, eigenCrossP10N22.1, eigenCrossP10N23.1,
    eigenCrossP10N24.1, eigenCrossP10N25.1, eigenCrossP10N26.1,
    eigenCrossP10N27.1, eigenCrossP10N28.1, eigenCrossP10N29.1,
    eigenCrossP10N30.1, eigenCrossP10N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
