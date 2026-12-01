/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P17A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P17B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P17A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P17B

/-!
# The kernel of the block of the eigenfunction on panel `17`

## Motivation

What do the `32` nodes of panel `17` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP17`, `eigenCrossAbsP17` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP17`, `eigenCrossPanelP17` (one example): the literal is
  `eigenCrossPanelSum 17` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P17A.lean` and `P17B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `17` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP17 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 17 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP17N0, eigenCrossFlagP17N1, eigenCrossFlagP17N2,
    eigenCrossFlagP17N3, eigenCrossFlagP17N4, eigenCrossFlagP17N5,
    eigenCrossFlagP17N6, eigenCrossFlagP17N7, eigenCrossFlagP17N8,
    eigenCrossFlagP17N9, eigenCrossFlagP17N10, eigenCrossFlagP17N11,
    eigenCrossFlagP17N12, eigenCrossFlagP17N13, eigenCrossFlagP17N14,
    eigenCrossFlagP17N15, eigenCrossFlagP17N16, eigenCrossFlagP17N17,
    eigenCrossFlagP17N18, eigenCrossFlagP17N19, eigenCrossFlagP17N20,
    eigenCrossFlagP17N21, eigenCrossFlagP17N22, eigenCrossFlagP17N23,
    eigenCrossFlagP17N24, eigenCrossFlagP17N25, eigenCrossFlagP17N26,
    eigenCrossFlagP17N27, eigenCrossFlagP17N28, eigenCrossFlagP17N29,
    eigenCrossFlagP17N30, eigenCrossFlagP17N31]

/-- At all `32` nodes of panel `17` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP17 : ∀ i < 32, eigenCrossAbsOk 17 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP17N0.2, eigenCrossP17N1.2, eigenCrossP17N2.2,
    eigenCrossP17N3.2, eigenCrossP17N4.2, eigenCrossP17N5.2,
    eigenCrossP17N6.2, eigenCrossP17N7.2, eigenCrossP17N8.2,
    eigenCrossP17N9.2, eigenCrossP17N10.2, eigenCrossP17N11.2,
    eigenCrossP17N12.2, eigenCrossP17N13.2, eigenCrossP17N14.2,
    eigenCrossP17N15.2, eigenCrossP17N16.2, eigenCrossP17N17.2,
    eigenCrossP17N18.2, eigenCrossP17N19.2, eigenCrossP17N20.2,
    eigenCrossP17N21.2, eigenCrossP17N22.2, eigenCrossP17N23.2,
    eigenCrossP17N24.2, eigenCrossP17N25.2, eigenCrossP17N26.2,
    eigenCrossP17N27.2, eigenCrossP17N28.2, eigenCrossP17N29.2,
    eigenCrossP17N30.2, eigenCrossP17N31.2]

/-- The pair rows of the `32` nodes of panel `17` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP17 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 17 0 : ℤ) * pairsWide 930 eigenCrossLitP17N0 +
      (gramNodeWeight 17 1 : ℤ) * pairsWide 930 eigenCrossLitP17N1 +
      (gramNodeWeight 17 2 : ℤ) * pairsWide 930 eigenCrossLitP17N2 +
      (gramNodeWeight 17 3 : ℤ) * pairsWide 930 eigenCrossLitP17N3 +
      (gramNodeWeight 17 4 : ℤ) * pairsWide 930 eigenCrossLitP17N4 +
      (gramNodeWeight 17 5 : ℤ) * pairsWide 930 eigenCrossLitP17N5 +
      (gramNodeWeight 17 6 : ℤ) * pairsWide 930 eigenCrossLitP17N6 +
      (gramNodeWeight 17 7 : ℤ) * pairsWide 930 eigenCrossLitP17N7 +
      (gramNodeWeight 17 8 : ℤ) * pairsWide 930 eigenCrossLitP17N8 +
      (gramNodeWeight 17 9 : ℤ) * pairsWide 930 eigenCrossLitP17N9 +
      (gramNodeWeight 17 10 : ℤ) * pairsWide 930 eigenCrossLitP17N10 +
      (gramNodeWeight 17 11 : ℤ) * pairsWide 930 eigenCrossLitP17N11 +
      (gramNodeWeight 17 12 : ℤ) * pairsWide 930 eigenCrossLitP17N12 +
      (gramNodeWeight 17 13 : ℤ) * pairsWide 930 eigenCrossLitP17N13 +
      (gramNodeWeight 17 14 : ℤ) * pairsWide 930 eigenCrossLitP17N14 +
      (gramNodeWeight 17 15 : ℤ) * pairsWide 930 eigenCrossLitP17N15 +
      (gramNodeWeight 17 16 : ℤ) * pairsWide 930 eigenCrossLitP17N16 +
      (gramNodeWeight 17 17 : ℤ) * pairsWide 930 eigenCrossLitP17N17 +
      (gramNodeWeight 17 18 : ℤ) * pairsWide 930 eigenCrossLitP17N18 +
      (gramNodeWeight 17 19 : ℤ) * pairsWide 930 eigenCrossLitP17N19 +
      (gramNodeWeight 17 20 : ℤ) * pairsWide 930 eigenCrossLitP17N20 +
      (gramNodeWeight 17 21 : ℤ) * pairsWide 930 eigenCrossLitP17N21 +
      (gramNodeWeight 17 22 : ℤ) * pairsWide 930 eigenCrossLitP17N22 +
      (gramNodeWeight 17 23 : ℤ) * pairsWide 930 eigenCrossLitP17N23 +
      (gramNodeWeight 17 24 : ℤ) * pairsWide 930 eigenCrossLitP17N24 +
      (gramNodeWeight 17 25 : ℤ) * pairsWide 930 eigenCrossLitP17N25 +
      (gramNodeWeight 17 26 : ℤ) * pairsWide 930 eigenCrossLitP17N26 +
      (gramNodeWeight 17 27 : ℤ) * pairsWide 930 eigenCrossLitP17N27 +
      (gramNodeWeight 17 28 : ℤ) * pairsWide 930 eigenCrossLitP17N28 +
      (gramNodeWeight 17 29 : ℤ) * pairsWide 930 eigenCrossLitP17N29 +
      (gramNodeWeight 17 30 : ℤ) * pairsWide 930 eigenCrossLitP17N30 +
      (gramNodeWeight 17 31 : ℤ) * pairsWide 930 eigenCrossLitP17N31 +
      zBias 256 930))

/-- The literal of panel `17` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP17 :
    (eigenCrossPanelLitP17 : ℤ) = eigenCrossPanelSum 17 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP17 : ℤ) =
      (gramNodeWeight 17 0 : ℤ) * pairsWide 930 eigenCrossLitP17N0 +
      (gramNodeWeight 17 1 : ℤ) * pairsWide 930 eigenCrossLitP17N1 +
      (gramNodeWeight 17 2 : ℤ) * pairsWide 930 eigenCrossLitP17N2 +
      (gramNodeWeight 17 3 : ℤ) * pairsWide 930 eigenCrossLitP17N3 +
      (gramNodeWeight 17 4 : ℤ) * pairsWide 930 eigenCrossLitP17N4 +
      (gramNodeWeight 17 5 : ℤ) * pairsWide 930 eigenCrossLitP17N5 +
      (gramNodeWeight 17 6 : ℤ) * pairsWide 930 eigenCrossLitP17N6 +
      (gramNodeWeight 17 7 : ℤ) * pairsWide 930 eigenCrossLitP17N7 +
      (gramNodeWeight 17 8 : ℤ) * pairsWide 930 eigenCrossLitP17N8 +
      (gramNodeWeight 17 9 : ℤ) * pairsWide 930 eigenCrossLitP17N9 +
      (gramNodeWeight 17 10 : ℤ) * pairsWide 930 eigenCrossLitP17N10 +
      (gramNodeWeight 17 11 : ℤ) * pairsWide 930 eigenCrossLitP17N11 +
      (gramNodeWeight 17 12 : ℤ) * pairsWide 930 eigenCrossLitP17N12 +
      (gramNodeWeight 17 13 : ℤ) * pairsWide 930 eigenCrossLitP17N13 +
      (gramNodeWeight 17 14 : ℤ) * pairsWide 930 eigenCrossLitP17N14 +
      (gramNodeWeight 17 15 : ℤ) * pairsWide 930 eigenCrossLitP17N15 +
      (gramNodeWeight 17 16 : ℤ) * pairsWide 930 eigenCrossLitP17N16 +
      (gramNodeWeight 17 17 : ℤ) * pairsWide 930 eigenCrossLitP17N17 +
      (gramNodeWeight 17 18 : ℤ) * pairsWide 930 eigenCrossLitP17N18 +
      (gramNodeWeight 17 19 : ℤ) * pairsWide 930 eigenCrossLitP17N19 +
      (gramNodeWeight 17 20 : ℤ) * pairsWide 930 eigenCrossLitP17N20 +
      (gramNodeWeight 17 21 : ℤ) * pairsWide 930 eigenCrossLitP17N21 +
      (gramNodeWeight 17 22 : ℤ) * pairsWide 930 eigenCrossLitP17N22 +
      (gramNodeWeight 17 23 : ℤ) * pairsWide 930 eigenCrossLitP17N23 +
      (gramNodeWeight 17 24 : ℤ) * pairsWide 930 eigenCrossLitP17N24 +
      (gramNodeWeight 17 25 : ℤ) * pairsWide 930 eigenCrossLitP17N25 +
      (gramNodeWeight 17 26 : ℤ) * pairsWide 930 eigenCrossLitP17N26 +
      (gramNodeWeight 17 27 : ℤ) * pairsWide 930 eigenCrossLitP17N27 +
      (gramNodeWeight 17 28 : ℤ) * pairsWide 930 eigenCrossLitP17N28 +
      (gramNodeWeight 17 29 : ℤ) * pairsWide 930 eigenCrossLitP17N29 +
      (gramNodeWeight 17 30 : ℤ) * pairsWide 930 eigenCrossLitP17N30 +
      (gramNodeWeight 17 31 : ℤ) * pairsWide 930 eigenCrossLitP17N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP17 : ℤ) =
          (gramNodeWeight 17 0 : ℤ) * pairsWide 930 eigenCrossLitP17N0 +
          (gramNodeWeight 17 1 : ℤ) * pairsWide 930 eigenCrossLitP17N1 +
          (gramNodeWeight 17 2 : ℤ) * pairsWide 930 eigenCrossLitP17N2 +
          (gramNodeWeight 17 3 : ℤ) * pairsWide 930 eigenCrossLitP17N3 +
          (gramNodeWeight 17 4 : ℤ) * pairsWide 930 eigenCrossLitP17N4 +
          (gramNodeWeight 17 5 : ℤ) * pairsWide 930 eigenCrossLitP17N5 +
          (gramNodeWeight 17 6 : ℤ) * pairsWide 930 eigenCrossLitP17N6 +
          (gramNodeWeight 17 7 : ℤ) * pairsWide 930 eigenCrossLitP17N7 +
          (gramNodeWeight 17 8 : ℤ) * pairsWide 930 eigenCrossLitP17N8 +
          (gramNodeWeight 17 9 : ℤ) * pairsWide 930 eigenCrossLitP17N9 +
          (gramNodeWeight 17 10 : ℤ) * pairsWide 930 eigenCrossLitP17N10 +
          (gramNodeWeight 17 11 : ℤ) * pairsWide 930 eigenCrossLitP17N11 +
          (gramNodeWeight 17 12 : ℤ) * pairsWide 930 eigenCrossLitP17N12 +
          (gramNodeWeight 17 13 : ℤ) * pairsWide 930 eigenCrossLitP17N13 +
          (gramNodeWeight 17 14 : ℤ) * pairsWide 930 eigenCrossLitP17N14 +
          (gramNodeWeight 17 15 : ℤ) * pairsWide 930 eigenCrossLitP17N15 +
          (gramNodeWeight 17 16 : ℤ) * pairsWide 930 eigenCrossLitP17N16 +
          (gramNodeWeight 17 17 : ℤ) * pairsWide 930 eigenCrossLitP17N17 +
          (gramNodeWeight 17 18 : ℤ) * pairsWide 930 eigenCrossLitP17N18 +
          (gramNodeWeight 17 19 : ℤ) * pairsWide 930 eigenCrossLitP17N19 +
          (gramNodeWeight 17 20 : ℤ) * pairsWide 930 eigenCrossLitP17N20 +
          (gramNodeWeight 17 21 : ℤ) * pairsWide 930 eigenCrossLitP17N21 +
          (gramNodeWeight 17 22 : ℤ) * pairsWide 930 eigenCrossLitP17N22 +
          (gramNodeWeight 17 23 : ℤ) * pairsWide 930 eigenCrossLitP17N23 +
          (gramNodeWeight 17 24 : ℤ) * pairsWide 930 eigenCrossLitP17N24 +
          (gramNodeWeight 17 25 : ℤ) * pairsWide 930 eigenCrossLitP17N25 +
          (gramNodeWeight 17 26 : ℤ) * pairsWide 930 eigenCrossLitP17N26 +
          (gramNodeWeight 17 27 : ℤ) * pairsWide 930 eigenCrossLitP17N27 +
          (gramNodeWeight 17 28 : ℤ) * pairsWide 930 eigenCrossLitP17N28 +
          (gramNodeWeight 17 29 : ℤ) * pairsWide 930 eigenCrossLitP17N29 +
          (gramNodeWeight 17 30 : ℤ) * pairsWide 930 eigenCrossLitP17N30 +
          (gramNodeWeight 17 31 : ℤ) * pairsWide 930 eigenCrossLitP17N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP17N0.1, eigenCrossP17N1.1, eigenCrossP17N2.1,
    eigenCrossP17N3.1, eigenCrossP17N4.1, eigenCrossP17N5.1,
    eigenCrossP17N6.1, eigenCrossP17N7.1, eigenCrossP17N8.1,
    eigenCrossP17N9.1, eigenCrossP17N10.1, eigenCrossP17N11.1,
    eigenCrossP17N12.1, eigenCrossP17N13.1, eigenCrossP17N14.1,
    eigenCrossP17N15.1, eigenCrossP17N16.1, eigenCrossP17N17.1,
    eigenCrossP17N18.1, eigenCrossP17N19.1, eigenCrossP17N20.1,
    eigenCrossP17N21.1, eigenCrossP17N22.1, eigenCrossP17N23.1,
    eigenCrossP17N24.1, eigenCrossP17N25.1, eigenCrossP17N26.1,
    eigenCrossP17N27.1, eigenCrossP17N28.1, eigenCrossP17N29.1,
    eigenCrossP17N30.1, eigenCrossP17N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
