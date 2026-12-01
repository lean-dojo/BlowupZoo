/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P26A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P26B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P26A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P26B

/-!
# The kernel of the block of the eigenfunction on panel `26`

## Motivation

What do the `32` nodes of panel `26` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP26`, `eigenCrossAbsP26` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP26`, `eigenCrossPanelP26` (one example): the literal is
  `eigenCrossPanelSum 26` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P26A.lean` and `P26B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `26` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP26 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 26 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP26N0, eigenCrossFlagP26N1, eigenCrossFlagP26N2,
    eigenCrossFlagP26N3, eigenCrossFlagP26N4, eigenCrossFlagP26N5,
    eigenCrossFlagP26N6, eigenCrossFlagP26N7, eigenCrossFlagP26N8,
    eigenCrossFlagP26N9, eigenCrossFlagP26N10, eigenCrossFlagP26N11,
    eigenCrossFlagP26N12, eigenCrossFlagP26N13, eigenCrossFlagP26N14,
    eigenCrossFlagP26N15, eigenCrossFlagP26N16, eigenCrossFlagP26N17,
    eigenCrossFlagP26N18, eigenCrossFlagP26N19, eigenCrossFlagP26N20,
    eigenCrossFlagP26N21, eigenCrossFlagP26N22, eigenCrossFlagP26N23,
    eigenCrossFlagP26N24, eigenCrossFlagP26N25, eigenCrossFlagP26N26,
    eigenCrossFlagP26N27, eigenCrossFlagP26N28, eigenCrossFlagP26N29,
    eigenCrossFlagP26N30, eigenCrossFlagP26N31]

/-- At all `32` nodes of panel `26` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP26 : ∀ i < 32, eigenCrossAbsOk 26 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP26N0.2, eigenCrossP26N1.2, eigenCrossP26N2.2,
    eigenCrossP26N3.2, eigenCrossP26N4.2, eigenCrossP26N5.2,
    eigenCrossP26N6.2, eigenCrossP26N7.2, eigenCrossP26N8.2,
    eigenCrossP26N9.2, eigenCrossP26N10.2, eigenCrossP26N11.2,
    eigenCrossP26N12.2, eigenCrossP26N13.2, eigenCrossP26N14.2,
    eigenCrossP26N15.2, eigenCrossP26N16.2, eigenCrossP26N17.2,
    eigenCrossP26N18.2, eigenCrossP26N19.2, eigenCrossP26N20.2,
    eigenCrossP26N21.2, eigenCrossP26N22.2, eigenCrossP26N23.2,
    eigenCrossP26N24.2, eigenCrossP26N25.2, eigenCrossP26N26.2,
    eigenCrossP26N27.2, eigenCrossP26N28.2, eigenCrossP26N29.2,
    eigenCrossP26N30.2, eigenCrossP26N31.2]

/-- The pair rows of the `32` nodes of panel `26` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP26 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 26 0 : ℤ) * pairsWide 930 eigenCrossLitP26N0 +
      (gramNodeWeight 26 1 : ℤ) * pairsWide 930 eigenCrossLitP26N1 +
      (gramNodeWeight 26 2 : ℤ) * pairsWide 930 eigenCrossLitP26N2 +
      (gramNodeWeight 26 3 : ℤ) * pairsWide 930 eigenCrossLitP26N3 +
      (gramNodeWeight 26 4 : ℤ) * pairsWide 930 eigenCrossLitP26N4 +
      (gramNodeWeight 26 5 : ℤ) * pairsWide 930 eigenCrossLitP26N5 +
      (gramNodeWeight 26 6 : ℤ) * pairsWide 930 eigenCrossLitP26N6 +
      (gramNodeWeight 26 7 : ℤ) * pairsWide 930 eigenCrossLitP26N7 +
      (gramNodeWeight 26 8 : ℤ) * pairsWide 930 eigenCrossLitP26N8 +
      (gramNodeWeight 26 9 : ℤ) * pairsWide 930 eigenCrossLitP26N9 +
      (gramNodeWeight 26 10 : ℤ) * pairsWide 930 eigenCrossLitP26N10 +
      (gramNodeWeight 26 11 : ℤ) * pairsWide 930 eigenCrossLitP26N11 +
      (gramNodeWeight 26 12 : ℤ) * pairsWide 930 eigenCrossLitP26N12 +
      (gramNodeWeight 26 13 : ℤ) * pairsWide 930 eigenCrossLitP26N13 +
      (gramNodeWeight 26 14 : ℤ) * pairsWide 930 eigenCrossLitP26N14 +
      (gramNodeWeight 26 15 : ℤ) * pairsWide 930 eigenCrossLitP26N15 +
      (gramNodeWeight 26 16 : ℤ) * pairsWide 930 eigenCrossLitP26N16 +
      (gramNodeWeight 26 17 : ℤ) * pairsWide 930 eigenCrossLitP26N17 +
      (gramNodeWeight 26 18 : ℤ) * pairsWide 930 eigenCrossLitP26N18 +
      (gramNodeWeight 26 19 : ℤ) * pairsWide 930 eigenCrossLitP26N19 +
      (gramNodeWeight 26 20 : ℤ) * pairsWide 930 eigenCrossLitP26N20 +
      (gramNodeWeight 26 21 : ℤ) * pairsWide 930 eigenCrossLitP26N21 +
      (gramNodeWeight 26 22 : ℤ) * pairsWide 930 eigenCrossLitP26N22 +
      (gramNodeWeight 26 23 : ℤ) * pairsWide 930 eigenCrossLitP26N23 +
      (gramNodeWeight 26 24 : ℤ) * pairsWide 930 eigenCrossLitP26N24 +
      (gramNodeWeight 26 25 : ℤ) * pairsWide 930 eigenCrossLitP26N25 +
      (gramNodeWeight 26 26 : ℤ) * pairsWide 930 eigenCrossLitP26N26 +
      (gramNodeWeight 26 27 : ℤ) * pairsWide 930 eigenCrossLitP26N27 +
      (gramNodeWeight 26 28 : ℤ) * pairsWide 930 eigenCrossLitP26N28 +
      (gramNodeWeight 26 29 : ℤ) * pairsWide 930 eigenCrossLitP26N29 +
      (gramNodeWeight 26 30 : ℤ) * pairsWide 930 eigenCrossLitP26N30 +
      (gramNodeWeight 26 31 : ℤ) * pairsWide 930 eigenCrossLitP26N31 +
      zBias 256 930))

/-- The literal of panel `26` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP26 :
    (eigenCrossPanelLitP26 : ℤ) = eigenCrossPanelSum 26 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP26 : ℤ) =
      (gramNodeWeight 26 0 : ℤ) * pairsWide 930 eigenCrossLitP26N0 +
      (gramNodeWeight 26 1 : ℤ) * pairsWide 930 eigenCrossLitP26N1 +
      (gramNodeWeight 26 2 : ℤ) * pairsWide 930 eigenCrossLitP26N2 +
      (gramNodeWeight 26 3 : ℤ) * pairsWide 930 eigenCrossLitP26N3 +
      (gramNodeWeight 26 4 : ℤ) * pairsWide 930 eigenCrossLitP26N4 +
      (gramNodeWeight 26 5 : ℤ) * pairsWide 930 eigenCrossLitP26N5 +
      (gramNodeWeight 26 6 : ℤ) * pairsWide 930 eigenCrossLitP26N6 +
      (gramNodeWeight 26 7 : ℤ) * pairsWide 930 eigenCrossLitP26N7 +
      (gramNodeWeight 26 8 : ℤ) * pairsWide 930 eigenCrossLitP26N8 +
      (gramNodeWeight 26 9 : ℤ) * pairsWide 930 eigenCrossLitP26N9 +
      (gramNodeWeight 26 10 : ℤ) * pairsWide 930 eigenCrossLitP26N10 +
      (gramNodeWeight 26 11 : ℤ) * pairsWide 930 eigenCrossLitP26N11 +
      (gramNodeWeight 26 12 : ℤ) * pairsWide 930 eigenCrossLitP26N12 +
      (gramNodeWeight 26 13 : ℤ) * pairsWide 930 eigenCrossLitP26N13 +
      (gramNodeWeight 26 14 : ℤ) * pairsWide 930 eigenCrossLitP26N14 +
      (gramNodeWeight 26 15 : ℤ) * pairsWide 930 eigenCrossLitP26N15 +
      (gramNodeWeight 26 16 : ℤ) * pairsWide 930 eigenCrossLitP26N16 +
      (gramNodeWeight 26 17 : ℤ) * pairsWide 930 eigenCrossLitP26N17 +
      (gramNodeWeight 26 18 : ℤ) * pairsWide 930 eigenCrossLitP26N18 +
      (gramNodeWeight 26 19 : ℤ) * pairsWide 930 eigenCrossLitP26N19 +
      (gramNodeWeight 26 20 : ℤ) * pairsWide 930 eigenCrossLitP26N20 +
      (gramNodeWeight 26 21 : ℤ) * pairsWide 930 eigenCrossLitP26N21 +
      (gramNodeWeight 26 22 : ℤ) * pairsWide 930 eigenCrossLitP26N22 +
      (gramNodeWeight 26 23 : ℤ) * pairsWide 930 eigenCrossLitP26N23 +
      (gramNodeWeight 26 24 : ℤ) * pairsWide 930 eigenCrossLitP26N24 +
      (gramNodeWeight 26 25 : ℤ) * pairsWide 930 eigenCrossLitP26N25 +
      (gramNodeWeight 26 26 : ℤ) * pairsWide 930 eigenCrossLitP26N26 +
      (gramNodeWeight 26 27 : ℤ) * pairsWide 930 eigenCrossLitP26N27 +
      (gramNodeWeight 26 28 : ℤ) * pairsWide 930 eigenCrossLitP26N28 +
      (gramNodeWeight 26 29 : ℤ) * pairsWide 930 eigenCrossLitP26N29 +
      (gramNodeWeight 26 30 : ℤ) * pairsWide 930 eigenCrossLitP26N30 +
      (gramNodeWeight 26 31 : ℤ) * pairsWide 930 eigenCrossLitP26N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP26 : ℤ) =
          (gramNodeWeight 26 0 : ℤ) * pairsWide 930 eigenCrossLitP26N0 +
          (gramNodeWeight 26 1 : ℤ) * pairsWide 930 eigenCrossLitP26N1 +
          (gramNodeWeight 26 2 : ℤ) * pairsWide 930 eigenCrossLitP26N2 +
          (gramNodeWeight 26 3 : ℤ) * pairsWide 930 eigenCrossLitP26N3 +
          (gramNodeWeight 26 4 : ℤ) * pairsWide 930 eigenCrossLitP26N4 +
          (gramNodeWeight 26 5 : ℤ) * pairsWide 930 eigenCrossLitP26N5 +
          (gramNodeWeight 26 6 : ℤ) * pairsWide 930 eigenCrossLitP26N6 +
          (gramNodeWeight 26 7 : ℤ) * pairsWide 930 eigenCrossLitP26N7 +
          (gramNodeWeight 26 8 : ℤ) * pairsWide 930 eigenCrossLitP26N8 +
          (gramNodeWeight 26 9 : ℤ) * pairsWide 930 eigenCrossLitP26N9 +
          (gramNodeWeight 26 10 : ℤ) * pairsWide 930 eigenCrossLitP26N10 +
          (gramNodeWeight 26 11 : ℤ) * pairsWide 930 eigenCrossLitP26N11 +
          (gramNodeWeight 26 12 : ℤ) * pairsWide 930 eigenCrossLitP26N12 +
          (gramNodeWeight 26 13 : ℤ) * pairsWide 930 eigenCrossLitP26N13 +
          (gramNodeWeight 26 14 : ℤ) * pairsWide 930 eigenCrossLitP26N14 +
          (gramNodeWeight 26 15 : ℤ) * pairsWide 930 eigenCrossLitP26N15 +
          (gramNodeWeight 26 16 : ℤ) * pairsWide 930 eigenCrossLitP26N16 +
          (gramNodeWeight 26 17 : ℤ) * pairsWide 930 eigenCrossLitP26N17 +
          (gramNodeWeight 26 18 : ℤ) * pairsWide 930 eigenCrossLitP26N18 +
          (gramNodeWeight 26 19 : ℤ) * pairsWide 930 eigenCrossLitP26N19 +
          (gramNodeWeight 26 20 : ℤ) * pairsWide 930 eigenCrossLitP26N20 +
          (gramNodeWeight 26 21 : ℤ) * pairsWide 930 eigenCrossLitP26N21 +
          (gramNodeWeight 26 22 : ℤ) * pairsWide 930 eigenCrossLitP26N22 +
          (gramNodeWeight 26 23 : ℤ) * pairsWide 930 eigenCrossLitP26N23 +
          (gramNodeWeight 26 24 : ℤ) * pairsWide 930 eigenCrossLitP26N24 +
          (gramNodeWeight 26 25 : ℤ) * pairsWide 930 eigenCrossLitP26N25 +
          (gramNodeWeight 26 26 : ℤ) * pairsWide 930 eigenCrossLitP26N26 +
          (gramNodeWeight 26 27 : ℤ) * pairsWide 930 eigenCrossLitP26N27 +
          (gramNodeWeight 26 28 : ℤ) * pairsWide 930 eigenCrossLitP26N28 +
          (gramNodeWeight 26 29 : ℤ) * pairsWide 930 eigenCrossLitP26N29 +
          (gramNodeWeight 26 30 : ℤ) * pairsWide 930 eigenCrossLitP26N30 +
          (gramNodeWeight 26 31 : ℤ) * pairsWide 930 eigenCrossLitP26N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP26N0.1, eigenCrossP26N1.1, eigenCrossP26N2.1,
    eigenCrossP26N3.1, eigenCrossP26N4.1, eigenCrossP26N5.1,
    eigenCrossP26N6.1, eigenCrossP26N7.1, eigenCrossP26N8.1,
    eigenCrossP26N9.1, eigenCrossP26N10.1, eigenCrossP26N11.1,
    eigenCrossP26N12.1, eigenCrossP26N13.1, eigenCrossP26N14.1,
    eigenCrossP26N15.1, eigenCrossP26N16.1, eigenCrossP26N17.1,
    eigenCrossP26N18.1, eigenCrossP26N19.1, eigenCrossP26N20.1,
    eigenCrossP26N21.1, eigenCrossP26N22.1, eigenCrossP26N23.1,
    eigenCrossP26N24.1, eigenCrossP26N25.1, eigenCrossP26N26.1,
    eigenCrossP26N27.1, eigenCrossP26N28.1, eigenCrossP26N29.1,
    eigenCrossP26N30.1, eigenCrossP26N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
