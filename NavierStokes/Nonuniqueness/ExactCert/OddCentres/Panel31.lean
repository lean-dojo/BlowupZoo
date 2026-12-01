/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P31A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P31B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P31A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P31B

/-!
# The kernel of the block of the eigenfunction on panel `31`

## Motivation

What do the `32` nodes of panel `31` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP31`, `eigenCrossAbsP31` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP31`, `eigenCrossPanelP31` (one example): the literal is
  `eigenCrossPanelSum 31` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P31A.lean` and `P31B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `31` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP31 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 31 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP31N0, eigenCrossFlagP31N1, eigenCrossFlagP31N2,
    eigenCrossFlagP31N3, eigenCrossFlagP31N4, eigenCrossFlagP31N5,
    eigenCrossFlagP31N6, eigenCrossFlagP31N7, eigenCrossFlagP31N8,
    eigenCrossFlagP31N9, eigenCrossFlagP31N10, eigenCrossFlagP31N11,
    eigenCrossFlagP31N12, eigenCrossFlagP31N13, eigenCrossFlagP31N14,
    eigenCrossFlagP31N15, eigenCrossFlagP31N16, eigenCrossFlagP31N17,
    eigenCrossFlagP31N18, eigenCrossFlagP31N19, eigenCrossFlagP31N20,
    eigenCrossFlagP31N21, eigenCrossFlagP31N22, eigenCrossFlagP31N23,
    eigenCrossFlagP31N24, eigenCrossFlagP31N25, eigenCrossFlagP31N26,
    eigenCrossFlagP31N27, eigenCrossFlagP31N28, eigenCrossFlagP31N29,
    eigenCrossFlagP31N30, eigenCrossFlagP31N31]

/-- At all `32` nodes of panel `31` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP31 : ∀ i < 32, eigenCrossAbsOk 31 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP31N0.2, eigenCrossP31N1.2, eigenCrossP31N2.2,
    eigenCrossP31N3.2, eigenCrossP31N4.2, eigenCrossP31N5.2,
    eigenCrossP31N6.2, eigenCrossP31N7.2, eigenCrossP31N8.2,
    eigenCrossP31N9.2, eigenCrossP31N10.2, eigenCrossP31N11.2,
    eigenCrossP31N12.2, eigenCrossP31N13.2, eigenCrossP31N14.2,
    eigenCrossP31N15.2, eigenCrossP31N16.2, eigenCrossP31N17.2,
    eigenCrossP31N18.2, eigenCrossP31N19.2, eigenCrossP31N20.2,
    eigenCrossP31N21.2, eigenCrossP31N22.2, eigenCrossP31N23.2,
    eigenCrossP31N24.2, eigenCrossP31N25.2, eigenCrossP31N26.2,
    eigenCrossP31N27.2, eigenCrossP31N28.2, eigenCrossP31N29.2,
    eigenCrossP31N30.2, eigenCrossP31N31.2]

/-- The pair rows of the `32` nodes of panel `31` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP31 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 31 0 : ℤ) * pairsWide 930 eigenCrossLitP31N0 +
      (gramNodeWeight 31 1 : ℤ) * pairsWide 930 eigenCrossLitP31N1 +
      (gramNodeWeight 31 2 : ℤ) * pairsWide 930 eigenCrossLitP31N2 +
      (gramNodeWeight 31 3 : ℤ) * pairsWide 930 eigenCrossLitP31N3 +
      (gramNodeWeight 31 4 : ℤ) * pairsWide 930 eigenCrossLitP31N4 +
      (gramNodeWeight 31 5 : ℤ) * pairsWide 930 eigenCrossLitP31N5 +
      (gramNodeWeight 31 6 : ℤ) * pairsWide 930 eigenCrossLitP31N6 +
      (gramNodeWeight 31 7 : ℤ) * pairsWide 930 eigenCrossLitP31N7 +
      (gramNodeWeight 31 8 : ℤ) * pairsWide 930 eigenCrossLitP31N8 +
      (gramNodeWeight 31 9 : ℤ) * pairsWide 930 eigenCrossLitP31N9 +
      (gramNodeWeight 31 10 : ℤ) * pairsWide 930 eigenCrossLitP31N10 +
      (gramNodeWeight 31 11 : ℤ) * pairsWide 930 eigenCrossLitP31N11 +
      (gramNodeWeight 31 12 : ℤ) * pairsWide 930 eigenCrossLitP31N12 +
      (gramNodeWeight 31 13 : ℤ) * pairsWide 930 eigenCrossLitP31N13 +
      (gramNodeWeight 31 14 : ℤ) * pairsWide 930 eigenCrossLitP31N14 +
      (gramNodeWeight 31 15 : ℤ) * pairsWide 930 eigenCrossLitP31N15 +
      (gramNodeWeight 31 16 : ℤ) * pairsWide 930 eigenCrossLitP31N16 +
      (gramNodeWeight 31 17 : ℤ) * pairsWide 930 eigenCrossLitP31N17 +
      (gramNodeWeight 31 18 : ℤ) * pairsWide 930 eigenCrossLitP31N18 +
      (gramNodeWeight 31 19 : ℤ) * pairsWide 930 eigenCrossLitP31N19 +
      (gramNodeWeight 31 20 : ℤ) * pairsWide 930 eigenCrossLitP31N20 +
      (gramNodeWeight 31 21 : ℤ) * pairsWide 930 eigenCrossLitP31N21 +
      (gramNodeWeight 31 22 : ℤ) * pairsWide 930 eigenCrossLitP31N22 +
      (gramNodeWeight 31 23 : ℤ) * pairsWide 930 eigenCrossLitP31N23 +
      (gramNodeWeight 31 24 : ℤ) * pairsWide 930 eigenCrossLitP31N24 +
      (gramNodeWeight 31 25 : ℤ) * pairsWide 930 eigenCrossLitP31N25 +
      (gramNodeWeight 31 26 : ℤ) * pairsWide 930 eigenCrossLitP31N26 +
      (gramNodeWeight 31 27 : ℤ) * pairsWide 930 eigenCrossLitP31N27 +
      (gramNodeWeight 31 28 : ℤ) * pairsWide 930 eigenCrossLitP31N28 +
      (gramNodeWeight 31 29 : ℤ) * pairsWide 930 eigenCrossLitP31N29 +
      (gramNodeWeight 31 30 : ℤ) * pairsWide 930 eigenCrossLitP31N30 +
      (gramNodeWeight 31 31 : ℤ) * pairsWide 930 eigenCrossLitP31N31 +
      zBias 256 930))

/-- The literal of panel `31` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP31 :
    (eigenCrossPanelLitP31 : ℤ) = eigenCrossPanelSum 31 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP31 : ℤ) =
      (gramNodeWeight 31 0 : ℤ) * pairsWide 930 eigenCrossLitP31N0 +
      (gramNodeWeight 31 1 : ℤ) * pairsWide 930 eigenCrossLitP31N1 +
      (gramNodeWeight 31 2 : ℤ) * pairsWide 930 eigenCrossLitP31N2 +
      (gramNodeWeight 31 3 : ℤ) * pairsWide 930 eigenCrossLitP31N3 +
      (gramNodeWeight 31 4 : ℤ) * pairsWide 930 eigenCrossLitP31N4 +
      (gramNodeWeight 31 5 : ℤ) * pairsWide 930 eigenCrossLitP31N5 +
      (gramNodeWeight 31 6 : ℤ) * pairsWide 930 eigenCrossLitP31N6 +
      (gramNodeWeight 31 7 : ℤ) * pairsWide 930 eigenCrossLitP31N7 +
      (gramNodeWeight 31 8 : ℤ) * pairsWide 930 eigenCrossLitP31N8 +
      (gramNodeWeight 31 9 : ℤ) * pairsWide 930 eigenCrossLitP31N9 +
      (gramNodeWeight 31 10 : ℤ) * pairsWide 930 eigenCrossLitP31N10 +
      (gramNodeWeight 31 11 : ℤ) * pairsWide 930 eigenCrossLitP31N11 +
      (gramNodeWeight 31 12 : ℤ) * pairsWide 930 eigenCrossLitP31N12 +
      (gramNodeWeight 31 13 : ℤ) * pairsWide 930 eigenCrossLitP31N13 +
      (gramNodeWeight 31 14 : ℤ) * pairsWide 930 eigenCrossLitP31N14 +
      (gramNodeWeight 31 15 : ℤ) * pairsWide 930 eigenCrossLitP31N15 +
      (gramNodeWeight 31 16 : ℤ) * pairsWide 930 eigenCrossLitP31N16 +
      (gramNodeWeight 31 17 : ℤ) * pairsWide 930 eigenCrossLitP31N17 +
      (gramNodeWeight 31 18 : ℤ) * pairsWide 930 eigenCrossLitP31N18 +
      (gramNodeWeight 31 19 : ℤ) * pairsWide 930 eigenCrossLitP31N19 +
      (gramNodeWeight 31 20 : ℤ) * pairsWide 930 eigenCrossLitP31N20 +
      (gramNodeWeight 31 21 : ℤ) * pairsWide 930 eigenCrossLitP31N21 +
      (gramNodeWeight 31 22 : ℤ) * pairsWide 930 eigenCrossLitP31N22 +
      (gramNodeWeight 31 23 : ℤ) * pairsWide 930 eigenCrossLitP31N23 +
      (gramNodeWeight 31 24 : ℤ) * pairsWide 930 eigenCrossLitP31N24 +
      (gramNodeWeight 31 25 : ℤ) * pairsWide 930 eigenCrossLitP31N25 +
      (gramNodeWeight 31 26 : ℤ) * pairsWide 930 eigenCrossLitP31N26 +
      (gramNodeWeight 31 27 : ℤ) * pairsWide 930 eigenCrossLitP31N27 +
      (gramNodeWeight 31 28 : ℤ) * pairsWide 930 eigenCrossLitP31N28 +
      (gramNodeWeight 31 29 : ℤ) * pairsWide 930 eigenCrossLitP31N29 +
      (gramNodeWeight 31 30 : ℤ) * pairsWide 930 eigenCrossLitP31N30 +
      (gramNodeWeight 31 31 : ℤ) * pairsWide 930 eigenCrossLitP31N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP31 : ℤ) =
          (gramNodeWeight 31 0 : ℤ) * pairsWide 930 eigenCrossLitP31N0 +
          (gramNodeWeight 31 1 : ℤ) * pairsWide 930 eigenCrossLitP31N1 +
          (gramNodeWeight 31 2 : ℤ) * pairsWide 930 eigenCrossLitP31N2 +
          (gramNodeWeight 31 3 : ℤ) * pairsWide 930 eigenCrossLitP31N3 +
          (gramNodeWeight 31 4 : ℤ) * pairsWide 930 eigenCrossLitP31N4 +
          (gramNodeWeight 31 5 : ℤ) * pairsWide 930 eigenCrossLitP31N5 +
          (gramNodeWeight 31 6 : ℤ) * pairsWide 930 eigenCrossLitP31N6 +
          (gramNodeWeight 31 7 : ℤ) * pairsWide 930 eigenCrossLitP31N7 +
          (gramNodeWeight 31 8 : ℤ) * pairsWide 930 eigenCrossLitP31N8 +
          (gramNodeWeight 31 9 : ℤ) * pairsWide 930 eigenCrossLitP31N9 +
          (gramNodeWeight 31 10 : ℤ) * pairsWide 930 eigenCrossLitP31N10 +
          (gramNodeWeight 31 11 : ℤ) * pairsWide 930 eigenCrossLitP31N11 +
          (gramNodeWeight 31 12 : ℤ) * pairsWide 930 eigenCrossLitP31N12 +
          (gramNodeWeight 31 13 : ℤ) * pairsWide 930 eigenCrossLitP31N13 +
          (gramNodeWeight 31 14 : ℤ) * pairsWide 930 eigenCrossLitP31N14 +
          (gramNodeWeight 31 15 : ℤ) * pairsWide 930 eigenCrossLitP31N15 +
          (gramNodeWeight 31 16 : ℤ) * pairsWide 930 eigenCrossLitP31N16 +
          (gramNodeWeight 31 17 : ℤ) * pairsWide 930 eigenCrossLitP31N17 +
          (gramNodeWeight 31 18 : ℤ) * pairsWide 930 eigenCrossLitP31N18 +
          (gramNodeWeight 31 19 : ℤ) * pairsWide 930 eigenCrossLitP31N19 +
          (gramNodeWeight 31 20 : ℤ) * pairsWide 930 eigenCrossLitP31N20 +
          (gramNodeWeight 31 21 : ℤ) * pairsWide 930 eigenCrossLitP31N21 +
          (gramNodeWeight 31 22 : ℤ) * pairsWide 930 eigenCrossLitP31N22 +
          (gramNodeWeight 31 23 : ℤ) * pairsWide 930 eigenCrossLitP31N23 +
          (gramNodeWeight 31 24 : ℤ) * pairsWide 930 eigenCrossLitP31N24 +
          (gramNodeWeight 31 25 : ℤ) * pairsWide 930 eigenCrossLitP31N25 +
          (gramNodeWeight 31 26 : ℤ) * pairsWide 930 eigenCrossLitP31N26 +
          (gramNodeWeight 31 27 : ℤ) * pairsWide 930 eigenCrossLitP31N27 +
          (gramNodeWeight 31 28 : ℤ) * pairsWide 930 eigenCrossLitP31N28 +
          (gramNodeWeight 31 29 : ℤ) * pairsWide 930 eigenCrossLitP31N29 +
          (gramNodeWeight 31 30 : ℤ) * pairsWide 930 eigenCrossLitP31N30 +
          (gramNodeWeight 31 31 : ℤ) * pairsWide 930 eigenCrossLitP31N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP31N0.1, eigenCrossP31N1.1, eigenCrossP31N2.1,
    eigenCrossP31N3.1, eigenCrossP31N4.1, eigenCrossP31N5.1,
    eigenCrossP31N6.1, eigenCrossP31N7.1, eigenCrossP31N8.1,
    eigenCrossP31N9.1, eigenCrossP31N10.1, eigenCrossP31N11.1,
    eigenCrossP31N12.1, eigenCrossP31N13.1, eigenCrossP31N14.1,
    eigenCrossP31N15.1, eigenCrossP31N16.1, eigenCrossP31N17.1,
    eigenCrossP31N18.1, eigenCrossP31N19.1, eigenCrossP31N20.1,
    eigenCrossP31N21.1, eigenCrossP31N22.1, eigenCrossP31N23.1,
    eigenCrossP31N24.1, eigenCrossP31N25.1, eigenCrossP31N26.1,
    eigenCrossP31N27.1, eigenCrossP31N28.1, eigenCrossP31N29.1,
    eigenCrossP31N30.1, eigenCrossP31N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
