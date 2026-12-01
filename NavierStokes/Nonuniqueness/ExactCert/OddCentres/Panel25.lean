/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P25A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P25B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P25A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P25B

/-!
# The kernel of the block of the eigenfunction on panel `25`

## Motivation

What do the `32` nodes of panel `25` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP25`, `eigenCrossAbsP25` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP25`, `eigenCrossPanelP25` (one example): the literal is
  `eigenCrossPanelSum 25` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P25A.lean` and `P25B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `25` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP25 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 25 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP25N0, eigenCrossFlagP25N1, eigenCrossFlagP25N2,
    eigenCrossFlagP25N3, eigenCrossFlagP25N4, eigenCrossFlagP25N5,
    eigenCrossFlagP25N6, eigenCrossFlagP25N7, eigenCrossFlagP25N8,
    eigenCrossFlagP25N9, eigenCrossFlagP25N10, eigenCrossFlagP25N11,
    eigenCrossFlagP25N12, eigenCrossFlagP25N13, eigenCrossFlagP25N14,
    eigenCrossFlagP25N15, eigenCrossFlagP25N16, eigenCrossFlagP25N17,
    eigenCrossFlagP25N18, eigenCrossFlagP25N19, eigenCrossFlagP25N20,
    eigenCrossFlagP25N21, eigenCrossFlagP25N22, eigenCrossFlagP25N23,
    eigenCrossFlagP25N24, eigenCrossFlagP25N25, eigenCrossFlagP25N26,
    eigenCrossFlagP25N27, eigenCrossFlagP25N28, eigenCrossFlagP25N29,
    eigenCrossFlagP25N30, eigenCrossFlagP25N31]

/-- At all `32` nodes of panel `25` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP25 : ∀ i < 32, eigenCrossAbsOk 25 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP25N0.2, eigenCrossP25N1.2, eigenCrossP25N2.2,
    eigenCrossP25N3.2, eigenCrossP25N4.2, eigenCrossP25N5.2,
    eigenCrossP25N6.2, eigenCrossP25N7.2, eigenCrossP25N8.2,
    eigenCrossP25N9.2, eigenCrossP25N10.2, eigenCrossP25N11.2,
    eigenCrossP25N12.2, eigenCrossP25N13.2, eigenCrossP25N14.2,
    eigenCrossP25N15.2, eigenCrossP25N16.2, eigenCrossP25N17.2,
    eigenCrossP25N18.2, eigenCrossP25N19.2, eigenCrossP25N20.2,
    eigenCrossP25N21.2, eigenCrossP25N22.2, eigenCrossP25N23.2,
    eigenCrossP25N24.2, eigenCrossP25N25.2, eigenCrossP25N26.2,
    eigenCrossP25N27.2, eigenCrossP25N28.2, eigenCrossP25N29.2,
    eigenCrossP25N30.2, eigenCrossP25N31.2]

/-- The pair rows of the `32` nodes of panel `25` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP25 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 25 0 : ℤ) * pairsWide 930 eigenCrossLitP25N0 +
      (gramNodeWeight 25 1 : ℤ) * pairsWide 930 eigenCrossLitP25N1 +
      (gramNodeWeight 25 2 : ℤ) * pairsWide 930 eigenCrossLitP25N2 +
      (gramNodeWeight 25 3 : ℤ) * pairsWide 930 eigenCrossLitP25N3 +
      (gramNodeWeight 25 4 : ℤ) * pairsWide 930 eigenCrossLitP25N4 +
      (gramNodeWeight 25 5 : ℤ) * pairsWide 930 eigenCrossLitP25N5 +
      (gramNodeWeight 25 6 : ℤ) * pairsWide 930 eigenCrossLitP25N6 +
      (gramNodeWeight 25 7 : ℤ) * pairsWide 930 eigenCrossLitP25N7 +
      (gramNodeWeight 25 8 : ℤ) * pairsWide 930 eigenCrossLitP25N8 +
      (gramNodeWeight 25 9 : ℤ) * pairsWide 930 eigenCrossLitP25N9 +
      (gramNodeWeight 25 10 : ℤ) * pairsWide 930 eigenCrossLitP25N10 +
      (gramNodeWeight 25 11 : ℤ) * pairsWide 930 eigenCrossLitP25N11 +
      (gramNodeWeight 25 12 : ℤ) * pairsWide 930 eigenCrossLitP25N12 +
      (gramNodeWeight 25 13 : ℤ) * pairsWide 930 eigenCrossLitP25N13 +
      (gramNodeWeight 25 14 : ℤ) * pairsWide 930 eigenCrossLitP25N14 +
      (gramNodeWeight 25 15 : ℤ) * pairsWide 930 eigenCrossLitP25N15 +
      (gramNodeWeight 25 16 : ℤ) * pairsWide 930 eigenCrossLitP25N16 +
      (gramNodeWeight 25 17 : ℤ) * pairsWide 930 eigenCrossLitP25N17 +
      (gramNodeWeight 25 18 : ℤ) * pairsWide 930 eigenCrossLitP25N18 +
      (gramNodeWeight 25 19 : ℤ) * pairsWide 930 eigenCrossLitP25N19 +
      (gramNodeWeight 25 20 : ℤ) * pairsWide 930 eigenCrossLitP25N20 +
      (gramNodeWeight 25 21 : ℤ) * pairsWide 930 eigenCrossLitP25N21 +
      (gramNodeWeight 25 22 : ℤ) * pairsWide 930 eigenCrossLitP25N22 +
      (gramNodeWeight 25 23 : ℤ) * pairsWide 930 eigenCrossLitP25N23 +
      (gramNodeWeight 25 24 : ℤ) * pairsWide 930 eigenCrossLitP25N24 +
      (gramNodeWeight 25 25 : ℤ) * pairsWide 930 eigenCrossLitP25N25 +
      (gramNodeWeight 25 26 : ℤ) * pairsWide 930 eigenCrossLitP25N26 +
      (gramNodeWeight 25 27 : ℤ) * pairsWide 930 eigenCrossLitP25N27 +
      (gramNodeWeight 25 28 : ℤ) * pairsWide 930 eigenCrossLitP25N28 +
      (gramNodeWeight 25 29 : ℤ) * pairsWide 930 eigenCrossLitP25N29 +
      (gramNodeWeight 25 30 : ℤ) * pairsWide 930 eigenCrossLitP25N30 +
      (gramNodeWeight 25 31 : ℤ) * pairsWide 930 eigenCrossLitP25N31 +
      zBias 256 930))

/-- The literal of panel `25` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP25 :
    (eigenCrossPanelLitP25 : ℤ) = eigenCrossPanelSum 25 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP25 : ℤ) =
      (gramNodeWeight 25 0 : ℤ) * pairsWide 930 eigenCrossLitP25N0 +
      (gramNodeWeight 25 1 : ℤ) * pairsWide 930 eigenCrossLitP25N1 +
      (gramNodeWeight 25 2 : ℤ) * pairsWide 930 eigenCrossLitP25N2 +
      (gramNodeWeight 25 3 : ℤ) * pairsWide 930 eigenCrossLitP25N3 +
      (gramNodeWeight 25 4 : ℤ) * pairsWide 930 eigenCrossLitP25N4 +
      (gramNodeWeight 25 5 : ℤ) * pairsWide 930 eigenCrossLitP25N5 +
      (gramNodeWeight 25 6 : ℤ) * pairsWide 930 eigenCrossLitP25N6 +
      (gramNodeWeight 25 7 : ℤ) * pairsWide 930 eigenCrossLitP25N7 +
      (gramNodeWeight 25 8 : ℤ) * pairsWide 930 eigenCrossLitP25N8 +
      (gramNodeWeight 25 9 : ℤ) * pairsWide 930 eigenCrossLitP25N9 +
      (gramNodeWeight 25 10 : ℤ) * pairsWide 930 eigenCrossLitP25N10 +
      (gramNodeWeight 25 11 : ℤ) * pairsWide 930 eigenCrossLitP25N11 +
      (gramNodeWeight 25 12 : ℤ) * pairsWide 930 eigenCrossLitP25N12 +
      (gramNodeWeight 25 13 : ℤ) * pairsWide 930 eigenCrossLitP25N13 +
      (gramNodeWeight 25 14 : ℤ) * pairsWide 930 eigenCrossLitP25N14 +
      (gramNodeWeight 25 15 : ℤ) * pairsWide 930 eigenCrossLitP25N15 +
      (gramNodeWeight 25 16 : ℤ) * pairsWide 930 eigenCrossLitP25N16 +
      (gramNodeWeight 25 17 : ℤ) * pairsWide 930 eigenCrossLitP25N17 +
      (gramNodeWeight 25 18 : ℤ) * pairsWide 930 eigenCrossLitP25N18 +
      (gramNodeWeight 25 19 : ℤ) * pairsWide 930 eigenCrossLitP25N19 +
      (gramNodeWeight 25 20 : ℤ) * pairsWide 930 eigenCrossLitP25N20 +
      (gramNodeWeight 25 21 : ℤ) * pairsWide 930 eigenCrossLitP25N21 +
      (gramNodeWeight 25 22 : ℤ) * pairsWide 930 eigenCrossLitP25N22 +
      (gramNodeWeight 25 23 : ℤ) * pairsWide 930 eigenCrossLitP25N23 +
      (gramNodeWeight 25 24 : ℤ) * pairsWide 930 eigenCrossLitP25N24 +
      (gramNodeWeight 25 25 : ℤ) * pairsWide 930 eigenCrossLitP25N25 +
      (gramNodeWeight 25 26 : ℤ) * pairsWide 930 eigenCrossLitP25N26 +
      (gramNodeWeight 25 27 : ℤ) * pairsWide 930 eigenCrossLitP25N27 +
      (gramNodeWeight 25 28 : ℤ) * pairsWide 930 eigenCrossLitP25N28 +
      (gramNodeWeight 25 29 : ℤ) * pairsWide 930 eigenCrossLitP25N29 +
      (gramNodeWeight 25 30 : ℤ) * pairsWide 930 eigenCrossLitP25N30 +
      (gramNodeWeight 25 31 : ℤ) * pairsWide 930 eigenCrossLitP25N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP25 : ℤ) =
          (gramNodeWeight 25 0 : ℤ) * pairsWide 930 eigenCrossLitP25N0 +
          (gramNodeWeight 25 1 : ℤ) * pairsWide 930 eigenCrossLitP25N1 +
          (gramNodeWeight 25 2 : ℤ) * pairsWide 930 eigenCrossLitP25N2 +
          (gramNodeWeight 25 3 : ℤ) * pairsWide 930 eigenCrossLitP25N3 +
          (gramNodeWeight 25 4 : ℤ) * pairsWide 930 eigenCrossLitP25N4 +
          (gramNodeWeight 25 5 : ℤ) * pairsWide 930 eigenCrossLitP25N5 +
          (gramNodeWeight 25 6 : ℤ) * pairsWide 930 eigenCrossLitP25N6 +
          (gramNodeWeight 25 7 : ℤ) * pairsWide 930 eigenCrossLitP25N7 +
          (gramNodeWeight 25 8 : ℤ) * pairsWide 930 eigenCrossLitP25N8 +
          (gramNodeWeight 25 9 : ℤ) * pairsWide 930 eigenCrossLitP25N9 +
          (gramNodeWeight 25 10 : ℤ) * pairsWide 930 eigenCrossLitP25N10 +
          (gramNodeWeight 25 11 : ℤ) * pairsWide 930 eigenCrossLitP25N11 +
          (gramNodeWeight 25 12 : ℤ) * pairsWide 930 eigenCrossLitP25N12 +
          (gramNodeWeight 25 13 : ℤ) * pairsWide 930 eigenCrossLitP25N13 +
          (gramNodeWeight 25 14 : ℤ) * pairsWide 930 eigenCrossLitP25N14 +
          (gramNodeWeight 25 15 : ℤ) * pairsWide 930 eigenCrossLitP25N15 +
          (gramNodeWeight 25 16 : ℤ) * pairsWide 930 eigenCrossLitP25N16 +
          (gramNodeWeight 25 17 : ℤ) * pairsWide 930 eigenCrossLitP25N17 +
          (gramNodeWeight 25 18 : ℤ) * pairsWide 930 eigenCrossLitP25N18 +
          (gramNodeWeight 25 19 : ℤ) * pairsWide 930 eigenCrossLitP25N19 +
          (gramNodeWeight 25 20 : ℤ) * pairsWide 930 eigenCrossLitP25N20 +
          (gramNodeWeight 25 21 : ℤ) * pairsWide 930 eigenCrossLitP25N21 +
          (gramNodeWeight 25 22 : ℤ) * pairsWide 930 eigenCrossLitP25N22 +
          (gramNodeWeight 25 23 : ℤ) * pairsWide 930 eigenCrossLitP25N23 +
          (gramNodeWeight 25 24 : ℤ) * pairsWide 930 eigenCrossLitP25N24 +
          (gramNodeWeight 25 25 : ℤ) * pairsWide 930 eigenCrossLitP25N25 +
          (gramNodeWeight 25 26 : ℤ) * pairsWide 930 eigenCrossLitP25N26 +
          (gramNodeWeight 25 27 : ℤ) * pairsWide 930 eigenCrossLitP25N27 +
          (gramNodeWeight 25 28 : ℤ) * pairsWide 930 eigenCrossLitP25N28 +
          (gramNodeWeight 25 29 : ℤ) * pairsWide 930 eigenCrossLitP25N29 +
          (gramNodeWeight 25 30 : ℤ) * pairsWide 930 eigenCrossLitP25N30 +
          (gramNodeWeight 25 31 : ℤ) * pairsWide 930 eigenCrossLitP25N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP25N0.1, eigenCrossP25N1.1, eigenCrossP25N2.1,
    eigenCrossP25N3.1, eigenCrossP25N4.1, eigenCrossP25N5.1,
    eigenCrossP25N6.1, eigenCrossP25N7.1, eigenCrossP25N8.1,
    eigenCrossP25N9.1, eigenCrossP25N10.1, eigenCrossP25N11.1,
    eigenCrossP25N12.1, eigenCrossP25N13.1, eigenCrossP25N14.1,
    eigenCrossP25N15.1, eigenCrossP25N16.1, eigenCrossP25N17.1,
    eigenCrossP25N18.1, eigenCrossP25N19.1, eigenCrossP25N20.1,
    eigenCrossP25N21.1, eigenCrossP25N22.1, eigenCrossP25N23.1,
    eigenCrossP25N24.1, eigenCrossP25N25.1, eigenCrossP25N26.1,
    eigenCrossP25N27.1, eigenCrossP25N28.1, eigenCrossP25N29.1,
    eigenCrossP25N30.1, eigenCrossP25N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
