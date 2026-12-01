/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P16A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P16B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P16A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P16B

/-!
# The kernel of the block of the eigenfunction on panel `16`

## Motivation

What do the `32` nodes of panel `16` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP16`, `eigenCrossAbsP16` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP16`, `eigenCrossPanelP16` (one example): the literal is
  `eigenCrossPanelSum 16` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P16A.lean` and `P16B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `16` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP16 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 16 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP16N0, eigenCrossFlagP16N1, eigenCrossFlagP16N2,
    eigenCrossFlagP16N3, eigenCrossFlagP16N4, eigenCrossFlagP16N5,
    eigenCrossFlagP16N6, eigenCrossFlagP16N7, eigenCrossFlagP16N8,
    eigenCrossFlagP16N9, eigenCrossFlagP16N10, eigenCrossFlagP16N11,
    eigenCrossFlagP16N12, eigenCrossFlagP16N13, eigenCrossFlagP16N14,
    eigenCrossFlagP16N15, eigenCrossFlagP16N16, eigenCrossFlagP16N17,
    eigenCrossFlagP16N18, eigenCrossFlagP16N19, eigenCrossFlagP16N20,
    eigenCrossFlagP16N21, eigenCrossFlagP16N22, eigenCrossFlagP16N23,
    eigenCrossFlagP16N24, eigenCrossFlagP16N25, eigenCrossFlagP16N26,
    eigenCrossFlagP16N27, eigenCrossFlagP16N28, eigenCrossFlagP16N29,
    eigenCrossFlagP16N30, eigenCrossFlagP16N31]

/-- At all `32` nodes of panel `16` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP16 : ∀ i < 32, eigenCrossAbsOk 16 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP16N0.2, eigenCrossP16N1.2, eigenCrossP16N2.2,
    eigenCrossP16N3.2, eigenCrossP16N4.2, eigenCrossP16N5.2,
    eigenCrossP16N6.2, eigenCrossP16N7.2, eigenCrossP16N8.2,
    eigenCrossP16N9.2, eigenCrossP16N10.2, eigenCrossP16N11.2,
    eigenCrossP16N12.2, eigenCrossP16N13.2, eigenCrossP16N14.2,
    eigenCrossP16N15.2, eigenCrossP16N16.2, eigenCrossP16N17.2,
    eigenCrossP16N18.2, eigenCrossP16N19.2, eigenCrossP16N20.2,
    eigenCrossP16N21.2, eigenCrossP16N22.2, eigenCrossP16N23.2,
    eigenCrossP16N24.2, eigenCrossP16N25.2, eigenCrossP16N26.2,
    eigenCrossP16N27.2, eigenCrossP16N28.2, eigenCrossP16N29.2,
    eigenCrossP16N30.2, eigenCrossP16N31.2]

/-- The pair rows of the `32` nodes of panel `16` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP16 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 16 0 : ℤ) * pairsWide 930 eigenCrossLitP16N0 +
      (gramNodeWeight 16 1 : ℤ) * pairsWide 930 eigenCrossLitP16N1 +
      (gramNodeWeight 16 2 : ℤ) * pairsWide 930 eigenCrossLitP16N2 +
      (gramNodeWeight 16 3 : ℤ) * pairsWide 930 eigenCrossLitP16N3 +
      (gramNodeWeight 16 4 : ℤ) * pairsWide 930 eigenCrossLitP16N4 +
      (gramNodeWeight 16 5 : ℤ) * pairsWide 930 eigenCrossLitP16N5 +
      (gramNodeWeight 16 6 : ℤ) * pairsWide 930 eigenCrossLitP16N6 +
      (gramNodeWeight 16 7 : ℤ) * pairsWide 930 eigenCrossLitP16N7 +
      (gramNodeWeight 16 8 : ℤ) * pairsWide 930 eigenCrossLitP16N8 +
      (gramNodeWeight 16 9 : ℤ) * pairsWide 930 eigenCrossLitP16N9 +
      (gramNodeWeight 16 10 : ℤ) * pairsWide 930 eigenCrossLitP16N10 +
      (gramNodeWeight 16 11 : ℤ) * pairsWide 930 eigenCrossLitP16N11 +
      (gramNodeWeight 16 12 : ℤ) * pairsWide 930 eigenCrossLitP16N12 +
      (gramNodeWeight 16 13 : ℤ) * pairsWide 930 eigenCrossLitP16N13 +
      (gramNodeWeight 16 14 : ℤ) * pairsWide 930 eigenCrossLitP16N14 +
      (gramNodeWeight 16 15 : ℤ) * pairsWide 930 eigenCrossLitP16N15 +
      (gramNodeWeight 16 16 : ℤ) * pairsWide 930 eigenCrossLitP16N16 +
      (gramNodeWeight 16 17 : ℤ) * pairsWide 930 eigenCrossLitP16N17 +
      (gramNodeWeight 16 18 : ℤ) * pairsWide 930 eigenCrossLitP16N18 +
      (gramNodeWeight 16 19 : ℤ) * pairsWide 930 eigenCrossLitP16N19 +
      (gramNodeWeight 16 20 : ℤ) * pairsWide 930 eigenCrossLitP16N20 +
      (gramNodeWeight 16 21 : ℤ) * pairsWide 930 eigenCrossLitP16N21 +
      (gramNodeWeight 16 22 : ℤ) * pairsWide 930 eigenCrossLitP16N22 +
      (gramNodeWeight 16 23 : ℤ) * pairsWide 930 eigenCrossLitP16N23 +
      (gramNodeWeight 16 24 : ℤ) * pairsWide 930 eigenCrossLitP16N24 +
      (gramNodeWeight 16 25 : ℤ) * pairsWide 930 eigenCrossLitP16N25 +
      (gramNodeWeight 16 26 : ℤ) * pairsWide 930 eigenCrossLitP16N26 +
      (gramNodeWeight 16 27 : ℤ) * pairsWide 930 eigenCrossLitP16N27 +
      (gramNodeWeight 16 28 : ℤ) * pairsWide 930 eigenCrossLitP16N28 +
      (gramNodeWeight 16 29 : ℤ) * pairsWide 930 eigenCrossLitP16N29 +
      (gramNodeWeight 16 30 : ℤ) * pairsWide 930 eigenCrossLitP16N30 +
      (gramNodeWeight 16 31 : ℤ) * pairsWide 930 eigenCrossLitP16N31 +
      zBias 256 930))

/-- The literal of panel `16` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP16 :
    (eigenCrossPanelLitP16 : ℤ) = eigenCrossPanelSum 16 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP16 : ℤ) =
      (gramNodeWeight 16 0 : ℤ) * pairsWide 930 eigenCrossLitP16N0 +
      (gramNodeWeight 16 1 : ℤ) * pairsWide 930 eigenCrossLitP16N1 +
      (gramNodeWeight 16 2 : ℤ) * pairsWide 930 eigenCrossLitP16N2 +
      (gramNodeWeight 16 3 : ℤ) * pairsWide 930 eigenCrossLitP16N3 +
      (gramNodeWeight 16 4 : ℤ) * pairsWide 930 eigenCrossLitP16N4 +
      (gramNodeWeight 16 5 : ℤ) * pairsWide 930 eigenCrossLitP16N5 +
      (gramNodeWeight 16 6 : ℤ) * pairsWide 930 eigenCrossLitP16N6 +
      (gramNodeWeight 16 7 : ℤ) * pairsWide 930 eigenCrossLitP16N7 +
      (gramNodeWeight 16 8 : ℤ) * pairsWide 930 eigenCrossLitP16N8 +
      (gramNodeWeight 16 9 : ℤ) * pairsWide 930 eigenCrossLitP16N9 +
      (gramNodeWeight 16 10 : ℤ) * pairsWide 930 eigenCrossLitP16N10 +
      (gramNodeWeight 16 11 : ℤ) * pairsWide 930 eigenCrossLitP16N11 +
      (gramNodeWeight 16 12 : ℤ) * pairsWide 930 eigenCrossLitP16N12 +
      (gramNodeWeight 16 13 : ℤ) * pairsWide 930 eigenCrossLitP16N13 +
      (gramNodeWeight 16 14 : ℤ) * pairsWide 930 eigenCrossLitP16N14 +
      (gramNodeWeight 16 15 : ℤ) * pairsWide 930 eigenCrossLitP16N15 +
      (gramNodeWeight 16 16 : ℤ) * pairsWide 930 eigenCrossLitP16N16 +
      (gramNodeWeight 16 17 : ℤ) * pairsWide 930 eigenCrossLitP16N17 +
      (gramNodeWeight 16 18 : ℤ) * pairsWide 930 eigenCrossLitP16N18 +
      (gramNodeWeight 16 19 : ℤ) * pairsWide 930 eigenCrossLitP16N19 +
      (gramNodeWeight 16 20 : ℤ) * pairsWide 930 eigenCrossLitP16N20 +
      (gramNodeWeight 16 21 : ℤ) * pairsWide 930 eigenCrossLitP16N21 +
      (gramNodeWeight 16 22 : ℤ) * pairsWide 930 eigenCrossLitP16N22 +
      (gramNodeWeight 16 23 : ℤ) * pairsWide 930 eigenCrossLitP16N23 +
      (gramNodeWeight 16 24 : ℤ) * pairsWide 930 eigenCrossLitP16N24 +
      (gramNodeWeight 16 25 : ℤ) * pairsWide 930 eigenCrossLitP16N25 +
      (gramNodeWeight 16 26 : ℤ) * pairsWide 930 eigenCrossLitP16N26 +
      (gramNodeWeight 16 27 : ℤ) * pairsWide 930 eigenCrossLitP16N27 +
      (gramNodeWeight 16 28 : ℤ) * pairsWide 930 eigenCrossLitP16N28 +
      (gramNodeWeight 16 29 : ℤ) * pairsWide 930 eigenCrossLitP16N29 +
      (gramNodeWeight 16 30 : ℤ) * pairsWide 930 eigenCrossLitP16N30 +
      (gramNodeWeight 16 31 : ℤ) * pairsWide 930 eigenCrossLitP16N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP16 : ℤ) =
          (gramNodeWeight 16 0 : ℤ) * pairsWide 930 eigenCrossLitP16N0 +
          (gramNodeWeight 16 1 : ℤ) * pairsWide 930 eigenCrossLitP16N1 +
          (gramNodeWeight 16 2 : ℤ) * pairsWide 930 eigenCrossLitP16N2 +
          (gramNodeWeight 16 3 : ℤ) * pairsWide 930 eigenCrossLitP16N3 +
          (gramNodeWeight 16 4 : ℤ) * pairsWide 930 eigenCrossLitP16N4 +
          (gramNodeWeight 16 5 : ℤ) * pairsWide 930 eigenCrossLitP16N5 +
          (gramNodeWeight 16 6 : ℤ) * pairsWide 930 eigenCrossLitP16N6 +
          (gramNodeWeight 16 7 : ℤ) * pairsWide 930 eigenCrossLitP16N7 +
          (gramNodeWeight 16 8 : ℤ) * pairsWide 930 eigenCrossLitP16N8 +
          (gramNodeWeight 16 9 : ℤ) * pairsWide 930 eigenCrossLitP16N9 +
          (gramNodeWeight 16 10 : ℤ) * pairsWide 930 eigenCrossLitP16N10 +
          (gramNodeWeight 16 11 : ℤ) * pairsWide 930 eigenCrossLitP16N11 +
          (gramNodeWeight 16 12 : ℤ) * pairsWide 930 eigenCrossLitP16N12 +
          (gramNodeWeight 16 13 : ℤ) * pairsWide 930 eigenCrossLitP16N13 +
          (gramNodeWeight 16 14 : ℤ) * pairsWide 930 eigenCrossLitP16N14 +
          (gramNodeWeight 16 15 : ℤ) * pairsWide 930 eigenCrossLitP16N15 +
          (gramNodeWeight 16 16 : ℤ) * pairsWide 930 eigenCrossLitP16N16 +
          (gramNodeWeight 16 17 : ℤ) * pairsWide 930 eigenCrossLitP16N17 +
          (gramNodeWeight 16 18 : ℤ) * pairsWide 930 eigenCrossLitP16N18 +
          (gramNodeWeight 16 19 : ℤ) * pairsWide 930 eigenCrossLitP16N19 +
          (gramNodeWeight 16 20 : ℤ) * pairsWide 930 eigenCrossLitP16N20 +
          (gramNodeWeight 16 21 : ℤ) * pairsWide 930 eigenCrossLitP16N21 +
          (gramNodeWeight 16 22 : ℤ) * pairsWide 930 eigenCrossLitP16N22 +
          (gramNodeWeight 16 23 : ℤ) * pairsWide 930 eigenCrossLitP16N23 +
          (gramNodeWeight 16 24 : ℤ) * pairsWide 930 eigenCrossLitP16N24 +
          (gramNodeWeight 16 25 : ℤ) * pairsWide 930 eigenCrossLitP16N25 +
          (gramNodeWeight 16 26 : ℤ) * pairsWide 930 eigenCrossLitP16N26 +
          (gramNodeWeight 16 27 : ℤ) * pairsWide 930 eigenCrossLitP16N27 +
          (gramNodeWeight 16 28 : ℤ) * pairsWide 930 eigenCrossLitP16N28 +
          (gramNodeWeight 16 29 : ℤ) * pairsWide 930 eigenCrossLitP16N29 +
          (gramNodeWeight 16 30 : ℤ) * pairsWide 930 eigenCrossLitP16N30 +
          (gramNodeWeight 16 31 : ℤ) * pairsWide 930 eigenCrossLitP16N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP16N0.1, eigenCrossP16N1.1, eigenCrossP16N2.1,
    eigenCrossP16N3.1, eigenCrossP16N4.1, eigenCrossP16N5.1,
    eigenCrossP16N6.1, eigenCrossP16N7.1, eigenCrossP16N8.1,
    eigenCrossP16N9.1, eigenCrossP16N10.1, eigenCrossP16N11.1,
    eigenCrossP16N12.1, eigenCrossP16N13.1, eigenCrossP16N14.1,
    eigenCrossP16N15.1, eigenCrossP16N16.1, eigenCrossP16N17.1,
    eigenCrossP16N18.1, eigenCrossP16N19.1, eigenCrossP16N20.1,
    eigenCrossP16N21.1, eigenCrossP16N22.1, eigenCrossP16N23.1,
    eigenCrossP16N24.1, eigenCrossP16N25.1, eigenCrossP16N26.1,
    eigenCrossP16N27.1, eigenCrossP16N28.1, eigenCrossP16N29.1,
    eigenCrossP16N30.1, eigenCrossP16N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
