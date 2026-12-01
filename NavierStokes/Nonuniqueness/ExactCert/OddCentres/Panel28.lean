/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P28A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P28B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P28A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P28B

/-!
# The kernel of the block of the eigenfunction on panel `28`

## Motivation

What do the `32` nodes of panel `28` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP28`, `eigenCrossAbsP28` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP28`, `eigenCrossPanelP28` (one example): the literal is
  `eigenCrossPanelSum 28` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P28A.lean` and `P28B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `28` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP28 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 28 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP28N0, eigenCrossFlagP28N1, eigenCrossFlagP28N2,
    eigenCrossFlagP28N3, eigenCrossFlagP28N4, eigenCrossFlagP28N5,
    eigenCrossFlagP28N6, eigenCrossFlagP28N7, eigenCrossFlagP28N8,
    eigenCrossFlagP28N9, eigenCrossFlagP28N10, eigenCrossFlagP28N11,
    eigenCrossFlagP28N12, eigenCrossFlagP28N13, eigenCrossFlagP28N14,
    eigenCrossFlagP28N15, eigenCrossFlagP28N16, eigenCrossFlagP28N17,
    eigenCrossFlagP28N18, eigenCrossFlagP28N19, eigenCrossFlagP28N20,
    eigenCrossFlagP28N21, eigenCrossFlagP28N22, eigenCrossFlagP28N23,
    eigenCrossFlagP28N24, eigenCrossFlagP28N25, eigenCrossFlagP28N26,
    eigenCrossFlagP28N27, eigenCrossFlagP28N28, eigenCrossFlagP28N29,
    eigenCrossFlagP28N30, eigenCrossFlagP28N31]

/-- At all `32` nodes of panel `28` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP28 : ∀ i < 32, eigenCrossAbsOk 28 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP28N0.2, eigenCrossP28N1.2, eigenCrossP28N2.2,
    eigenCrossP28N3.2, eigenCrossP28N4.2, eigenCrossP28N5.2,
    eigenCrossP28N6.2, eigenCrossP28N7.2, eigenCrossP28N8.2,
    eigenCrossP28N9.2, eigenCrossP28N10.2, eigenCrossP28N11.2,
    eigenCrossP28N12.2, eigenCrossP28N13.2, eigenCrossP28N14.2,
    eigenCrossP28N15.2, eigenCrossP28N16.2, eigenCrossP28N17.2,
    eigenCrossP28N18.2, eigenCrossP28N19.2, eigenCrossP28N20.2,
    eigenCrossP28N21.2, eigenCrossP28N22.2, eigenCrossP28N23.2,
    eigenCrossP28N24.2, eigenCrossP28N25.2, eigenCrossP28N26.2,
    eigenCrossP28N27.2, eigenCrossP28N28.2, eigenCrossP28N29.2,
    eigenCrossP28N30.2, eigenCrossP28N31.2]

/-- The pair rows of the `32` nodes of panel `28` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP28 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 28 0 : ℤ) * pairsWide 930 eigenCrossLitP28N0 +
      (gramNodeWeight 28 1 : ℤ) * pairsWide 930 eigenCrossLitP28N1 +
      (gramNodeWeight 28 2 : ℤ) * pairsWide 930 eigenCrossLitP28N2 +
      (gramNodeWeight 28 3 : ℤ) * pairsWide 930 eigenCrossLitP28N3 +
      (gramNodeWeight 28 4 : ℤ) * pairsWide 930 eigenCrossLitP28N4 +
      (gramNodeWeight 28 5 : ℤ) * pairsWide 930 eigenCrossLitP28N5 +
      (gramNodeWeight 28 6 : ℤ) * pairsWide 930 eigenCrossLitP28N6 +
      (gramNodeWeight 28 7 : ℤ) * pairsWide 930 eigenCrossLitP28N7 +
      (gramNodeWeight 28 8 : ℤ) * pairsWide 930 eigenCrossLitP28N8 +
      (gramNodeWeight 28 9 : ℤ) * pairsWide 930 eigenCrossLitP28N9 +
      (gramNodeWeight 28 10 : ℤ) * pairsWide 930 eigenCrossLitP28N10 +
      (gramNodeWeight 28 11 : ℤ) * pairsWide 930 eigenCrossLitP28N11 +
      (gramNodeWeight 28 12 : ℤ) * pairsWide 930 eigenCrossLitP28N12 +
      (gramNodeWeight 28 13 : ℤ) * pairsWide 930 eigenCrossLitP28N13 +
      (gramNodeWeight 28 14 : ℤ) * pairsWide 930 eigenCrossLitP28N14 +
      (gramNodeWeight 28 15 : ℤ) * pairsWide 930 eigenCrossLitP28N15 +
      (gramNodeWeight 28 16 : ℤ) * pairsWide 930 eigenCrossLitP28N16 +
      (gramNodeWeight 28 17 : ℤ) * pairsWide 930 eigenCrossLitP28N17 +
      (gramNodeWeight 28 18 : ℤ) * pairsWide 930 eigenCrossLitP28N18 +
      (gramNodeWeight 28 19 : ℤ) * pairsWide 930 eigenCrossLitP28N19 +
      (gramNodeWeight 28 20 : ℤ) * pairsWide 930 eigenCrossLitP28N20 +
      (gramNodeWeight 28 21 : ℤ) * pairsWide 930 eigenCrossLitP28N21 +
      (gramNodeWeight 28 22 : ℤ) * pairsWide 930 eigenCrossLitP28N22 +
      (gramNodeWeight 28 23 : ℤ) * pairsWide 930 eigenCrossLitP28N23 +
      (gramNodeWeight 28 24 : ℤ) * pairsWide 930 eigenCrossLitP28N24 +
      (gramNodeWeight 28 25 : ℤ) * pairsWide 930 eigenCrossLitP28N25 +
      (gramNodeWeight 28 26 : ℤ) * pairsWide 930 eigenCrossLitP28N26 +
      (gramNodeWeight 28 27 : ℤ) * pairsWide 930 eigenCrossLitP28N27 +
      (gramNodeWeight 28 28 : ℤ) * pairsWide 930 eigenCrossLitP28N28 +
      (gramNodeWeight 28 29 : ℤ) * pairsWide 930 eigenCrossLitP28N29 +
      (gramNodeWeight 28 30 : ℤ) * pairsWide 930 eigenCrossLitP28N30 +
      (gramNodeWeight 28 31 : ℤ) * pairsWide 930 eigenCrossLitP28N31 +
      zBias 256 930))

/-- The literal of panel `28` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP28 :
    (eigenCrossPanelLitP28 : ℤ) = eigenCrossPanelSum 28 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP28 : ℤ) =
      (gramNodeWeight 28 0 : ℤ) * pairsWide 930 eigenCrossLitP28N0 +
      (gramNodeWeight 28 1 : ℤ) * pairsWide 930 eigenCrossLitP28N1 +
      (gramNodeWeight 28 2 : ℤ) * pairsWide 930 eigenCrossLitP28N2 +
      (gramNodeWeight 28 3 : ℤ) * pairsWide 930 eigenCrossLitP28N3 +
      (gramNodeWeight 28 4 : ℤ) * pairsWide 930 eigenCrossLitP28N4 +
      (gramNodeWeight 28 5 : ℤ) * pairsWide 930 eigenCrossLitP28N5 +
      (gramNodeWeight 28 6 : ℤ) * pairsWide 930 eigenCrossLitP28N6 +
      (gramNodeWeight 28 7 : ℤ) * pairsWide 930 eigenCrossLitP28N7 +
      (gramNodeWeight 28 8 : ℤ) * pairsWide 930 eigenCrossLitP28N8 +
      (gramNodeWeight 28 9 : ℤ) * pairsWide 930 eigenCrossLitP28N9 +
      (gramNodeWeight 28 10 : ℤ) * pairsWide 930 eigenCrossLitP28N10 +
      (gramNodeWeight 28 11 : ℤ) * pairsWide 930 eigenCrossLitP28N11 +
      (gramNodeWeight 28 12 : ℤ) * pairsWide 930 eigenCrossLitP28N12 +
      (gramNodeWeight 28 13 : ℤ) * pairsWide 930 eigenCrossLitP28N13 +
      (gramNodeWeight 28 14 : ℤ) * pairsWide 930 eigenCrossLitP28N14 +
      (gramNodeWeight 28 15 : ℤ) * pairsWide 930 eigenCrossLitP28N15 +
      (gramNodeWeight 28 16 : ℤ) * pairsWide 930 eigenCrossLitP28N16 +
      (gramNodeWeight 28 17 : ℤ) * pairsWide 930 eigenCrossLitP28N17 +
      (gramNodeWeight 28 18 : ℤ) * pairsWide 930 eigenCrossLitP28N18 +
      (gramNodeWeight 28 19 : ℤ) * pairsWide 930 eigenCrossLitP28N19 +
      (gramNodeWeight 28 20 : ℤ) * pairsWide 930 eigenCrossLitP28N20 +
      (gramNodeWeight 28 21 : ℤ) * pairsWide 930 eigenCrossLitP28N21 +
      (gramNodeWeight 28 22 : ℤ) * pairsWide 930 eigenCrossLitP28N22 +
      (gramNodeWeight 28 23 : ℤ) * pairsWide 930 eigenCrossLitP28N23 +
      (gramNodeWeight 28 24 : ℤ) * pairsWide 930 eigenCrossLitP28N24 +
      (gramNodeWeight 28 25 : ℤ) * pairsWide 930 eigenCrossLitP28N25 +
      (gramNodeWeight 28 26 : ℤ) * pairsWide 930 eigenCrossLitP28N26 +
      (gramNodeWeight 28 27 : ℤ) * pairsWide 930 eigenCrossLitP28N27 +
      (gramNodeWeight 28 28 : ℤ) * pairsWide 930 eigenCrossLitP28N28 +
      (gramNodeWeight 28 29 : ℤ) * pairsWide 930 eigenCrossLitP28N29 +
      (gramNodeWeight 28 30 : ℤ) * pairsWide 930 eigenCrossLitP28N30 +
      (gramNodeWeight 28 31 : ℤ) * pairsWide 930 eigenCrossLitP28N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP28 : ℤ) =
          (gramNodeWeight 28 0 : ℤ) * pairsWide 930 eigenCrossLitP28N0 +
          (gramNodeWeight 28 1 : ℤ) * pairsWide 930 eigenCrossLitP28N1 +
          (gramNodeWeight 28 2 : ℤ) * pairsWide 930 eigenCrossLitP28N2 +
          (gramNodeWeight 28 3 : ℤ) * pairsWide 930 eigenCrossLitP28N3 +
          (gramNodeWeight 28 4 : ℤ) * pairsWide 930 eigenCrossLitP28N4 +
          (gramNodeWeight 28 5 : ℤ) * pairsWide 930 eigenCrossLitP28N5 +
          (gramNodeWeight 28 6 : ℤ) * pairsWide 930 eigenCrossLitP28N6 +
          (gramNodeWeight 28 7 : ℤ) * pairsWide 930 eigenCrossLitP28N7 +
          (gramNodeWeight 28 8 : ℤ) * pairsWide 930 eigenCrossLitP28N8 +
          (gramNodeWeight 28 9 : ℤ) * pairsWide 930 eigenCrossLitP28N9 +
          (gramNodeWeight 28 10 : ℤ) * pairsWide 930 eigenCrossLitP28N10 +
          (gramNodeWeight 28 11 : ℤ) * pairsWide 930 eigenCrossLitP28N11 +
          (gramNodeWeight 28 12 : ℤ) * pairsWide 930 eigenCrossLitP28N12 +
          (gramNodeWeight 28 13 : ℤ) * pairsWide 930 eigenCrossLitP28N13 +
          (gramNodeWeight 28 14 : ℤ) * pairsWide 930 eigenCrossLitP28N14 +
          (gramNodeWeight 28 15 : ℤ) * pairsWide 930 eigenCrossLitP28N15 +
          (gramNodeWeight 28 16 : ℤ) * pairsWide 930 eigenCrossLitP28N16 +
          (gramNodeWeight 28 17 : ℤ) * pairsWide 930 eigenCrossLitP28N17 +
          (gramNodeWeight 28 18 : ℤ) * pairsWide 930 eigenCrossLitP28N18 +
          (gramNodeWeight 28 19 : ℤ) * pairsWide 930 eigenCrossLitP28N19 +
          (gramNodeWeight 28 20 : ℤ) * pairsWide 930 eigenCrossLitP28N20 +
          (gramNodeWeight 28 21 : ℤ) * pairsWide 930 eigenCrossLitP28N21 +
          (gramNodeWeight 28 22 : ℤ) * pairsWide 930 eigenCrossLitP28N22 +
          (gramNodeWeight 28 23 : ℤ) * pairsWide 930 eigenCrossLitP28N23 +
          (gramNodeWeight 28 24 : ℤ) * pairsWide 930 eigenCrossLitP28N24 +
          (gramNodeWeight 28 25 : ℤ) * pairsWide 930 eigenCrossLitP28N25 +
          (gramNodeWeight 28 26 : ℤ) * pairsWide 930 eigenCrossLitP28N26 +
          (gramNodeWeight 28 27 : ℤ) * pairsWide 930 eigenCrossLitP28N27 +
          (gramNodeWeight 28 28 : ℤ) * pairsWide 930 eigenCrossLitP28N28 +
          (gramNodeWeight 28 29 : ℤ) * pairsWide 930 eigenCrossLitP28N29 +
          (gramNodeWeight 28 30 : ℤ) * pairsWide 930 eigenCrossLitP28N30 +
          (gramNodeWeight 28 31 : ℤ) * pairsWide 930 eigenCrossLitP28N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP28N0.1, eigenCrossP28N1.1, eigenCrossP28N2.1,
    eigenCrossP28N3.1, eigenCrossP28N4.1, eigenCrossP28N5.1,
    eigenCrossP28N6.1, eigenCrossP28N7.1, eigenCrossP28N8.1,
    eigenCrossP28N9.1, eigenCrossP28N10.1, eigenCrossP28N11.1,
    eigenCrossP28N12.1, eigenCrossP28N13.1, eigenCrossP28N14.1,
    eigenCrossP28N15.1, eigenCrossP28N16.1, eigenCrossP28N17.1,
    eigenCrossP28N18.1, eigenCrossP28N19.1, eigenCrossP28N20.1,
    eigenCrossP28N21.1, eigenCrossP28N22.1, eigenCrossP28N23.1,
    eigenCrossP28N24.1, eigenCrossP28N25.1, eigenCrossP28N26.1,
    eigenCrossP28N27.1, eigenCrossP28N28.1, eigenCrossP28N29.1,
    eigenCrossP28N30.1, eigenCrossP28N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
