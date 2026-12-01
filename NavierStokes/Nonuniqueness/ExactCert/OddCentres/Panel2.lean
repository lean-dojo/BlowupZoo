/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P2A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P2B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P2A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P2B

/-!
# The kernel of the block of the eigenfunction on panel `2`

## Motivation

What do the `32` nodes of panel `2` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP2`, `eigenCrossAbsP2` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP2`, `eigenCrossPanelP2` (one example): the literal is `eigenCrossPanelSum 2`
  plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P2A.lean` and `P2B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `2` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP2 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 2 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP2N0, eigenCrossFlagP2N1, eigenCrossFlagP2N2,
    eigenCrossFlagP2N3, eigenCrossFlagP2N4, eigenCrossFlagP2N5,
    eigenCrossFlagP2N6, eigenCrossFlagP2N7, eigenCrossFlagP2N8,
    eigenCrossFlagP2N9, eigenCrossFlagP2N10, eigenCrossFlagP2N11,
    eigenCrossFlagP2N12, eigenCrossFlagP2N13, eigenCrossFlagP2N14,
    eigenCrossFlagP2N15, eigenCrossFlagP2N16, eigenCrossFlagP2N17,
    eigenCrossFlagP2N18, eigenCrossFlagP2N19, eigenCrossFlagP2N20,
    eigenCrossFlagP2N21, eigenCrossFlagP2N22, eigenCrossFlagP2N23,
    eigenCrossFlagP2N24, eigenCrossFlagP2N25, eigenCrossFlagP2N26,
    eigenCrossFlagP2N27, eigenCrossFlagP2N28, eigenCrossFlagP2N29,
    eigenCrossFlagP2N30, eigenCrossFlagP2N31]

/-- At all `32` nodes of panel `2` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP2 : ∀ i < 32, eigenCrossAbsOk 2 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP2N0.2, eigenCrossP2N1.2, eigenCrossP2N2.2,
    eigenCrossP2N3.2, eigenCrossP2N4.2, eigenCrossP2N5.2,
    eigenCrossP2N6.2, eigenCrossP2N7.2, eigenCrossP2N8.2,
    eigenCrossP2N9.2, eigenCrossP2N10.2, eigenCrossP2N11.2,
    eigenCrossP2N12.2, eigenCrossP2N13.2, eigenCrossP2N14.2,
    eigenCrossP2N15.2, eigenCrossP2N16.2, eigenCrossP2N17.2,
    eigenCrossP2N18.2, eigenCrossP2N19.2, eigenCrossP2N20.2,
    eigenCrossP2N21.2, eigenCrossP2N22.2, eigenCrossP2N23.2,
    eigenCrossP2N24.2, eigenCrossP2N25.2, eigenCrossP2N26.2,
    eigenCrossP2N27.2, eigenCrossP2N28.2, eigenCrossP2N29.2,
    eigenCrossP2N30.2, eigenCrossP2N31.2]

/-- The pair rows of the `32` nodes of panel `2` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP2 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 2 0 : ℤ) * pairsWide 930 eigenCrossLitP2N0 +
      (gramNodeWeight 2 1 : ℤ) * pairsWide 930 eigenCrossLitP2N1 +
      (gramNodeWeight 2 2 : ℤ) * pairsWide 930 eigenCrossLitP2N2 +
      (gramNodeWeight 2 3 : ℤ) * pairsWide 930 eigenCrossLitP2N3 +
      (gramNodeWeight 2 4 : ℤ) * pairsWide 930 eigenCrossLitP2N4 +
      (gramNodeWeight 2 5 : ℤ) * pairsWide 930 eigenCrossLitP2N5 +
      (gramNodeWeight 2 6 : ℤ) * pairsWide 930 eigenCrossLitP2N6 +
      (gramNodeWeight 2 7 : ℤ) * pairsWide 930 eigenCrossLitP2N7 +
      (gramNodeWeight 2 8 : ℤ) * pairsWide 930 eigenCrossLitP2N8 +
      (gramNodeWeight 2 9 : ℤ) * pairsWide 930 eigenCrossLitP2N9 +
      (gramNodeWeight 2 10 : ℤ) * pairsWide 930 eigenCrossLitP2N10 +
      (gramNodeWeight 2 11 : ℤ) * pairsWide 930 eigenCrossLitP2N11 +
      (gramNodeWeight 2 12 : ℤ) * pairsWide 930 eigenCrossLitP2N12 +
      (gramNodeWeight 2 13 : ℤ) * pairsWide 930 eigenCrossLitP2N13 +
      (gramNodeWeight 2 14 : ℤ) * pairsWide 930 eigenCrossLitP2N14 +
      (gramNodeWeight 2 15 : ℤ) * pairsWide 930 eigenCrossLitP2N15 +
      (gramNodeWeight 2 16 : ℤ) * pairsWide 930 eigenCrossLitP2N16 +
      (gramNodeWeight 2 17 : ℤ) * pairsWide 930 eigenCrossLitP2N17 +
      (gramNodeWeight 2 18 : ℤ) * pairsWide 930 eigenCrossLitP2N18 +
      (gramNodeWeight 2 19 : ℤ) * pairsWide 930 eigenCrossLitP2N19 +
      (gramNodeWeight 2 20 : ℤ) * pairsWide 930 eigenCrossLitP2N20 +
      (gramNodeWeight 2 21 : ℤ) * pairsWide 930 eigenCrossLitP2N21 +
      (gramNodeWeight 2 22 : ℤ) * pairsWide 930 eigenCrossLitP2N22 +
      (gramNodeWeight 2 23 : ℤ) * pairsWide 930 eigenCrossLitP2N23 +
      (gramNodeWeight 2 24 : ℤ) * pairsWide 930 eigenCrossLitP2N24 +
      (gramNodeWeight 2 25 : ℤ) * pairsWide 930 eigenCrossLitP2N25 +
      (gramNodeWeight 2 26 : ℤ) * pairsWide 930 eigenCrossLitP2N26 +
      (gramNodeWeight 2 27 : ℤ) * pairsWide 930 eigenCrossLitP2N27 +
      (gramNodeWeight 2 28 : ℤ) * pairsWide 930 eigenCrossLitP2N28 +
      (gramNodeWeight 2 29 : ℤ) * pairsWide 930 eigenCrossLitP2N29 +
      (gramNodeWeight 2 30 : ℤ) * pairsWide 930 eigenCrossLitP2N30 +
      (gramNodeWeight 2 31 : ℤ) * pairsWide 930 eigenCrossLitP2N31 +
      zBias 256 930))

/-- The literal of panel `2` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP2 :
    (eigenCrossPanelLitP2 : ℤ) = eigenCrossPanelSum 2 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP2 : ℤ) =
      (gramNodeWeight 2 0 : ℤ) * pairsWide 930 eigenCrossLitP2N0 +
      (gramNodeWeight 2 1 : ℤ) * pairsWide 930 eigenCrossLitP2N1 +
      (gramNodeWeight 2 2 : ℤ) * pairsWide 930 eigenCrossLitP2N2 +
      (gramNodeWeight 2 3 : ℤ) * pairsWide 930 eigenCrossLitP2N3 +
      (gramNodeWeight 2 4 : ℤ) * pairsWide 930 eigenCrossLitP2N4 +
      (gramNodeWeight 2 5 : ℤ) * pairsWide 930 eigenCrossLitP2N5 +
      (gramNodeWeight 2 6 : ℤ) * pairsWide 930 eigenCrossLitP2N6 +
      (gramNodeWeight 2 7 : ℤ) * pairsWide 930 eigenCrossLitP2N7 +
      (gramNodeWeight 2 8 : ℤ) * pairsWide 930 eigenCrossLitP2N8 +
      (gramNodeWeight 2 9 : ℤ) * pairsWide 930 eigenCrossLitP2N9 +
      (gramNodeWeight 2 10 : ℤ) * pairsWide 930 eigenCrossLitP2N10 +
      (gramNodeWeight 2 11 : ℤ) * pairsWide 930 eigenCrossLitP2N11 +
      (gramNodeWeight 2 12 : ℤ) * pairsWide 930 eigenCrossLitP2N12 +
      (gramNodeWeight 2 13 : ℤ) * pairsWide 930 eigenCrossLitP2N13 +
      (gramNodeWeight 2 14 : ℤ) * pairsWide 930 eigenCrossLitP2N14 +
      (gramNodeWeight 2 15 : ℤ) * pairsWide 930 eigenCrossLitP2N15 +
      (gramNodeWeight 2 16 : ℤ) * pairsWide 930 eigenCrossLitP2N16 +
      (gramNodeWeight 2 17 : ℤ) * pairsWide 930 eigenCrossLitP2N17 +
      (gramNodeWeight 2 18 : ℤ) * pairsWide 930 eigenCrossLitP2N18 +
      (gramNodeWeight 2 19 : ℤ) * pairsWide 930 eigenCrossLitP2N19 +
      (gramNodeWeight 2 20 : ℤ) * pairsWide 930 eigenCrossLitP2N20 +
      (gramNodeWeight 2 21 : ℤ) * pairsWide 930 eigenCrossLitP2N21 +
      (gramNodeWeight 2 22 : ℤ) * pairsWide 930 eigenCrossLitP2N22 +
      (gramNodeWeight 2 23 : ℤ) * pairsWide 930 eigenCrossLitP2N23 +
      (gramNodeWeight 2 24 : ℤ) * pairsWide 930 eigenCrossLitP2N24 +
      (gramNodeWeight 2 25 : ℤ) * pairsWide 930 eigenCrossLitP2N25 +
      (gramNodeWeight 2 26 : ℤ) * pairsWide 930 eigenCrossLitP2N26 +
      (gramNodeWeight 2 27 : ℤ) * pairsWide 930 eigenCrossLitP2N27 +
      (gramNodeWeight 2 28 : ℤ) * pairsWide 930 eigenCrossLitP2N28 +
      (gramNodeWeight 2 29 : ℤ) * pairsWide 930 eigenCrossLitP2N29 +
      (gramNodeWeight 2 30 : ℤ) * pairsWide 930 eigenCrossLitP2N30 +
      (gramNodeWeight 2 31 : ℤ) * pairsWide 930 eigenCrossLitP2N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP2 : ℤ) =
          (gramNodeWeight 2 0 : ℤ) * pairsWide 930 eigenCrossLitP2N0 +
          (gramNodeWeight 2 1 : ℤ) * pairsWide 930 eigenCrossLitP2N1 +
          (gramNodeWeight 2 2 : ℤ) * pairsWide 930 eigenCrossLitP2N2 +
          (gramNodeWeight 2 3 : ℤ) * pairsWide 930 eigenCrossLitP2N3 +
          (gramNodeWeight 2 4 : ℤ) * pairsWide 930 eigenCrossLitP2N4 +
          (gramNodeWeight 2 5 : ℤ) * pairsWide 930 eigenCrossLitP2N5 +
          (gramNodeWeight 2 6 : ℤ) * pairsWide 930 eigenCrossLitP2N6 +
          (gramNodeWeight 2 7 : ℤ) * pairsWide 930 eigenCrossLitP2N7 +
          (gramNodeWeight 2 8 : ℤ) * pairsWide 930 eigenCrossLitP2N8 +
          (gramNodeWeight 2 9 : ℤ) * pairsWide 930 eigenCrossLitP2N9 +
          (gramNodeWeight 2 10 : ℤ) * pairsWide 930 eigenCrossLitP2N10 +
          (gramNodeWeight 2 11 : ℤ) * pairsWide 930 eigenCrossLitP2N11 +
          (gramNodeWeight 2 12 : ℤ) * pairsWide 930 eigenCrossLitP2N12 +
          (gramNodeWeight 2 13 : ℤ) * pairsWide 930 eigenCrossLitP2N13 +
          (gramNodeWeight 2 14 : ℤ) * pairsWide 930 eigenCrossLitP2N14 +
          (gramNodeWeight 2 15 : ℤ) * pairsWide 930 eigenCrossLitP2N15 +
          (gramNodeWeight 2 16 : ℤ) * pairsWide 930 eigenCrossLitP2N16 +
          (gramNodeWeight 2 17 : ℤ) * pairsWide 930 eigenCrossLitP2N17 +
          (gramNodeWeight 2 18 : ℤ) * pairsWide 930 eigenCrossLitP2N18 +
          (gramNodeWeight 2 19 : ℤ) * pairsWide 930 eigenCrossLitP2N19 +
          (gramNodeWeight 2 20 : ℤ) * pairsWide 930 eigenCrossLitP2N20 +
          (gramNodeWeight 2 21 : ℤ) * pairsWide 930 eigenCrossLitP2N21 +
          (gramNodeWeight 2 22 : ℤ) * pairsWide 930 eigenCrossLitP2N22 +
          (gramNodeWeight 2 23 : ℤ) * pairsWide 930 eigenCrossLitP2N23 +
          (gramNodeWeight 2 24 : ℤ) * pairsWide 930 eigenCrossLitP2N24 +
          (gramNodeWeight 2 25 : ℤ) * pairsWide 930 eigenCrossLitP2N25 +
          (gramNodeWeight 2 26 : ℤ) * pairsWide 930 eigenCrossLitP2N26 +
          (gramNodeWeight 2 27 : ℤ) * pairsWide 930 eigenCrossLitP2N27 +
          (gramNodeWeight 2 28 : ℤ) * pairsWide 930 eigenCrossLitP2N28 +
          (gramNodeWeight 2 29 : ℤ) * pairsWide 930 eigenCrossLitP2N29 +
          (gramNodeWeight 2 30 : ℤ) * pairsWide 930 eigenCrossLitP2N30 +
          (gramNodeWeight 2 31 : ℤ) * pairsWide 930 eigenCrossLitP2N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP2N0.1, eigenCrossP2N1.1, eigenCrossP2N2.1,
    eigenCrossP2N3.1, eigenCrossP2N4.1, eigenCrossP2N5.1,
    eigenCrossP2N6.1, eigenCrossP2N7.1, eigenCrossP2N8.1,
    eigenCrossP2N9.1, eigenCrossP2N10.1, eigenCrossP2N11.1,
    eigenCrossP2N12.1, eigenCrossP2N13.1, eigenCrossP2N14.1,
    eigenCrossP2N15.1, eigenCrossP2N16.1, eigenCrossP2N17.1,
    eigenCrossP2N18.1, eigenCrossP2N19.1, eigenCrossP2N20.1,
    eigenCrossP2N21.1, eigenCrossP2N22.1, eigenCrossP2N23.1,
    eigenCrossP2N24.1, eigenCrossP2N25.1, eigenCrossP2N26.1,
    eigenCrossP2N27.1, eigenCrossP2N28.1, eigenCrossP2N29.1,
    eigenCrossP2N30.1, eigenCrossP2N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
