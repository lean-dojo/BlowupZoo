/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P15A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P15B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P15A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P15B

/-!
# The kernel of the block of the eigenfunction on panel `15`

## Motivation

What do the `32` nodes of panel `15` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP15`, `eigenCrossAbsP15` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP15`, `eigenCrossPanelP15` (one example): the literal is
  `eigenCrossPanelSum 15` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P15A.lean` and `P15B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `15` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP15 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 15 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP15N0, eigenCrossFlagP15N1, eigenCrossFlagP15N2,
    eigenCrossFlagP15N3, eigenCrossFlagP15N4, eigenCrossFlagP15N5,
    eigenCrossFlagP15N6, eigenCrossFlagP15N7, eigenCrossFlagP15N8,
    eigenCrossFlagP15N9, eigenCrossFlagP15N10, eigenCrossFlagP15N11,
    eigenCrossFlagP15N12, eigenCrossFlagP15N13, eigenCrossFlagP15N14,
    eigenCrossFlagP15N15, eigenCrossFlagP15N16, eigenCrossFlagP15N17,
    eigenCrossFlagP15N18, eigenCrossFlagP15N19, eigenCrossFlagP15N20,
    eigenCrossFlagP15N21, eigenCrossFlagP15N22, eigenCrossFlagP15N23,
    eigenCrossFlagP15N24, eigenCrossFlagP15N25, eigenCrossFlagP15N26,
    eigenCrossFlagP15N27, eigenCrossFlagP15N28, eigenCrossFlagP15N29,
    eigenCrossFlagP15N30, eigenCrossFlagP15N31]

/-- At all `32` nodes of panel `15` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP15 : ∀ i < 32, eigenCrossAbsOk 15 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP15N0.2, eigenCrossP15N1.2, eigenCrossP15N2.2,
    eigenCrossP15N3.2, eigenCrossP15N4.2, eigenCrossP15N5.2,
    eigenCrossP15N6.2, eigenCrossP15N7.2, eigenCrossP15N8.2,
    eigenCrossP15N9.2, eigenCrossP15N10.2, eigenCrossP15N11.2,
    eigenCrossP15N12.2, eigenCrossP15N13.2, eigenCrossP15N14.2,
    eigenCrossP15N15.2, eigenCrossP15N16.2, eigenCrossP15N17.2,
    eigenCrossP15N18.2, eigenCrossP15N19.2, eigenCrossP15N20.2,
    eigenCrossP15N21.2, eigenCrossP15N22.2, eigenCrossP15N23.2,
    eigenCrossP15N24.2, eigenCrossP15N25.2, eigenCrossP15N26.2,
    eigenCrossP15N27.2, eigenCrossP15N28.2, eigenCrossP15N29.2,
    eigenCrossP15N30.2, eigenCrossP15N31.2]

/-- The pair rows of the `32` nodes of panel `15` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP15 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 15 0 : ℤ) * pairsWide 930 eigenCrossLitP15N0 +
      (gramNodeWeight 15 1 : ℤ) * pairsWide 930 eigenCrossLitP15N1 +
      (gramNodeWeight 15 2 : ℤ) * pairsWide 930 eigenCrossLitP15N2 +
      (gramNodeWeight 15 3 : ℤ) * pairsWide 930 eigenCrossLitP15N3 +
      (gramNodeWeight 15 4 : ℤ) * pairsWide 930 eigenCrossLitP15N4 +
      (gramNodeWeight 15 5 : ℤ) * pairsWide 930 eigenCrossLitP15N5 +
      (gramNodeWeight 15 6 : ℤ) * pairsWide 930 eigenCrossLitP15N6 +
      (gramNodeWeight 15 7 : ℤ) * pairsWide 930 eigenCrossLitP15N7 +
      (gramNodeWeight 15 8 : ℤ) * pairsWide 930 eigenCrossLitP15N8 +
      (gramNodeWeight 15 9 : ℤ) * pairsWide 930 eigenCrossLitP15N9 +
      (gramNodeWeight 15 10 : ℤ) * pairsWide 930 eigenCrossLitP15N10 +
      (gramNodeWeight 15 11 : ℤ) * pairsWide 930 eigenCrossLitP15N11 +
      (gramNodeWeight 15 12 : ℤ) * pairsWide 930 eigenCrossLitP15N12 +
      (gramNodeWeight 15 13 : ℤ) * pairsWide 930 eigenCrossLitP15N13 +
      (gramNodeWeight 15 14 : ℤ) * pairsWide 930 eigenCrossLitP15N14 +
      (gramNodeWeight 15 15 : ℤ) * pairsWide 930 eigenCrossLitP15N15 +
      (gramNodeWeight 15 16 : ℤ) * pairsWide 930 eigenCrossLitP15N16 +
      (gramNodeWeight 15 17 : ℤ) * pairsWide 930 eigenCrossLitP15N17 +
      (gramNodeWeight 15 18 : ℤ) * pairsWide 930 eigenCrossLitP15N18 +
      (gramNodeWeight 15 19 : ℤ) * pairsWide 930 eigenCrossLitP15N19 +
      (gramNodeWeight 15 20 : ℤ) * pairsWide 930 eigenCrossLitP15N20 +
      (gramNodeWeight 15 21 : ℤ) * pairsWide 930 eigenCrossLitP15N21 +
      (gramNodeWeight 15 22 : ℤ) * pairsWide 930 eigenCrossLitP15N22 +
      (gramNodeWeight 15 23 : ℤ) * pairsWide 930 eigenCrossLitP15N23 +
      (gramNodeWeight 15 24 : ℤ) * pairsWide 930 eigenCrossLitP15N24 +
      (gramNodeWeight 15 25 : ℤ) * pairsWide 930 eigenCrossLitP15N25 +
      (gramNodeWeight 15 26 : ℤ) * pairsWide 930 eigenCrossLitP15N26 +
      (gramNodeWeight 15 27 : ℤ) * pairsWide 930 eigenCrossLitP15N27 +
      (gramNodeWeight 15 28 : ℤ) * pairsWide 930 eigenCrossLitP15N28 +
      (gramNodeWeight 15 29 : ℤ) * pairsWide 930 eigenCrossLitP15N29 +
      (gramNodeWeight 15 30 : ℤ) * pairsWide 930 eigenCrossLitP15N30 +
      (gramNodeWeight 15 31 : ℤ) * pairsWide 930 eigenCrossLitP15N31 +
      zBias 256 930))

/-- The literal of panel `15` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP15 :
    (eigenCrossPanelLitP15 : ℤ) = eigenCrossPanelSum 15 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP15 : ℤ) =
      (gramNodeWeight 15 0 : ℤ) * pairsWide 930 eigenCrossLitP15N0 +
      (gramNodeWeight 15 1 : ℤ) * pairsWide 930 eigenCrossLitP15N1 +
      (gramNodeWeight 15 2 : ℤ) * pairsWide 930 eigenCrossLitP15N2 +
      (gramNodeWeight 15 3 : ℤ) * pairsWide 930 eigenCrossLitP15N3 +
      (gramNodeWeight 15 4 : ℤ) * pairsWide 930 eigenCrossLitP15N4 +
      (gramNodeWeight 15 5 : ℤ) * pairsWide 930 eigenCrossLitP15N5 +
      (gramNodeWeight 15 6 : ℤ) * pairsWide 930 eigenCrossLitP15N6 +
      (gramNodeWeight 15 7 : ℤ) * pairsWide 930 eigenCrossLitP15N7 +
      (gramNodeWeight 15 8 : ℤ) * pairsWide 930 eigenCrossLitP15N8 +
      (gramNodeWeight 15 9 : ℤ) * pairsWide 930 eigenCrossLitP15N9 +
      (gramNodeWeight 15 10 : ℤ) * pairsWide 930 eigenCrossLitP15N10 +
      (gramNodeWeight 15 11 : ℤ) * pairsWide 930 eigenCrossLitP15N11 +
      (gramNodeWeight 15 12 : ℤ) * pairsWide 930 eigenCrossLitP15N12 +
      (gramNodeWeight 15 13 : ℤ) * pairsWide 930 eigenCrossLitP15N13 +
      (gramNodeWeight 15 14 : ℤ) * pairsWide 930 eigenCrossLitP15N14 +
      (gramNodeWeight 15 15 : ℤ) * pairsWide 930 eigenCrossLitP15N15 +
      (gramNodeWeight 15 16 : ℤ) * pairsWide 930 eigenCrossLitP15N16 +
      (gramNodeWeight 15 17 : ℤ) * pairsWide 930 eigenCrossLitP15N17 +
      (gramNodeWeight 15 18 : ℤ) * pairsWide 930 eigenCrossLitP15N18 +
      (gramNodeWeight 15 19 : ℤ) * pairsWide 930 eigenCrossLitP15N19 +
      (gramNodeWeight 15 20 : ℤ) * pairsWide 930 eigenCrossLitP15N20 +
      (gramNodeWeight 15 21 : ℤ) * pairsWide 930 eigenCrossLitP15N21 +
      (gramNodeWeight 15 22 : ℤ) * pairsWide 930 eigenCrossLitP15N22 +
      (gramNodeWeight 15 23 : ℤ) * pairsWide 930 eigenCrossLitP15N23 +
      (gramNodeWeight 15 24 : ℤ) * pairsWide 930 eigenCrossLitP15N24 +
      (gramNodeWeight 15 25 : ℤ) * pairsWide 930 eigenCrossLitP15N25 +
      (gramNodeWeight 15 26 : ℤ) * pairsWide 930 eigenCrossLitP15N26 +
      (gramNodeWeight 15 27 : ℤ) * pairsWide 930 eigenCrossLitP15N27 +
      (gramNodeWeight 15 28 : ℤ) * pairsWide 930 eigenCrossLitP15N28 +
      (gramNodeWeight 15 29 : ℤ) * pairsWide 930 eigenCrossLitP15N29 +
      (gramNodeWeight 15 30 : ℤ) * pairsWide 930 eigenCrossLitP15N30 +
      (gramNodeWeight 15 31 : ℤ) * pairsWide 930 eigenCrossLitP15N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP15 : ℤ) =
          (gramNodeWeight 15 0 : ℤ) * pairsWide 930 eigenCrossLitP15N0 +
          (gramNodeWeight 15 1 : ℤ) * pairsWide 930 eigenCrossLitP15N1 +
          (gramNodeWeight 15 2 : ℤ) * pairsWide 930 eigenCrossLitP15N2 +
          (gramNodeWeight 15 3 : ℤ) * pairsWide 930 eigenCrossLitP15N3 +
          (gramNodeWeight 15 4 : ℤ) * pairsWide 930 eigenCrossLitP15N4 +
          (gramNodeWeight 15 5 : ℤ) * pairsWide 930 eigenCrossLitP15N5 +
          (gramNodeWeight 15 6 : ℤ) * pairsWide 930 eigenCrossLitP15N6 +
          (gramNodeWeight 15 7 : ℤ) * pairsWide 930 eigenCrossLitP15N7 +
          (gramNodeWeight 15 8 : ℤ) * pairsWide 930 eigenCrossLitP15N8 +
          (gramNodeWeight 15 9 : ℤ) * pairsWide 930 eigenCrossLitP15N9 +
          (gramNodeWeight 15 10 : ℤ) * pairsWide 930 eigenCrossLitP15N10 +
          (gramNodeWeight 15 11 : ℤ) * pairsWide 930 eigenCrossLitP15N11 +
          (gramNodeWeight 15 12 : ℤ) * pairsWide 930 eigenCrossLitP15N12 +
          (gramNodeWeight 15 13 : ℤ) * pairsWide 930 eigenCrossLitP15N13 +
          (gramNodeWeight 15 14 : ℤ) * pairsWide 930 eigenCrossLitP15N14 +
          (gramNodeWeight 15 15 : ℤ) * pairsWide 930 eigenCrossLitP15N15 +
          (gramNodeWeight 15 16 : ℤ) * pairsWide 930 eigenCrossLitP15N16 +
          (gramNodeWeight 15 17 : ℤ) * pairsWide 930 eigenCrossLitP15N17 +
          (gramNodeWeight 15 18 : ℤ) * pairsWide 930 eigenCrossLitP15N18 +
          (gramNodeWeight 15 19 : ℤ) * pairsWide 930 eigenCrossLitP15N19 +
          (gramNodeWeight 15 20 : ℤ) * pairsWide 930 eigenCrossLitP15N20 +
          (gramNodeWeight 15 21 : ℤ) * pairsWide 930 eigenCrossLitP15N21 +
          (gramNodeWeight 15 22 : ℤ) * pairsWide 930 eigenCrossLitP15N22 +
          (gramNodeWeight 15 23 : ℤ) * pairsWide 930 eigenCrossLitP15N23 +
          (gramNodeWeight 15 24 : ℤ) * pairsWide 930 eigenCrossLitP15N24 +
          (gramNodeWeight 15 25 : ℤ) * pairsWide 930 eigenCrossLitP15N25 +
          (gramNodeWeight 15 26 : ℤ) * pairsWide 930 eigenCrossLitP15N26 +
          (gramNodeWeight 15 27 : ℤ) * pairsWide 930 eigenCrossLitP15N27 +
          (gramNodeWeight 15 28 : ℤ) * pairsWide 930 eigenCrossLitP15N28 +
          (gramNodeWeight 15 29 : ℤ) * pairsWide 930 eigenCrossLitP15N29 +
          (gramNodeWeight 15 30 : ℤ) * pairsWide 930 eigenCrossLitP15N30 +
          (gramNodeWeight 15 31 : ℤ) * pairsWide 930 eigenCrossLitP15N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP15N0.1, eigenCrossP15N1.1, eigenCrossP15N2.1,
    eigenCrossP15N3.1, eigenCrossP15N4.1, eigenCrossP15N5.1,
    eigenCrossP15N6.1, eigenCrossP15N7.1, eigenCrossP15N8.1,
    eigenCrossP15N9.1, eigenCrossP15N10.1, eigenCrossP15N11.1,
    eigenCrossP15N12.1, eigenCrossP15N13.1, eigenCrossP15N14.1,
    eigenCrossP15N15.1, eigenCrossP15N16.1, eigenCrossP15N17.1,
    eigenCrossP15N18.1, eigenCrossP15N19.1, eigenCrossP15N20.1,
    eigenCrossP15N21.1, eigenCrossP15N22.1, eigenCrossP15N23.1,
    eigenCrossP15N24.1, eigenCrossP15N25.1, eigenCrossP15N26.1,
    eigenCrossP15N27.1, eigenCrossP15N28.1, eigenCrossP15N29.1,
    eigenCrossP15N30.1, eigenCrossP15N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
