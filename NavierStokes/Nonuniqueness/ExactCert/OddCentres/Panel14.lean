/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P14A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P14B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P14A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P14B

/-!
# The kernel of the block of the eigenfunction on panel `14`

## Motivation

What do the `32` nodes of panel `14` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP14`, `eigenCrossAbsP14` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP14`, `eigenCrossPanelP14` (one example): the literal is
  `eigenCrossPanelSum 14` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P14A.lean` and `P14B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `14` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP14 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 14 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP14N0, eigenCrossFlagP14N1, eigenCrossFlagP14N2,
    eigenCrossFlagP14N3, eigenCrossFlagP14N4, eigenCrossFlagP14N5,
    eigenCrossFlagP14N6, eigenCrossFlagP14N7, eigenCrossFlagP14N8,
    eigenCrossFlagP14N9, eigenCrossFlagP14N10, eigenCrossFlagP14N11,
    eigenCrossFlagP14N12, eigenCrossFlagP14N13, eigenCrossFlagP14N14,
    eigenCrossFlagP14N15, eigenCrossFlagP14N16, eigenCrossFlagP14N17,
    eigenCrossFlagP14N18, eigenCrossFlagP14N19, eigenCrossFlagP14N20,
    eigenCrossFlagP14N21, eigenCrossFlagP14N22, eigenCrossFlagP14N23,
    eigenCrossFlagP14N24, eigenCrossFlagP14N25, eigenCrossFlagP14N26,
    eigenCrossFlagP14N27, eigenCrossFlagP14N28, eigenCrossFlagP14N29,
    eigenCrossFlagP14N30, eigenCrossFlagP14N31]

/-- At all `32` nodes of panel `14` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP14 : ∀ i < 32, eigenCrossAbsOk 14 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP14N0.2, eigenCrossP14N1.2, eigenCrossP14N2.2,
    eigenCrossP14N3.2, eigenCrossP14N4.2, eigenCrossP14N5.2,
    eigenCrossP14N6.2, eigenCrossP14N7.2, eigenCrossP14N8.2,
    eigenCrossP14N9.2, eigenCrossP14N10.2, eigenCrossP14N11.2,
    eigenCrossP14N12.2, eigenCrossP14N13.2, eigenCrossP14N14.2,
    eigenCrossP14N15.2, eigenCrossP14N16.2, eigenCrossP14N17.2,
    eigenCrossP14N18.2, eigenCrossP14N19.2, eigenCrossP14N20.2,
    eigenCrossP14N21.2, eigenCrossP14N22.2, eigenCrossP14N23.2,
    eigenCrossP14N24.2, eigenCrossP14N25.2, eigenCrossP14N26.2,
    eigenCrossP14N27.2, eigenCrossP14N28.2, eigenCrossP14N29.2,
    eigenCrossP14N30.2, eigenCrossP14N31.2]

/-- The pair rows of the `32` nodes of panel `14` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP14 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 14 0 : ℤ) * pairsWide 930 eigenCrossLitP14N0 +
      (gramNodeWeight 14 1 : ℤ) * pairsWide 930 eigenCrossLitP14N1 +
      (gramNodeWeight 14 2 : ℤ) * pairsWide 930 eigenCrossLitP14N2 +
      (gramNodeWeight 14 3 : ℤ) * pairsWide 930 eigenCrossLitP14N3 +
      (gramNodeWeight 14 4 : ℤ) * pairsWide 930 eigenCrossLitP14N4 +
      (gramNodeWeight 14 5 : ℤ) * pairsWide 930 eigenCrossLitP14N5 +
      (gramNodeWeight 14 6 : ℤ) * pairsWide 930 eigenCrossLitP14N6 +
      (gramNodeWeight 14 7 : ℤ) * pairsWide 930 eigenCrossLitP14N7 +
      (gramNodeWeight 14 8 : ℤ) * pairsWide 930 eigenCrossLitP14N8 +
      (gramNodeWeight 14 9 : ℤ) * pairsWide 930 eigenCrossLitP14N9 +
      (gramNodeWeight 14 10 : ℤ) * pairsWide 930 eigenCrossLitP14N10 +
      (gramNodeWeight 14 11 : ℤ) * pairsWide 930 eigenCrossLitP14N11 +
      (gramNodeWeight 14 12 : ℤ) * pairsWide 930 eigenCrossLitP14N12 +
      (gramNodeWeight 14 13 : ℤ) * pairsWide 930 eigenCrossLitP14N13 +
      (gramNodeWeight 14 14 : ℤ) * pairsWide 930 eigenCrossLitP14N14 +
      (gramNodeWeight 14 15 : ℤ) * pairsWide 930 eigenCrossLitP14N15 +
      (gramNodeWeight 14 16 : ℤ) * pairsWide 930 eigenCrossLitP14N16 +
      (gramNodeWeight 14 17 : ℤ) * pairsWide 930 eigenCrossLitP14N17 +
      (gramNodeWeight 14 18 : ℤ) * pairsWide 930 eigenCrossLitP14N18 +
      (gramNodeWeight 14 19 : ℤ) * pairsWide 930 eigenCrossLitP14N19 +
      (gramNodeWeight 14 20 : ℤ) * pairsWide 930 eigenCrossLitP14N20 +
      (gramNodeWeight 14 21 : ℤ) * pairsWide 930 eigenCrossLitP14N21 +
      (gramNodeWeight 14 22 : ℤ) * pairsWide 930 eigenCrossLitP14N22 +
      (gramNodeWeight 14 23 : ℤ) * pairsWide 930 eigenCrossLitP14N23 +
      (gramNodeWeight 14 24 : ℤ) * pairsWide 930 eigenCrossLitP14N24 +
      (gramNodeWeight 14 25 : ℤ) * pairsWide 930 eigenCrossLitP14N25 +
      (gramNodeWeight 14 26 : ℤ) * pairsWide 930 eigenCrossLitP14N26 +
      (gramNodeWeight 14 27 : ℤ) * pairsWide 930 eigenCrossLitP14N27 +
      (gramNodeWeight 14 28 : ℤ) * pairsWide 930 eigenCrossLitP14N28 +
      (gramNodeWeight 14 29 : ℤ) * pairsWide 930 eigenCrossLitP14N29 +
      (gramNodeWeight 14 30 : ℤ) * pairsWide 930 eigenCrossLitP14N30 +
      (gramNodeWeight 14 31 : ℤ) * pairsWide 930 eigenCrossLitP14N31 +
      zBias 256 930))

/-- The literal of panel `14` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP14 :
    (eigenCrossPanelLitP14 : ℤ) = eigenCrossPanelSum 14 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP14 : ℤ) =
      (gramNodeWeight 14 0 : ℤ) * pairsWide 930 eigenCrossLitP14N0 +
      (gramNodeWeight 14 1 : ℤ) * pairsWide 930 eigenCrossLitP14N1 +
      (gramNodeWeight 14 2 : ℤ) * pairsWide 930 eigenCrossLitP14N2 +
      (gramNodeWeight 14 3 : ℤ) * pairsWide 930 eigenCrossLitP14N3 +
      (gramNodeWeight 14 4 : ℤ) * pairsWide 930 eigenCrossLitP14N4 +
      (gramNodeWeight 14 5 : ℤ) * pairsWide 930 eigenCrossLitP14N5 +
      (gramNodeWeight 14 6 : ℤ) * pairsWide 930 eigenCrossLitP14N6 +
      (gramNodeWeight 14 7 : ℤ) * pairsWide 930 eigenCrossLitP14N7 +
      (gramNodeWeight 14 8 : ℤ) * pairsWide 930 eigenCrossLitP14N8 +
      (gramNodeWeight 14 9 : ℤ) * pairsWide 930 eigenCrossLitP14N9 +
      (gramNodeWeight 14 10 : ℤ) * pairsWide 930 eigenCrossLitP14N10 +
      (gramNodeWeight 14 11 : ℤ) * pairsWide 930 eigenCrossLitP14N11 +
      (gramNodeWeight 14 12 : ℤ) * pairsWide 930 eigenCrossLitP14N12 +
      (gramNodeWeight 14 13 : ℤ) * pairsWide 930 eigenCrossLitP14N13 +
      (gramNodeWeight 14 14 : ℤ) * pairsWide 930 eigenCrossLitP14N14 +
      (gramNodeWeight 14 15 : ℤ) * pairsWide 930 eigenCrossLitP14N15 +
      (gramNodeWeight 14 16 : ℤ) * pairsWide 930 eigenCrossLitP14N16 +
      (gramNodeWeight 14 17 : ℤ) * pairsWide 930 eigenCrossLitP14N17 +
      (gramNodeWeight 14 18 : ℤ) * pairsWide 930 eigenCrossLitP14N18 +
      (gramNodeWeight 14 19 : ℤ) * pairsWide 930 eigenCrossLitP14N19 +
      (gramNodeWeight 14 20 : ℤ) * pairsWide 930 eigenCrossLitP14N20 +
      (gramNodeWeight 14 21 : ℤ) * pairsWide 930 eigenCrossLitP14N21 +
      (gramNodeWeight 14 22 : ℤ) * pairsWide 930 eigenCrossLitP14N22 +
      (gramNodeWeight 14 23 : ℤ) * pairsWide 930 eigenCrossLitP14N23 +
      (gramNodeWeight 14 24 : ℤ) * pairsWide 930 eigenCrossLitP14N24 +
      (gramNodeWeight 14 25 : ℤ) * pairsWide 930 eigenCrossLitP14N25 +
      (gramNodeWeight 14 26 : ℤ) * pairsWide 930 eigenCrossLitP14N26 +
      (gramNodeWeight 14 27 : ℤ) * pairsWide 930 eigenCrossLitP14N27 +
      (gramNodeWeight 14 28 : ℤ) * pairsWide 930 eigenCrossLitP14N28 +
      (gramNodeWeight 14 29 : ℤ) * pairsWide 930 eigenCrossLitP14N29 +
      (gramNodeWeight 14 30 : ℤ) * pairsWide 930 eigenCrossLitP14N30 +
      (gramNodeWeight 14 31 : ℤ) * pairsWide 930 eigenCrossLitP14N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP14 : ℤ) =
          (gramNodeWeight 14 0 : ℤ) * pairsWide 930 eigenCrossLitP14N0 +
          (gramNodeWeight 14 1 : ℤ) * pairsWide 930 eigenCrossLitP14N1 +
          (gramNodeWeight 14 2 : ℤ) * pairsWide 930 eigenCrossLitP14N2 +
          (gramNodeWeight 14 3 : ℤ) * pairsWide 930 eigenCrossLitP14N3 +
          (gramNodeWeight 14 4 : ℤ) * pairsWide 930 eigenCrossLitP14N4 +
          (gramNodeWeight 14 5 : ℤ) * pairsWide 930 eigenCrossLitP14N5 +
          (gramNodeWeight 14 6 : ℤ) * pairsWide 930 eigenCrossLitP14N6 +
          (gramNodeWeight 14 7 : ℤ) * pairsWide 930 eigenCrossLitP14N7 +
          (gramNodeWeight 14 8 : ℤ) * pairsWide 930 eigenCrossLitP14N8 +
          (gramNodeWeight 14 9 : ℤ) * pairsWide 930 eigenCrossLitP14N9 +
          (gramNodeWeight 14 10 : ℤ) * pairsWide 930 eigenCrossLitP14N10 +
          (gramNodeWeight 14 11 : ℤ) * pairsWide 930 eigenCrossLitP14N11 +
          (gramNodeWeight 14 12 : ℤ) * pairsWide 930 eigenCrossLitP14N12 +
          (gramNodeWeight 14 13 : ℤ) * pairsWide 930 eigenCrossLitP14N13 +
          (gramNodeWeight 14 14 : ℤ) * pairsWide 930 eigenCrossLitP14N14 +
          (gramNodeWeight 14 15 : ℤ) * pairsWide 930 eigenCrossLitP14N15 +
          (gramNodeWeight 14 16 : ℤ) * pairsWide 930 eigenCrossLitP14N16 +
          (gramNodeWeight 14 17 : ℤ) * pairsWide 930 eigenCrossLitP14N17 +
          (gramNodeWeight 14 18 : ℤ) * pairsWide 930 eigenCrossLitP14N18 +
          (gramNodeWeight 14 19 : ℤ) * pairsWide 930 eigenCrossLitP14N19 +
          (gramNodeWeight 14 20 : ℤ) * pairsWide 930 eigenCrossLitP14N20 +
          (gramNodeWeight 14 21 : ℤ) * pairsWide 930 eigenCrossLitP14N21 +
          (gramNodeWeight 14 22 : ℤ) * pairsWide 930 eigenCrossLitP14N22 +
          (gramNodeWeight 14 23 : ℤ) * pairsWide 930 eigenCrossLitP14N23 +
          (gramNodeWeight 14 24 : ℤ) * pairsWide 930 eigenCrossLitP14N24 +
          (gramNodeWeight 14 25 : ℤ) * pairsWide 930 eigenCrossLitP14N25 +
          (gramNodeWeight 14 26 : ℤ) * pairsWide 930 eigenCrossLitP14N26 +
          (gramNodeWeight 14 27 : ℤ) * pairsWide 930 eigenCrossLitP14N27 +
          (gramNodeWeight 14 28 : ℤ) * pairsWide 930 eigenCrossLitP14N28 +
          (gramNodeWeight 14 29 : ℤ) * pairsWide 930 eigenCrossLitP14N29 +
          (gramNodeWeight 14 30 : ℤ) * pairsWide 930 eigenCrossLitP14N30 +
          (gramNodeWeight 14 31 : ℤ) * pairsWide 930 eigenCrossLitP14N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP14N0.1, eigenCrossP14N1.1, eigenCrossP14N2.1,
    eigenCrossP14N3.1, eigenCrossP14N4.1, eigenCrossP14N5.1,
    eigenCrossP14N6.1, eigenCrossP14N7.1, eigenCrossP14N8.1,
    eigenCrossP14N9.1, eigenCrossP14N10.1, eigenCrossP14N11.1,
    eigenCrossP14N12.1, eigenCrossP14N13.1, eigenCrossP14N14.1,
    eigenCrossP14N15.1, eigenCrossP14N16.1, eigenCrossP14N17.1,
    eigenCrossP14N18.1, eigenCrossP14N19.1, eigenCrossP14N20.1,
    eigenCrossP14N21.1, eigenCrossP14N22.1, eigenCrossP14N23.1,
    eigenCrossP14N24.1, eigenCrossP14N25.1, eigenCrossP14N26.1,
    eigenCrossP14N27.1, eigenCrossP14N28.1, eigenCrossP14N29.1,
    eigenCrossP14N30.1, eigenCrossP14N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
