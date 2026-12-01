/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P18A
public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P18B
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P18A
public meta import NavierStokes.Nonuniqueness.ExactCert.OddCentres.P18B

/-!
# The kernel of the block of the eigenfunction on panel `18`

## Motivation

What do the `32` nodes of panel `18` of the radial rule add to the pairings of the fields `Q ψ̄_j`
with the stored eigenfunction `v_raw`, behind the `25` source coefficients `μ_j - ⟨Q ψ̄_j, v̄⟩` of
the bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

Every node has passed its guards and its table test. The pair rows of the nodes, widened to slots
of `256` bits and multiplied by the integer weights of the nodes, are added by compiled code, and
the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `eigenCrossFlagsP18`, `eigenCrossAbsP18` (one example): the flag of every node of the panel is
  `1`, and every table test passes.
* `eigenCrossPanelLitP18`, `eigenCrossPanelP18` (one example): the literal is
  `eigenCrossPanelSum 18` plus the bias.

## Relations

`eigenCrossPanelSum`, `eigenCrossOut`, `eigenCrossAbsOk`
(`Exact/OddFields/BallBlockPrograms.lean`), `sectorQPanelSum`
(`Exact/Forcing/SectorQPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the nodes of
`P18A.lean` and `P18B.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `18` the output of `eigenCrossOut` has `1` in its flag slot `930`:
the guards of the rows and the caps on the sums of absolute values pass. -/
theorem eigenCrossFlagsP18 :
    ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut 18 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [eigenCrossFlagP18N0, eigenCrossFlagP18N1, eigenCrossFlagP18N2,
    eigenCrossFlagP18N3, eigenCrossFlagP18N4, eigenCrossFlagP18N5,
    eigenCrossFlagP18N6, eigenCrossFlagP18N7, eigenCrossFlagP18N8,
    eigenCrossFlagP18N9, eigenCrossFlagP18N10, eigenCrossFlagP18N11,
    eigenCrossFlagP18N12, eigenCrossFlagP18N13, eigenCrossFlagP18N14,
    eigenCrossFlagP18N15, eigenCrossFlagP18N16, eigenCrossFlagP18N17,
    eigenCrossFlagP18N18, eigenCrossFlagP18N19, eigenCrossFlagP18N20,
    eigenCrossFlagP18N21, eigenCrossFlagP18N22, eigenCrossFlagP18N23,
    eigenCrossFlagP18N24, eigenCrossFlagP18N25, eigenCrossFlagP18N26,
    eigenCrossFlagP18N27, eigenCrossFlagP18N28, eigenCrossFlagP18N29,
    eigenCrossFlagP18N30, eigenCrossFlagP18N31]

/-- At all `32` nodes of panel `18` the sums of the coefficients of the table rows of the stored
eigenfunction pass their test. -/
theorem eigenCrossAbsP18 : ∀ i < 32, eigenCrossAbsOk 18 i = true := by
  intro i hi
  interval_cases i
  exacts [eigenCrossP18N0.2, eigenCrossP18N1.2, eigenCrossP18N2.2,
    eigenCrossP18N3.2, eigenCrossP18N4.2, eigenCrossP18N5.2,
    eigenCrossP18N6.2, eigenCrossP18N7.2, eigenCrossP18N8.2,
    eigenCrossP18N9.2, eigenCrossP18N10.2, eigenCrossP18N11.2,
    eigenCrossP18N12.2, eigenCrossP18N13.2, eigenCrossP18N14.2,
    eigenCrossP18N15.2, eigenCrossP18N16.2, eigenCrossP18N17.2,
    eigenCrossP18N18.2, eigenCrossP18N19.2, eigenCrossP18N20.2,
    eigenCrossP18N21.2, eigenCrossP18N22.2, eigenCrossP18N23.2,
    eigenCrossP18N24.2, eigenCrossP18N25.2, eigenCrossP18N26.2,
    eigenCrossP18N27.2, eigenCrossP18N28.2, eigenCrossP18N29.2,
    eigenCrossP18N30.2, eigenCrossP18N31.2]

/-- The pair rows of the `32` nodes of panel `18` of the block of the eigenfunction with the node
weights, plus the bias. -/
def eigenCrossPanelLitP18 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 18 0 : ℤ) * pairsWide 930 eigenCrossLitP18N0 +
      (gramNodeWeight 18 1 : ℤ) * pairsWide 930 eigenCrossLitP18N1 +
      (gramNodeWeight 18 2 : ℤ) * pairsWide 930 eigenCrossLitP18N2 +
      (gramNodeWeight 18 3 : ℤ) * pairsWide 930 eigenCrossLitP18N3 +
      (gramNodeWeight 18 4 : ℤ) * pairsWide 930 eigenCrossLitP18N4 +
      (gramNodeWeight 18 5 : ℤ) * pairsWide 930 eigenCrossLitP18N5 +
      (gramNodeWeight 18 6 : ℤ) * pairsWide 930 eigenCrossLitP18N6 +
      (gramNodeWeight 18 7 : ℤ) * pairsWide 930 eigenCrossLitP18N7 +
      (gramNodeWeight 18 8 : ℤ) * pairsWide 930 eigenCrossLitP18N8 +
      (gramNodeWeight 18 9 : ℤ) * pairsWide 930 eigenCrossLitP18N9 +
      (gramNodeWeight 18 10 : ℤ) * pairsWide 930 eigenCrossLitP18N10 +
      (gramNodeWeight 18 11 : ℤ) * pairsWide 930 eigenCrossLitP18N11 +
      (gramNodeWeight 18 12 : ℤ) * pairsWide 930 eigenCrossLitP18N12 +
      (gramNodeWeight 18 13 : ℤ) * pairsWide 930 eigenCrossLitP18N13 +
      (gramNodeWeight 18 14 : ℤ) * pairsWide 930 eigenCrossLitP18N14 +
      (gramNodeWeight 18 15 : ℤ) * pairsWide 930 eigenCrossLitP18N15 +
      (gramNodeWeight 18 16 : ℤ) * pairsWide 930 eigenCrossLitP18N16 +
      (gramNodeWeight 18 17 : ℤ) * pairsWide 930 eigenCrossLitP18N17 +
      (gramNodeWeight 18 18 : ℤ) * pairsWide 930 eigenCrossLitP18N18 +
      (gramNodeWeight 18 19 : ℤ) * pairsWide 930 eigenCrossLitP18N19 +
      (gramNodeWeight 18 20 : ℤ) * pairsWide 930 eigenCrossLitP18N20 +
      (gramNodeWeight 18 21 : ℤ) * pairsWide 930 eigenCrossLitP18N21 +
      (gramNodeWeight 18 22 : ℤ) * pairsWide 930 eigenCrossLitP18N22 +
      (gramNodeWeight 18 23 : ℤ) * pairsWide 930 eigenCrossLitP18N23 +
      (gramNodeWeight 18 24 : ℤ) * pairsWide 930 eigenCrossLitP18N24 +
      (gramNodeWeight 18 25 : ℤ) * pairsWide 930 eigenCrossLitP18N25 +
      (gramNodeWeight 18 26 : ℤ) * pairsWide 930 eigenCrossLitP18N26 +
      (gramNodeWeight 18 27 : ℤ) * pairsWide 930 eigenCrossLitP18N27 +
      (gramNodeWeight 18 28 : ℤ) * pairsWide 930 eigenCrossLitP18N28 +
      (gramNodeWeight 18 29 : ℤ) * pairsWide 930 eigenCrossLitP18N29 +
      (gramNodeWeight 18 30 : ℤ) * pairsWide 930 eigenCrossLitP18N30 +
      (gramNodeWeight 18 31 : ℤ) * pairsWide 930 eigenCrossLitP18N31 +
      zBias 256 930))

/-- The literal of panel `18` of the block of the eigenfunction is the sum of the `32` pair rows
of its nodes with the integer weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits,
plus `zBias 256 930`. -/
theorem eigenCrossPanelP18 :
    (eigenCrossPanelLitP18 : ℤ) = eigenCrossPanelSum 18 + zBias 256 930 := by
  have hlit : (eigenCrossPanelLitP18 : ℤ) =
      (gramNodeWeight 18 0 : ℤ) * pairsWide 930 eigenCrossLitP18N0 +
      (gramNodeWeight 18 1 : ℤ) * pairsWide 930 eigenCrossLitP18N1 +
      (gramNodeWeight 18 2 : ℤ) * pairsWide 930 eigenCrossLitP18N2 +
      (gramNodeWeight 18 3 : ℤ) * pairsWide 930 eigenCrossLitP18N3 +
      (gramNodeWeight 18 4 : ℤ) * pairsWide 930 eigenCrossLitP18N4 +
      (gramNodeWeight 18 5 : ℤ) * pairsWide 930 eigenCrossLitP18N5 +
      (gramNodeWeight 18 6 : ℤ) * pairsWide 930 eigenCrossLitP18N6 +
      (gramNodeWeight 18 7 : ℤ) * pairsWide 930 eigenCrossLitP18N7 +
      (gramNodeWeight 18 8 : ℤ) * pairsWide 930 eigenCrossLitP18N8 +
      (gramNodeWeight 18 9 : ℤ) * pairsWide 930 eigenCrossLitP18N9 +
      (gramNodeWeight 18 10 : ℤ) * pairsWide 930 eigenCrossLitP18N10 +
      (gramNodeWeight 18 11 : ℤ) * pairsWide 930 eigenCrossLitP18N11 +
      (gramNodeWeight 18 12 : ℤ) * pairsWide 930 eigenCrossLitP18N12 +
      (gramNodeWeight 18 13 : ℤ) * pairsWide 930 eigenCrossLitP18N13 +
      (gramNodeWeight 18 14 : ℤ) * pairsWide 930 eigenCrossLitP18N14 +
      (gramNodeWeight 18 15 : ℤ) * pairsWide 930 eigenCrossLitP18N15 +
      (gramNodeWeight 18 16 : ℤ) * pairsWide 930 eigenCrossLitP18N16 +
      (gramNodeWeight 18 17 : ℤ) * pairsWide 930 eigenCrossLitP18N17 +
      (gramNodeWeight 18 18 : ℤ) * pairsWide 930 eigenCrossLitP18N18 +
      (gramNodeWeight 18 19 : ℤ) * pairsWide 930 eigenCrossLitP18N19 +
      (gramNodeWeight 18 20 : ℤ) * pairsWide 930 eigenCrossLitP18N20 +
      (gramNodeWeight 18 21 : ℤ) * pairsWide 930 eigenCrossLitP18N21 +
      (gramNodeWeight 18 22 : ℤ) * pairsWide 930 eigenCrossLitP18N22 +
      (gramNodeWeight 18 23 : ℤ) * pairsWide 930 eigenCrossLitP18N23 +
      (gramNodeWeight 18 24 : ℤ) * pairsWide 930 eigenCrossLitP18N24 +
      (gramNodeWeight 18 25 : ℤ) * pairsWide 930 eigenCrossLitP18N25 +
      (gramNodeWeight 18 26 : ℤ) * pairsWide 930 eigenCrossLitP18N26 +
      (gramNodeWeight 18 27 : ℤ) * pairsWide 930 eigenCrossLitP18N27 +
      (gramNodeWeight 18 28 : ℤ) * pairsWide 930 eigenCrossLitP18N28 +
      (gramNodeWeight 18 29 : ℤ) * pairsWide 930 eigenCrossLitP18N29 +
      (gramNodeWeight 18 30 : ℤ) * pairsWide 930 eigenCrossLitP18N30 +
      (gramNodeWeight 18 31 : ℤ) * pairsWide 930 eigenCrossLitP18N31 +
      zBias 256 930 := by
    have key : decide ((eigenCrossPanelLitP18 : ℤ) =
          (gramNodeWeight 18 0 : ℤ) * pairsWide 930 eigenCrossLitP18N0 +
          (gramNodeWeight 18 1 : ℤ) * pairsWide 930 eigenCrossLitP18N1 +
          (gramNodeWeight 18 2 : ℤ) * pairsWide 930 eigenCrossLitP18N2 +
          (gramNodeWeight 18 3 : ℤ) * pairsWide 930 eigenCrossLitP18N3 +
          (gramNodeWeight 18 4 : ℤ) * pairsWide 930 eigenCrossLitP18N4 +
          (gramNodeWeight 18 5 : ℤ) * pairsWide 930 eigenCrossLitP18N5 +
          (gramNodeWeight 18 6 : ℤ) * pairsWide 930 eigenCrossLitP18N6 +
          (gramNodeWeight 18 7 : ℤ) * pairsWide 930 eigenCrossLitP18N7 +
          (gramNodeWeight 18 8 : ℤ) * pairsWide 930 eigenCrossLitP18N8 +
          (gramNodeWeight 18 9 : ℤ) * pairsWide 930 eigenCrossLitP18N9 +
          (gramNodeWeight 18 10 : ℤ) * pairsWide 930 eigenCrossLitP18N10 +
          (gramNodeWeight 18 11 : ℤ) * pairsWide 930 eigenCrossLitP18N11 +
          (gramNodeWeight 18 12 : ℤ) * pairsWide 930 eigenCrossLitP18N12 +
          (gramNodeWeight 18 13 : ℤ) * pairsWide 930 eigenCrossLitP18N13 +
          (gramNodeWeight 18 14 : ℤ) * pairsWide 930 eigenCrossLitP18N14 +
          (gramNodeWeight 18 15 : ℤ) * pairsWide 930 eigenCrossLitP18N15 +
          (gramNodeWeight 18 16 : ℤ) * pairsWide 930 eigenCrossLitP18N16 +
          (gramNodeWeight 18 17 : ℤ) * pairsWide 930 eigenCrossLitP18N17 +
          (gramNodeWeight 18 18 : ℤ) * pairsWide 930 eigenCrossLitP18N18 +
          (gramNodeWeight 18 19 : ℤ) * pairsWide 930 eigenCrossLitP18N19 +
          (gramNodeWeight 18 20 : ℤ) * pairsWide 930 eigenCrossLitP18N20 +
          (gramNodeWeight 18 21 : ℤ) * pairsWide 930 eigenCrossLitP18N21 +
          (gramNodeWeight 18 22 : ℤ) * pairsWide 930 eigenCrossLitP18N22 +
          (gramNodeWeight 18 23 : ℤ) * pairsWide 930 eigenCrossLitP18N23 +
          (gramNodeWeight 18 24 : ℤ) * pairsWide 930 eigenCrossLitP18N24 +
          (gramNodeWeight 18 25 : ℤ) * pairsWide 930 eigenCrossLitP18N25 +
          (gramNodeWeight 18 26 : ℤ) * pairsWide 930 eigenCrossLitP18N26 +
          (gramNodeWeight 18 27 : ℤ) * pairsWide 930 eigenCrossLitP18N27 +
          (gramNodeWeight 18 28 : ℤ) * pairsWide 930 eigenCrossLitP18N28 +
          (gramNodeWeight 18 29 : ℤ) * pairsWide 930 eigenCrossLitP18N29 +
          (gramNodeWeight 18 30 : ℤ) * pairsWide 930 eigenCrossLitP18N30 +
          (gramNodeWeight 18 31 : ℤ) * pairsWide 930 eigenCrossLitP18N31 +
          zBias 256 930) = true := by
      cega [fast]
    exact of_decide_eq_true key
  unfold eigenCrossPanelSum sectorQPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [eigenCrossP18N0.1, eigenCrossP18N1.1, eigenCrossP18N2.1,
    eigenCrossP18N3.1, eigenCrossP18N4.1, eigenCrossP18N5.1,
    eigenCrossP18N6.1, eigenCrossP18N7.1, eigenCrossP18N8.1,
    eigenCrossP18N9.1, eigenCrossP18N10.1, eigenCrossP18N11.1,
    eigenCrossP18N12.1, eigenCrossP18N13.1, eigenCrossP18N14.1,
    eigenCrossP18N15.1, eigenCrossP18N16.1, eigenCrossP18N17.1,
    eigenCrossP18N18.1, eigenCrossP18N19.1, eigenCrossP18N20.1,
    eigenCrossP18N21.1, eigenCrossP18N22.1, eigenCrossP18N23.1,
    eigenCrossP18N24.1, eigenCrossP18N25.1, eigenCrossP18N26.1,
    eigenCrossP18N27.1, eigenCrossP18N28.1, eigenCrossP18N29.1,
    eigenCrossP18N30.1, eigenCrossP18N31.1]
  linear_combination hlit

end NavierStokes.Nonuniqueness.Exact.November
