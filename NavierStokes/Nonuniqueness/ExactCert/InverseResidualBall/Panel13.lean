/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P13G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P13G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P13G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P13G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `13`

## Motivation

What do the `32` nodes of panel `13` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP13` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP13` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP13`, `inverseBallPanelP13` (one example): the literal is
  `inverseBallPanelSum 13` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P13G0.lean` and `P13G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `13` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP13 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 13 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP13N0, inverseBallFlagP13N1, inverseBallFlagP13N2,
    inverseBallFlagP13N3, inverseBallFlagP13N4, inverseBallFlagP13N5,
    inverseBallFlagP13N6, inverseBallFlagP13N7, inverseBallFlagP13N8,
    inverseBallFlagP13N9, inverseBallFlagP13N10, inverseBallFlagP13N11,
    inverseBallFlagP13N12, inverseBallFlagP13N13, inverseBallFlagP13N14,
    inverseBallFlagP13N15, inverseBallFlagP13N16, inverseBallFlagP13N17,
    inverseBallFlagP13N18, inverseBallFlagP13N19, inverseBallFlagP13N20,
    inverseBallFlagP13N21, inverseBallFlagP13N22, inverseBallFlagP13N23,
    inverseBallFlagP13N24, inverseBallFlagP13N25, inverseBallFlagP13N26,
    inverseBallFlagP13N27, inverseBallFlagP13N28, inverseBallFlagP13N29,
    inverseBallFlagP13N30, inverseBallFlagP13N31]

/-- At all `32` nodes of panel `13` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP13 : ∀ i < 32, inverseBallAbsOk 13 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP13N0).2, (inverseBallP13N1).2, (inverseBallP13N2).2,
    (inverseBallP13N3).2, (inverseBallP13N4).2, (inverseBallP13N5).2,
    (inverseBallP13N6).2, (inverseBallP13N7).2, (inverseBallP13N8).2,
    (inverseBallP13N9).2, (inverseBallP13N10).2, (inverseBallP13N11).2,
    (inverseBallP13N12).2, (inverseBallP13N13).2, (inverseBallP13N14).2,
    (inverseBallP13N15).2, (inverseBallP13N16).2, (inverseBallP13N17).2,
    (inverseBallP13N18).2, (inverseBallP13N19).2, (inverseBallP13N20).2,
    (inverseBallP13N21).2, (inverseBallP13N22).2, (inverseBallP13N23).2,
    (inverseBallP13N24).2, (inverseBallP13N25).2, (inverseBallP13N26).2,
    (inverseBallP13N27).2, (inverseBallP13N28).2, (inverseBallP13N29).2,
    (inverseBallP13N30).2, (inverseBallP13N31).2]

/-- The pair rows of the `32` nodes of panel `13` with the node weights, plus the bias. -/
def inverseBallPanelLitP13 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 13 0 : ℤ) * pairsWide 342 inverseBallLitP13N0 +
      (gramNodeWeight 13 1 : ℤ) * pairsWide 342 inverseBallLitP13N1 +
      (gramNodeWeight 13 2 : ℤ) * pairsWide 342 inverseBallLitP13N2 +
      (gramNodeWeight 13 3 : ℤ) * pairsWide 342 inverseBallLitP13N3 +
      (gramNodeWeight 13 4 : ℤ) * pairsWide 342 inverseBallLitP13N4 +
      (gramNodeWeight 13 5 : ℤ) * pairsWide 342 inverseBallLitP13N5 +
      (gramNodeWeight 13 6 : ℤ) * pairsWide 342 inverseBallLitP13N6 +
      (gramNodeWeight 13 7 : ℤ) * pairsWide 342 inverseBallLitP13N7 +
      (gramNodeWeight 13 8 : ℤ) * pairsWide 342 inverseBallLitP13N8 +
      (gramNodeWeight 13 9 : ℤ) * pairsWide 342 inverseBallLitP13N9 +
      (gramNodeWeight 13 10 : ℤ) * pairsWide 342 inverseBallLitP13N10 +
      (gramNodeWeight 13 11 : ℤ) * pairsWide 342 inverseBallLitP13N11 +
      (gramNodeWeight 13 12 : ℤ) * pairsWide 342 inverseBallLitP13N12 +
      (gramNodeWeight 13 13 : ℤ) * pairsWide 342 inverseBallLitP13N13 +
      (gramNodeWeight 13 14 : ℤ) * pairsWide 342 inverseBallLitP13N14 +
      (gramNodeWeight 13 15 : ℤ) * pairsWide 342 inverseBallLitP13N15 +
      (gramNodeWeight 13 16 : ℤ) * pairsWide 342 inverseBallLitP13N16 +
      (gramNodeWeight 13 17 : ℤ) * pairsWide 342 inverseBallLitP13N17 +
      (gramNodeWeight 13 18 : ℤ) * pairsWide 342 inverseBallLitP13N18 +
      (gramNodeWeight 13 19 : ℤ) * pairsWide 342 inverseBallLitP13N19 +
      (gramNodeWeight 13 20 : ℤ) * pairsWide 342 inverseBallLitP13N20 +
      (gramNodeWeight 13 21 : ℤ) * pairsWide 342 inverseBallLitP13N21 +
      (gramNodeWeight 13 22 : ℤ) * pairsWide 342 inverseBallLitP13N22 +
      (gramNodeWeight 13 23 : ℤ) * pairsWide 342 inverseBallLitP13N23 +
      (gramNodeWeight 13 24 : ℤ) * pairsWide 342 inverseBallLitP13N24 +
      (gramNodeWeight 13 25 : ℤ) * pairsWide 342 inverseBallLitP13N25 +
      (gramNodeWeight 13 26 : ℤ) * pairsWide 342 inverseBallLitP13N26 +
      (gramNodeWeight 13 27 : ℤ) * pairsWide 342 inverseBallLitP13N27 +
      (gramNodeWeight 13 28 : ℤ) * pairsWide 342 inverseBallLitP13N28 +
      (gramNodeWeight 13 29 : ℤ) * pairsWide 342 inverseBallLitP13N29 +
      (gramNodeWeight 13 30 : ℤ) * pairsWide 342 inverseBallLitP13N30 +
      (gramNodeWeight 13 31 : ℤ) * pairsWide 342 inverseBallLitP13N31 +
      zBias 256 342))

/-- The literal of panel `13` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP13 :
    (inverseBallPanelLitP13 : ℤ) = inverseBallPanelSum 13 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP13N0).1, (inverseBallP13N1).1, (inverseBallP13N2).1,
    (inverseBallP13N3).1, (inverseBallP13N4).1, (inverseBallP13N5).1,
    (inverseBallP13N6).1, (inverseBallP13N7).1, (inverseBallP13N8).1,
    (inverseBallP13N9).1, (inverseBallP13N10).1, (inverseBallP13N11).1,
    (inverseBallP13N12).1, (inverseBallP13N13).1, (inverseBallP13N14).1,
    (inverseBallP13N15).1, (inverseBallP13N16).1, (inverseBallP13N17).1,
    (inverseBallP13N18).1, (inverseBallP13N19).1, (inverseBallP13N20).1,
    (inverseBallP13N21).1, (inverseBallP13N22).1, (inverseBallP13N23).1,
    (inverseBallP13N24).1, (inverseBallP13N25).1, (inverseBallP13N26).1,
    (inverseBallP13N27).1, (inverseBallP13N28).1, (inverseBallP13N29).1,
    (inverseBallP13N30).1, (inverseBallP13N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
