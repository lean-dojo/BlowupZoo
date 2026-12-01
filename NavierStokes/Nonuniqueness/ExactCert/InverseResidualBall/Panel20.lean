/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P20G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P20G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P20G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P20G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `20`

## Motivation

What do the `32` nodes of panel `20` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP20` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP20` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP20`, `inverseBallPanelP20` (one example): the literal is
  `inverseBallPanelSum 20` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P20G0.lean` and `P20G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `20` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP20 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 20 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP20N0, inverseBallFlagP20N1, inverseBallFlagP20N2,
    inverseBallFlagP20N3, inverseBallFlagP20N4, inverseBallFlagP20N5,
    inverseBallFlagP20N6, inverseBallFlagP20N7, inverseBallFlagP20N8,
    inverseBallFlagP20N9, inverseBallFlagP20N10, inverseBallFlagP20N11,
    inverseBallFlagP20N12, inverseBallFlagP20N13, inverseBallFlagP20N14,
    inverseBallFlagP20N15, inverseBallFlagP20N16, inverseBallFlagP20N17,
    inverseBallFlagP20N18, inverseBallFlagP20N19, inverseBallFlagP20N20,
    inverseBallFlagP20N21, inverseBallFlagP20N22, inverseBallFlagP20N23,
    inverseBallFlagP20N24, inverseBallFlagP20N25, inverseBallFlagP20N26,
    inverseBallFlagP20N27, inverseBallFlagP20N28, inverseBallFlagP20N29,
    inverseBallFlagP20N30, inverseBallFlagP20N31]

/-- At all `32` nodes of panel `20` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP20 : ∀ i < 32, inverseBallAbsOk 20 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP20N0).2, (inverseBallP20N1).2, (inverseBallP20N2).2,
    (inverseBallP20N3).2, (inverseBallP20N4).2, (inverseBallP20N5).2,
    (inverseBallP20N6).2, (inverseBallP20N7).2, (inverseBallP20N8).2,
    (inverseBallP20N9).2, (inverseBallP20N10).2, (inverseBallP20N11).2,
    (inverseBallP20N12).2, (inverseBallP20N13).2, (inverseBallP20N14).2,
    (inverseBallP20N15).2, (inverseBallP20N16).2, (inverseBallP20N17).2,
    (inverseBallP20N18).2, (inverseBallP20N19).2, (inverseBallP20N20).2,
    (inverseBallP20N21).2, (inverseBallP20N22).2, (inverseBallP20N23).2,
    (inverseBallP20N24).2, (inverseBallP20N25).2, (inverseBallP20N26).2,
    (inverseBallP20N27).2, (inverseBallP20N28).2, (inverseBallP20N29).2,
    (inverseBallP20N30).2, (inverseBallP20N31).2]

/-- The pair rows of the `32` nodes of panel `20` with the node weights, plus the bias. -/
def inverseBallPanelLitP20 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 20 0 : ℤ) * pairsWide 342 inverseBallLitP20N0 +
      (gramNodeWeight 20 1 : ℤ) * pairsWide 342 inverseBallLitP20N1 +
      (gramNodeWeight 20 2 : ℤ) * pairsWide 342 inverseBallLitP20N2 +
      (gramNodeWeight 20 3 : ℤ) * pairsWide 342 inverseBallLitP20N3 +
      (gramNodeWeight 20 4 : ℤ) * pairsWide 342 inverseBallLitP20N4 +
      (gramNodeWeight 20 5 : ℤ) * pairsWide 342 inverseBallLitP20N5 +
      (gramNodeWeight 20 6 : ℤ) * pairsWide 342 inverseBallLitP20N6 +
      (gramNodeWeight 20 7 : ℤ) * pairsWide 342 inverseBallLitP20N7 +
      (gramNodeWeight 20 8 : ℤ) * pairsWide 342 inverseBallLitP20N8 +
      (gramNodeWeight 20 9 : ℤ) * pairsWide 342 inverseBallLitP20N9 +
      (gramNodeWeight 20 10 : ℤ) * pairsWide 342 inverseBallLitP20N10 +
      (gramNodeWeight 20 11 : ℤ) * pairsWide 342 inverseBallLitP20N11 +
      (gramNodeWeight 20 12 : ℤ) * pairsWide 342 inverseBallLitP20N12 +
      (gramNodeWeight 20 13 : ℤ) * pairsWide 342 inverseBallLitP20N13 +
      (gramNodeWeight 20 14 : ℤ) * pairsWide 342 inverseBallLitP20N14 +
      (gramNodeWeight 20 15 : ℤ) * pairsWide 342 inverseBallLitP20N15 +
      (gramNodeWeight 20 16 : ℤ) * pairsWide 342 inverseBallLitP20N16 +
      (gramNodeWeight 20 17 : ℤ) * pairsWide 342 inverseBallLitP20N17 +
      (gramNodeWeight 20 18 : ℤ) * pairsWide 342 inverseBallLitP20N18 +
      (gramNodeWeight 20 19 : ℤ) * pairsWide 342 inverseBallLitP20N19 +
      (gramNodeWeight 20 20 : ℤ) * pairsWide 342 inverseBallLitP20N20 +
      (gramNodeWeight 20 21 : ℤ) * pairsWide 342 inverseBallLitP20N21 +
      (gramNodeWeight 20 22 : ℤ) * pairsWide 342 inverseBallLitP20N22 +
      (gramNodeWeight 20 23 : ℤ) * pairsWide 342 inverseBallLitP20N23 +
      (gramNodeWeight 20 24 : ℤ) * pairsWide 342 inverseBallLitP20N24 +
      (gramNodeWeight 20 25 : ℤ) * pairsWide 342 inverseBallLitP20N25 +
      (gramNodeWeight 20 26 : ℤ) * pairsWide 342 inverseBallLitP20N26 +
      (gramNodeWeight 20 27 : ℤ) * pairsWide 342 inverseBallLitP20N27 +
      (gramNodeWeight 20 28 : ℤ) * pairsWide 342 inverseBallLitP20N28 +
      (gramNodeWeight 20 29 : ℤ) * pairsWide 342 inverseBallLitP20N29 +
      (gramNodeWeight 20 30 : ℤ) * pairsWide 342 inverseBallLitP20N30 +
      (gramNodeWeight 20 31 : ℤ) * pairsWide 342 inverseBallLitP20N31 +
      zBias 256 342))

/-- The literal of panel `20` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP20 :
    (inverseBallPanelLitP20 : ℤ) = inverseBallPanelSum 20 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP20N0).1, (inverseBallP20N1).1, (inverseBallP20N2).1,
    (inverseBallP20N3).1, (inverseBallP20N4).1, (inverseBallP20N5).1,
    (inverseBallP20N6).1, (inverseBallP20N7).1, (inverseBallP20N8).1,
    (inverseBallP20N9).1, (inverseBallP20N10).1, (inverseBallP20N11).1,
    (inverseBallP20N12).1, (inverseBallP20N13).1, (inverseBallP20N14).1,
    (inverseBallP20N15).1, (inverseBallP20N16).1, (inverseBallP20N17).1,
    (inverseBallP20N18).1, (inverseBallP20N19).1, (inverseBallP20N20).1,
    (inverseBallP20N21).1, (inverseBallP20N22).1, (inverseBallP20N23).1,
    (inverseBallP20N24).1, (inverseBallP20N25).1, (inverseBallP20N26).1,
    (inverseBallP20N27).1, (inverseBallP20N28).1, (inverseBallP20N29).1,
    (inverseBallP20N30).1, (inverseBallP20N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
