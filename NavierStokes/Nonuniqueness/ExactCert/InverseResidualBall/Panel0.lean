/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P0G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P0G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P0G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P0G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `0`

## Motivation

What do the `32` nodes of panel `0` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP0` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP0` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP0`, `inverseBallPanelP0` (one example): the literal is
  `inverseBallPanelSum 0` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P0G0.lean` and `P0G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `0` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP0 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 0 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP0N0, inverseBallFlagP0N1, inverseBallFlagP0N2,
    inverseBallFlagP0N3, inverseBallFlagP0N4, inverseBallFlagP0N5,
    inverseBallFlagP0N6, inverseBallFlagP0N7, inverseBallFlagP0N8,
    inverseBallFlagP0N9, inverseBallFlagP0N10, inverseBallFlagP0N11,
    inverseBallFlagP0N12, inverseBallFlagP0N13, inverseBallFlagP0N14,
    inverseBallFlagP0N15, inverseBallFlagP0N16, inverseBallFlagP0N17,
    inverseBallFlagP0N18, inverseBallFlagP0N19, inverseBallFlagP0N20,
    inverseBallFlagP0N21, inverseBallFlagP0N22, inverseBallFlagP0N23,
    inverseBallFlagP0N24, inverseBallFlagP0N25, inverseBallFlagP0N26,
    inverseBallFlagP0N27, inverseBallFlagP0N28, inverseBallFlagP0N29,
    inverseBallFlagP0N30, inverseBallFlagP0N31]

/-- At all `32` nodes of panel `0` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP0 : ∀ i < 32, inverseBallAbsOk 0 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP0N0).2, (inverseBallP0N1).2, (inverseBallP0N2).2,
    (inverseBallP0N3).2, (inverseBallP0N4).2, (inverseBallP0N5).2,
    (inverseBallP0N6).2, (inverseBallP0N7).2, (inverseBallP0N8).2,
    (inverseBallP0N9).2, (inverseBallP0N10).2, (inverseBallP0N11).2,
    (inverseBallP0N12).2, (inverseBallP0N13).2, (inverseBallP0N14).2,
    (inverseBallP0N15).2, (inverseBallP0N16).2, (inverseBallP0N17).2,
    (inverseBallP0N18).2, (inverseBallP0N19).2, (inverseBallP0N20).2,
    (inverseBallP0N21).2, (inverseBallP0N22).2, (inverseBallP0N23).2,
    (inverseBallP0N24).2, (inverseBallP0N25).2, (inverseBallP0N26).2,
    (inverseBallP0N27).2, (inverseBallP0N28).2, (inverseBallP0N29).2,
    (inverseBallP0N30).2, (inverseBallP0N31).2]

/-- The pair rows of the `32` nodes of panel `0` with the node weights, plus the bias. -/
def inverseBallPanelLitP0 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 0 0 : ℤ) * pairsWide 342 inverseBallLitP0N0 +
      (gramNodeWeight 0 1 : ℤ) * pairsWide 342 inverseBallLitP0N1 +
      (gramNodeWeight 0 2 : ℤ) * pairsWide 342 inverseBallLitP0N2 +
      (gramNodeWeight 0 3 : ℤ) * pairsWide 342 inverseBallLitP0N3 +
      (gramNodeWeight 0 4 : ℤ) * pairsWide 342 inverseBallLitP0N4 +
      (gramNodeWeight 0 5 : ℤ) * pairsWide 342 inverseBallLitP0N5 +
      (gramNodeWeight 0 6 : ℤ) * pairsWide 342 inverseBallLitP0N6 +
      (gramNodeWeight 0 7 : ℤ) * pairsWide 342 inverseBallLitP0N7 +
      (gramNodeWeight 0 8 : ℤ) * pairsWide 342 inverseBallLitP0N8 +
      (gramNodeWeight 0 9 : ℤ) * pairsWide 342 inverseBallLitP0N9 +
      (gramNodeWeight 0 10 : ℤ) * pairsWide 342 inverseBallLitP0N10 +
      (gramNodeWeight 0 11 : ℤ) * pairsWide 342 inverseBallLitP0N11 +
      (gramNodeWeight 0 12 : ℤ) * pairsWide 342 inverseBallLitP0N12 +
      (gramNodeWeight 0 13 : ℤ) * pairsWide 342 inverseBallLitP0N13 +
      (gramNodeWeight 0 14 : ℤ) * pairsWide 342 inverseBallLitP0N14 +
      (gramNodeWeight 0 15 : ℤ) * pairsWide 342 inverseBallLitP0N15 +
      (gramNodeWeight 0 16 : ℤ) * pairsWide 342 inverseBallLitP0N16 +
      (gramNodeWeight 0 17 : ℤ) * pairsWide 342 inverseBallLitP0N17 +
      (gramNodeWeight 0 18 : ℤ) * pairsWide 342 inverseBallLitP0N18 +
      (gramNodeWeight 0 19 : ℤ) * pairsWide 342 inverseBallLitP0N19 +
      (gramNodeWeight 0 20 : ℤ) * pairsWide 342 inverseBallLitP0N20 +
      (gramNodeWeight 0 21 : ℤ) * pairsWide 342 inverseBallLitP0N21 +
      (gramNodeWeight 0 22 : ℤ) * pairsWide 342 inverseBallLitP0N22 +
      (gramNodeWeight 0 23 : ℤ) * pairsWide 342 inverseBallLitP0N23 +
      (gramNodeWeight 0 24 : ℤ) * pairsWide 342 inverseBallLitP0N24 +
      (gramNodeWeight 0 25 : ℤ) * pairsWide 342 inverseBallLitP0N25 +
      (gramNodeWeight 0 26 : ℤ) * pairsWide 342 inverseBallLitP0N26 +
      (gramNodeWeight 0 27 : ℤ) * pairsWide 342 inverseBallLitP0N27 +
      (gramNodeWeight 0 28 : ℤ) * pairsWide 342 inverseBallLitP0N28 +
      (gramNodeWeight 0 29 : ℤ) * pairsWide 342 inverseBallLitP0N29 +
      (gramNodeWeight 0 30 : ℤ) * pairsWide 342 inverseBallLitP0N30 +
      (gramNodeWeight 0 31 : ℤ) * pairsWide 342 inverseBallLitP0N31 +
      zBias 256 342))

/-- The literal of panel `0` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP0 :
    (inverseBallPanelLitP0 : ℤ) = inverseBallPanelSum 0 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP0N0).1, (inverseBallP0N1).1, (inverseBallP0N2).1,
    (inverseBallP0N3).1, (inverseBallP0N4).1, (inverseBallP0N5).1,
    (inverseBallP0N6).1, (inverseBallP0N7).1, (inverseBallP0N8).1,
    (inverseBallP0N9).1, (inverseBallP0N10).1, (inverseBallP0N11).1,
    (inverseBallP0N12).1, (inverseBallP0N13).1, (inverseBallP0N14).1,
    (inverseBallP0N15).1, (inverseBallP0N16).1, (inverseBallP0N17).1,
    (inverseBallP0N18).1, (inverseBallP0N19).1, (inverseBallP0N20).1,
    (inverseBallP0N21).1, (inverseBallP0N22).1, (inverseBallP0N23).1,
    (inverseBallP0N24).1, (inverseBallP0N25).1, (inverseBallP0N26).1,
    (inverseBallP0N27).1, (inverseBallP0N28).1, (inverseBallP0N29).1,
    (inverseBallP0N30).1, (inverseBallP0N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
