/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P32G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P32G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P32G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P32G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `32`

## Motivation

What do the `32` nodes of panel `32` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP32` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP32` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP32`, `inverseBallPanelP32` (one example): the literal is
  `inverseBallPanelSum 32` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P32G0.lean` and `P32G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `32` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP32 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 32 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP32N0, inverseBallFlagP32N1, inverseBallFlagP32N2,
    inverseBallFlagP32N3, inverseBallFlagP32N4, inverseBallFlagP32N5,
    inverseBallFlagP32N6, inverseBallFlagP32N7, inverseBallFlagP32N8,
    inverseBallFlagP32N9, inverseBallFlagP32N10, inverseBallFlagP32N11,
    inverseBallFlagP32N12, inverseBallFlagP32N13, inverseBallFlagP32N14,
    inverseBallFlagP32N15, inverseBallFlagP32N16, inverseBallFlagP32N17,
    inverseBallFlagP32N18, inverseBallFlagP32N19, inverseBallFlagP32N20,
    inverseBallFlagP32N21, inverseBallFlagP32N22, inverseBallFlagP32N23,
    inverseBallFlagP32N24, inverseBallFlagP32N25, inverseBallFlagP32N26,
    inverseBallFlagP32N27, inverseBallFlagP32N28, inverseBallFlagP32N29,
    inverseBallFlagP32N30, inverseBallFlagP32N31]

/-- At all `32` nodes of panel `32` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP32 : ∀ i < 32, inverseBallAbsOk 32 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP32N0).2, (inverseBallP32N1).2, (inverseBallP32N2).2,
    (inverseBallP32N3).2, (inverseBallP32N4).2, (inverseBallP32N5).2,
    (inverseBallP32N6).2, (inverseBallP32N7).2, (inverseBallP32N8).2,
    (inverseBallP32N9).2, (inverseBallP32N10).2, (inverseBallP32N11).2,
    (inverseBallP32N12).2, (inverseBallP32N13).2, (inverseBallP32N14).2,
    (inverseBallP32N15).2, (inverseBallP32N16).2, (inverseBallP32N17).2,
    (inverseBallP32N18).2, (inverseBallP32N19).2, (inverseBallP32N20).2,
    (inverseBallP32N21).2, (inverseBallP32N22).2, (inverseBallP32N23).2,
    (inverseBallP32N24).2, (inverseBallP32N25).2, (inverseBallP32N26).2,
    (inverseBallP32N27).2, (inverseBallP32N28).2, (inverseBallP32N29).2,
    (inverseBallP32N30).2, (inverseBallP32N31).2]

/-- The pair rows of the `32` nodes of panel `32` with the node weights, plus the bias. -/
def inverseBallPanelLitP32 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 32 0 : ℤ) * pairsWide 342 inverseBallLitP32N0 +
      (gramNodeWeight 32 1 : ℤ) * pairsWide 342 inverseBallLitP32N1 +
      (gramNodeWeight 32 2 : ℤ) * pairsWide 342 inverseBallLitP32N2 +
      (gramNodeWeight 32 3 : ℤ) * pairsWide 342 inverseBallLitP32N3 +
      (gramNodeWeight 32 4 : ℤ) * pairsWide 342 inverseBallLitP32N4 +
      (gramNodeWeight 32 5 : ℤ) * pairsWide 342 inverseBallLitP32N5 +
      (gramNodeWeight 32 6 : ℤ) * pairsWide 342 inverseBallLitP32N6 +
      (gramNodeWeight 32 7 : ℤ) * pairsWide 342 inverseBallLitP32N7 +
      (gramNodeWeight 32 8 : ℤ) * pairsWide 342 inverseBallLitP32N8 +
      (gramNodeWeight 32 9 : ℤ) * pairsWide 342 inverseBallLitP32N9 +
      (gramNodeWeight 32 10 : ℤ) * pairsWide 342 inverseBallLitP32N10 +
      (gramNodeWeight 32 11 : ℤ) * pairsWide 342 inverseBallLitP32N11 +
      (gramNodeWeight 32 12 : ℤ) * pairsWide 342 inverseBallLitP32N12 +
      (gramNodeWeight 32 13 : ℤ) * pairsWide 342 inverseBallLitP32N13 +
      (gramNodeWeight 32 14 : ℤ) * pairsWide 342 inverseBallLitP32N14 +
      (gramNodeWeight 32 15 : ℤ) * pairsWide 342 inverseBallLitP32N15 +
      (gramNodeWeight 32 16 : ℤ) * pairsWide 342 inverseBallLitP32N16 +
      (gramNodeWeight 32 17 : ℤ) * pairsWide 342 inverseBallLitP32N17 +
      (gramNodeWeight 32 18 : ℤ) * pairsWide 342 inverseBallLitP32N18 +
      (gramNodeWeight 32 19 : ℤ) * pairsWide 342 inverseBallLitP32N19 +
      (gramNodeWeight 32 20 : ℤ) * pairsWide 342 inverseBallLitP32N20 +
      (gramNodeWeight 32 21 : ℤ) * pairsWide 342 inverseBallLitP32N21 +
      (gramNodeWeight 32 22 : ℤ) * pairsWide 342 inverseBallLitP32N22 +
      (gramNodeWeight 32 23 : ℤ) * pairsWide 342 inverseBallLitP32N23 +
      (gramNodeWeight 32 24 : ℤ) * pairsWide 342 inverseBallLitP32N24 +
      (gramNodeWeight 32 25 : ℤ) * pairsWide 342 inverseBallLitP32N25 +
      (gramNodeWeight 32 26 : ℤ) * pairsWide 342 inverseBallLitP32N26 +
      (gramNodeWeight 32 27 : ℤ) * pairsWide 342 inverseBallLitP32N27 +
      (gramNodeWeight 32 28 : ℤ) * pairsWide 342 inverseBallLitP32N28 +
      (gramNodeWeight 32 29 : ℤ) * pairsWide 342 inverseBallLitP32N29 +
      (gramNodeWeight 32 30 : ℤ) * pairsWide 342 inverseBallLitP32N30 +
      (gramNodeWeight 32 31 : ℤ) * pairsWide 342 inverseBallLitP32N31 +
      zBias 256 342))

/-- The literal of panel `32` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP32 :
    (inverseBallPanelLitP32 : ℤ) = inverseBallPanelSum 32 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP32N0).1, (inverseBallP32N1).1, (inverseBallP32N2).1,
    (inverseBallP32N3).1, (inverseBallP32N4).1, (inverseBallP32N5).1,
    (inverseBallP32N6).1, (inverseBallP32N7).1, (inverseBallP32N8).1,
    (inverseBallP32N9).1, (inverseBallP32N10).1, (inverseBallP32N11).1,
    (inverseBallP32N12).1, (inverseBallP32N13).1, (inverseBallP32N14).1,
    (inverseBallP32N15).1, (inverseBallP32N16).1, (inverseBallP32N17).1,
    (inverseBallP32N18).1, (inverseBallP32N19).1, (inverseBallP32N20).1,
    (inverseBallP32N21).1, (inverseBallP32N22).1, (inverseBallP32N23).1,
    (inverseBallP32N24).1, (inverseBallP32N25).1, (inverseBallP32N26).1,
    (inverseBallP32N27).1, (inverseBallP32N28).1, (inverseBallP32N29).1,
    (inverseBallP32N30).1, (inverseBallP32N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
