/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P8G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P8G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P8G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P8G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `8`

## Motivation

What do the `32` nodes of panel `8` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP8` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP8` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP8`, `inverseBallPanelP8` (one example): the literal is
  `inverseBallPanelSum 8` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P8G0.lean` and `P8G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `8` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP8 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 8 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP8N0, inverseBallFlagP8N1, inverseBallFlagP8N2,
    inverseBallFlagP8N3, inverseBallFlagP8N4, inverseBallFlagP8N5,
    inverseBallFlagP8N6, inverseBallFlagP8N7, inverseBallFlagP8N8,
    inverseBallFlagP8N9, inverseBallFlagP8N10, inverseBallFlagP8N11,
    inverseBallFlagP8N12, inverseBallFlagP8N13, inverseBallFlagP8N14,
    inverseBallFlagP8N15, inverseBallFlagP8N16, inverseBallFlagP8N17,
    inverseBallFlagP8N18, inverseBallFlagP8N19, inverseBallFlagP8N20,
    inverseBallFlagP8N21, inverseBallFlagP8N22, inverseBallFlagP8N23,
    inverseBallFlagP8N24, inverseBallFlagP8N25, inverseBallFlagP8N26,
    inverseBallFlagP8N27, inverseBallFlagP8N28, inverseBallFlagP8N29,
    inverseBallFlagP8N30, inverseBallFlagP8N31]

/-- At all `32` nodes of panel `8` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP8 : ∀ i < 32, inverseBallAbsOk 8 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP8N0).2, (inverseBallP8N1).2, (inverseBallP8N2).2,
    (inverseBallP8N3).2, (inverseBallP8N4).2, (inverseBallP8N5).2,
    (inverseBallP8N6).2, (inverseBallP8N7).2, (inverseBallP8N8).2,
    (inverseBallP8N9).2, (inverseBallP8N10).2, (inverseBallP8N11).2,
    (inverseBallP8N12).2, (inverseBallP8N13).2, (inverseBallP8N14).2,
    (inverseBallP8N15).2, (inverseBallP8N16).2, (inverseBallP8N17).2,
    (inverseBallP8N18).2, (inverseBallP8N19).2, (inverseBallP8N20).2,
    (inverseBallP8N21).2, (inverseBallP8N22).2, (inverseBallP8N23).2,
    (inverseBallP8N24).2, (inverseBallP8N25).2, (inverseBallP8N26).2,
    (inverseBallP8N27).2, (inverseBallP8N28).2, (inverseBallP8N29).2,
    (inverseBallP8N30).2, (inverseBallP8N31).2]

/-- The pair rows of the `32` nodes of panel `8` with the node weights, plus the bias. -/
def inverseBallPanelLitP8 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 8 0 : ℤ) * pairsWide 342 inverseBallLitP8N0 +
      (gramNodeWeight 8 1 : ℤ) * pairsWide 342 inverseBallLitP8N1 +
      (gramNodeWeight 8 2 : ℤ) * pairsWide 342 inverseBallLitP8N2 +
      (gramNodeWeight 8 3 : ℤ) * pairsWide 342 inverseBallLitP8N3 +
      (gramNodeWeight 8 4 : ℤ) * pairsWide 342 inverseBallLitP8N4 +
      (gramNodeWeight 8 5 : ℤ) * pairsWide 342 inverseBallLitP8N5 +
      (gramNodeWeight 8 6 : ℤ) * pairsWide 342 inverseBallLitP8N6 +
      (gramNodeWeight 8 7 : ℤ) * pairsWide 342 inverseBallLitP8N7 +
      (gramNodeWeight 8 8 : ℤ) * pairsWide 342 inverseBallLitP8N8 +
      (gramNodeWeight 8 9 : ℤ) * pairsWide 342 inverseBallLitP8N9 +
      (gramNodeWeight 8 10 : ℤ) * pairsWide 342 inverseBallLitP8N10 +
      (gramNodeWeight 8 11 : ℤ) * pairsWide 342 inverseBallLitP8N11 +
      (gramNodeWeight 8 12 : ℤ) * pairsWide 342 inverseBallLitP8N12 +
      (gramNodeWeight 8 13 : ℤ) * pairsWide 342 inverseBallLitP8N13 +
      (gramNodeWeight 8 14 : ℤ) * pairsWide 342 inverseBallLitP8N14 +
      (gramNodeWeight 8 15 : ℤ) * pairsWide 342 inverseBallLitP8N15 +
      (gramNodeWeight 8 16 : ℤ) * pairsWide 342 inverseBallLitP8N16 +
      (gramNodeWeight 8 17 : ℤ) * pairsWide 342 inverseBallLitP8N17 +
      (gramNodeWeight 8 18 : ℤ) * pairsWide 342 inverseBallLitP8N18 +
      (gramNodeWeight 8 19 : ℤ) * pairsWide 342 inverseBallLitP8N19 +
      (gramNodeWeight 8 20 : ℤ) * pairsWide 342 inverseBallLitP8N20 +
      (gramNodeWeight 8 21 : ℤ) * pairsWide 342 inverseBallLitP8N21 +
      (gramNodeWeight 8 22 : ℤ) * pairsWide 342 inverseBallLitP8N22 +
      (gramNodeWeight 8 23 : ℤ) * pairsWide 342 inverseBallLitP8N23 +
      (gramNodeWeight 8 24 : ℤ) * pairsWide 342 inverseBallLitP8N24 +
      (gramNodeWeight 8 25 : ℤ) * pairsWide 342 inverseBallLitP8N25 +
      (gramNodeWeight 8 26 : ℤ) * pairsWide 342 inverseBallLitP8N26 +
      (gramNodeWeight 8 27 : ℤ) * pairsWide 342 inverseBallLitP8N27 +
      (gramNodeWeight 8 28 : ℤ) * pairsWide 342 inverseBallLitP8N28 +
      (gramNodeWeight 8 29 : ℤ) * pairsWide 342 inverseBallLitP8N29 +
      (gramNodeWeight 8 30 : ℤ) * pairsWide 342 inverseBallLitP8N30 +
      (gramNodeWeight 8 31 : ℤ) * pairsWide 342 inverseBallLitP8N31 +
      zBias 256 342))

/-- The literal of panel `8` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP8 :
    (inverseBallPanelLitP8 : ℤ) = inverseBallPanelSum 8 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP8N0).1, (inverseBallP8N1).1, (inverseBallP8N2).1,
    (inverseBallP8N3).1, (inverseBallP8N4).1, (inverseBallP8N5).1,
    (inverseBallP8N6).1, (inverseBallP8N7).1, (inverseBallP8N8).1,
    (inverseBallP8N9).1, (inverseBallP8N10).1, (inverseBallP8N11).1,
    (inverseBallP8N12).1, (inverseBallP8N13).1, (inverseBallP8N14).1,
    (inverseBallP8N15).1, (inverseBallP8N16).1, (inverseBallP8N17).1,
    (inverseBallP8N18).1, (inverseBallP8N19).1, (inverseBallP8N20).1,
    (inverseBallP8N21).1, (inverseBallP8N22).1, (inverseBallP8N23).1,
    (inverseBallP8N24).1, (inverseBallP8N25).1, (inverseBallP8N26).1,
    (inverseBallP8N27).1, (inverseBallP8N28).1, (inverseBallP8N29).1,
    (inverseBallP8N30).1, (inverseBallP8N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
