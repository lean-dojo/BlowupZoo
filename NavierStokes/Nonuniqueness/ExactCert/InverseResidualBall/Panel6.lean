/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P6G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P6G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P6G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P6G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `6`

## Motivation

What do the `32` nodes of panel `6` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP6` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP6` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP6`, `inverseBallPanelP6` (one example): the literal is
  `inverseBallPanelSum 6` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P6G0.lean` and `P6G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `6` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP6 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 6 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP6N0, inverseBallFlagP6N1, inverseBallFlagP6N2,
    inverseBallFlagP6N3, inverseBallFlagP6N4, inverseBallFlagP6N5,
    inverseBallFlagP6N6, inverseBallFlagP6N7, inverseBallFlagP6N8,
    inverseBallFlagP6N9, inverseBallFlagP6N10, inverseBallFlagP6N11,
    inverseBallFlagP6N12, inverseBallFlagP6N13, inverseBallFlagP6N14,
    inverseBallFlagP6N15, inverseBallFlagP6N16, inverseBallFlagP6N17,
    inverseBallFlagP6N18, inverseBallFlagP6N19, inverseBallFlagP6N20,
    inverseBallFlagP6N21, inverseBallFlagP6N22, inverseBallFlagP6N23,
    inverseBallFlagP6N24, inverseBallFlagP6N25, inverseBallFlagP6N26,
    inverseBallFlagP6N27, inverseBallFlagP6N28, inverseBallFlagP6N29,
    inverseBallFlagP6N30, inverseBallFlagP6N31]

/-- At all `32` nodes of panel `6` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP6 : ∀ i < 32, inverseBallAbsOk 6 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP6N0).2, (inverseBallP6N1).2, (inverseBallP6N2).2,
    (inverseBallP6N3).2, (inverseBallP6N4).2, (inverseBallP6N5).2,
    (inverseBallP6N6).2, (inverseBallP6N7).2, (inverseBallP6N8).2,
    (inverseBallP6N9).2, (inverseBallP6N10).2, (inverseBallP6N11).2,
    (inverseBallP6N12).2, (inverseBallP6N13).2, (inverseBallP6N14).2,
    (inverseBallP6N15).2, (inverseBallP6N16).2, (inverseBallP6N17).2,
    (inverseBallP6N18).2, (inverseBallP6N19).2, (inverseBallP6N20).2,
    (inverseBallP6N21).2, (inverseBallP6N22).2, (inverseBallP6N23).2,
    (inverseBallP6N24).2, (inverseBallP6N25).2, (inverseBallP6N26).2,
    (inverseBallP6N27).2, (inverseBallP6N28).2, (inverseBallP6N29).2,
    (inverseBallP6N30).2, (inverseBallP6N31).2]

/-- The pair rows of the `32` nodes of panel `6` with the node weights, plus the bias. -/
def inverseBallPanelLitP6 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 6 0 : ℤ) * pairsWide 342 inverseBallLitP6N0 +
      (gramNodeWeight 6 1 : ℤ) * pairsWide 342 inverseBallLitP6N1 +
      (gramNodeWeight 6 2 : ℤ) * pairsWide 342 inverseBallLitP6N2 +
      (gramNodeWeight 6 3 : ℤ) * pairsWide 342 inverseBallLitP6N3 +
      (gramNodeWeight 6 4 : ℤ) * pairsWide 342 inverseBallLitP6N4 +
      (gramNodeWeight 6 5 : ℤ) * pairsWide 342 inverseBallLitP6N5 +
      (gramNodeWeight 6 6 : ℤ) * pairsWide 342 inverseBallLitP6N6 +
      (gramNodeWeight 6 7 : ℤ) * pairsWide 342 inverseBallLitP6N7 +
      (gramNodeWeight 6 8 : ℤ) * pairsWide 342 inverseBallLitP6N8 +
      (gramNodeWeight 6 9 : ℤ) * pairsWide 342 inverseBallLitP6N9 +
      (gramNodeWeight 6 10 : ℤ) * pairsWide 342 inverseBallLitP6N10 +
      (gramNodeWeight 6 11 : ℤ) * pairsWide 342 inverseBallLitP6N11 +
      (gramNodeWeight 6 12 : ℤ) * pairsWide 342 inverseBallLitP6N12 +
      (gramNodeWeight 6 13 : ℤ) * pairsWide 342 inverseBallLitP6N13 +
      (gramNodeWeight 6 14 : ℤ) * pairsWide 342 inverseBallLitP6N14 +
      (gramNodeWeight 6 15 : ℤ) * pairsWide 342 inverseBallLitP6N15 +
      (gramNodeWeight 6 16 : ℤ) * pairsWide 342 inverseBallLitP6N16 +
      (gramNodeWeight 6 17 : ℤ) * pairsWide 342 inverseBallLitP6N17 +
      (gramNodeWeight 6 18 : ℤ) * pairsWide 342 inverseBallLitP6N18 +
      (gramNodeWeight 6 19 : ℤ) * pairsWide 342 inverseBallLitP6N19 +
      (gramNodeWeight 6 20 : ℤ) * pairsWide 342 inverseBallLitP6N20 +
      (gramNodeWeight 6 21 : ℤ) * pairsWide 342 inverseBallLitP6N21 +
      (gramNodeWeight 6 22 : ℤ) * pairsWide 342 inverseBallLitP6N22 +
      (gramNodeWeight 6 23 : ℤ) * pairsWide 342 inverseBallLitP6N23 +
      (gramNodeWeight 6 24 : ℤ) * pairsWide 342 inverseBallLitP6N24 +
      (gramNodeWeight 6 25 : ℤ) * pairsWide 342 inverseBallLitP6N25 +
      (gramNodeWeight 6 26 : ℤ) * pairsWide 342 inverseBallLitP6N26 +
      (gramNodeWeight 6 27 : ℤ) * pairsWide 342 inverseBallLitP6N27 +
      (gramNodeWeight 6 28 : ℤ) * pairsWide 342 inverseBallLitP6N28 +
      (gramNodeWeight 6 29 : ℤ) * pairsWide 342 inverseBallLitP6N29 +
      (gramNodeWeight 6 30 : ℤ) * pairsWide 342 inverseBallLitP6N30 +
      (gramNodeWeight 6 31 : ℤ) * pairsWide 342 inverseBallLitP6N31 +
      zBias 256 342))

/-- The literal of panel `6` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP6 :
    (inverseBallPanelLitP6 : ℤ) = inverseBallPanelSum 6 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP6N0).1, (inverseBallP6N1).1, (inverseBallP6N2).1,
    (inverseBallP6N3).1, (inverseBallP6N4).1, (inverseBallP6N5).1,
    (inverseBallP6N6).1, (inverseBallP6N7).1, (inverseBallP6N8).1,
    (inverseBallP6N9).1, (inverseBallP6N10).1, (inverseBallP6N11).1,
    (inverseBallP6N12).1, (inverseBallP6N13).1, (inverseBallP6N14).1,
    (inverseBallP6N15).1, (inverseBallP6N16).1, (inverseBallP6N17).1,
    (inverseBallP6N18).1, (inverseBallP6N19).1, (inverseBallP6N20).1,
    (inverseBallP6N21).1, (inverseBallP6N22).1, (inverseBallP6N23).1,
    (inverseBallP6N24).1, (inverseBallP6N25).1, (inverseBallP6N26).1,
    (inverseBallP6N27).1, (inverseBallP6N28).1, (inverseBallP6N29).1,
    (inverseBallP6N30).1, (inverseBallP6N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
