/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P1G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P1G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P1G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P1G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `1`

## Motivation

What do the `32` nodes of panel `1` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP1` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP1` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP1`, `inverseBallPanelP1` (one example): the literal is
  `inverseBallPanelSum 1` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P1G0.lean` and `P1G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `1` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP1 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 1 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP1N0, inverseBallFlagP1N1, inverseBallFlagP1N2,
    inverseBallFlagP1N3, inverseBallFlagP1N4, inverseBallFlagP1N5,
    inverseBallFlagP1N6, inverseBallFlagP1N7, inverseBallFlagP1N8,
    inverseBallFlagP1N9, inverseBallFlagP1N10, inverseBallFlagP1N11,
    inverseBallFlagP1N12, inverseBallFlagP1N13, inverseBallFlagP1N14,
    inverseBallFlagP1N15, inverseBallFlagP1N16, inverseBallFlagP1N17,
    inverseBallFlagP1N18, inverseBallFlagP1N19, inverseBallFlagP1N20,
    inverseBallFlagP1N21, inverseBallFlagP1N22, inverseBallFlagP1N23,
    inverseBallFlagP1N24, inverseBallFlagP1N25, inverseBallFlagP1N26,
    inverseBallFlagP1N27, inverseBallFlagP1N28, inverseBallFlagP1N29,
    inverseBallFlagP1N30, inverseBallFlagP1N31]

/-- At all `32` nodes of panel `1` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP1 : ∀ i < 32, inverseBallAbsOk 1 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP1N0).2, (inverseBallP1N1).2, (inverseBallP1N2).2,
    (inverseBallP1N3).2, (inverseBallP1N4).2, (inverseBallP1N5).2,
    (inverseBallP1N6).2, (inverseBallP1N7).2, (inverseBallP1N8).2,
    (inverseBallP1N9).2, (inverseBallP1N10).2, (inverseBallP1N11).2,
    (inverseBallP1N12).2, (inverseBallP1N13).2, (inverseBallP1N14).2,
    (inverseBallP1N15).2, (inverseBallP1N16).2, (inverseBallP1N17).2,
    (inverseBallP1N18).2, (inverseBallP1N19).2, (inverseBallP1N20).2,
    (inverseBallP1N21).2, (inverseBallP1N22).2, (inverseBallP1N23).2,
    (inverseBallP1N24).2, (inverseBallP1N25).2, (inverseBallP1N26).2,
    (inverseBallP1N27).2, (inverseBallP1N28).2, (inverseBallP1N29).2,
    (inverseBallP1N30).2, (inverseBallP1N31).2]

/-- The pair rows of the `32` nodes of panel `1` with the node weights, plus the bias. -/
def inverseBallPanelLitP1 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 1 0 : ℤ) * pairsWide 342 inverseBallLitP1N0 +
      (gramNodeWeight 1 1 : ℤ) * pairsWide 342 inverseBallLitP1N1 +
      (gramNodeWeight 1 2 : ℤ) * pairsWide 342 inverseBallLitP1N2 +
      (gramNodeWeight 1 3 : ℤ) * pairsWide 342 inverseBallLitP1N3 +
      (gramNodeWeight 1 4 : ℤ) * pairsWide 342 inverseBallLitP1N4 +
      (gramNodeWeight 1 5 : ℤ) * pairsWide 342 inverseBallLitP1N5 +
      (gramNodeWeight 1 6 : ℤ) * pairsWide 342 inverseBallLitP1N6 +
      (gramNodeWeight 1 7 : ℤ) * pairsWide 342 inverseBallLitP1N7 +
      (gramNodeWeight 1 8 : ℤ) * pairsWide 342 inverseBallLitP1N8 +
      (gramNodeWeight 1 9 : ℤ) * pairsWide 342 inverseBallLitP1N9 +
      (gramNodeWeight 1 10 : ℤ) * pairsWide 342 inverseBallLitP1N10 +
      (gramNodeWeight 1 11 : ℤ) * pairsWide 342 inverseBallLitP1N11 +
      (gramNodeWeight 1 12 : ℤ) * pairsWide 342 inverseBallLitP1N12 +
      (gramNodeWeight 1 13 : ℤ) * pairsWide 342 inverseBallLitP1N13 +
      (gramNodeWeight 1 14 : ℤ) * pairsWide 342 inverseBallLitP1N14 +
      (gramNodeWeight 1 15 : ℤ) * pairsWide 342 inverseBallLitP1N15 +
      (gramNodeWeight 1 16 : ℤ) * pairsWide 342 inverseBallLitP1N16 +
      (gramNodeWeight 1 17 : ℤ) * pairsWide 342 inverseBallLitP1N17 +
      (gramNodeWeight 1 18 : ℤ) * pairsWide 342 inverseBallLitP1N18 +
      (gramNodeWeight 1 19 : ℤ) * pairsWide 342 inverseBallLitP1N19 +
      (gramNodeWeight 1 20 : ℤ) * pairsWide 342 inverseBallLitP1N20 +
      (gramNodeWeight 1 21 : ℤ) * pairsWide 342 inverseBallLitP1N21 +
      (gramNodeWeight 1 22 : ℤ) * pairsWide 342 inverseBallLitP1N22 +
      (gramNodeWeight 1 23 : ℤ) * pairsWide 342 inverseBallLitP1N23 +
      (gramNodeWeight 1 24 : ℤ) * pairsWide 342 inverseBallLitP1N24 +
      (gramNodeWeight 1 25 : ℤ) * pairsWide 342 inverseBallLitP1N25 +
      (gramNodeWeight 1 26 : ℤ) * pairsWide 342 inverseBallLitP1N26 +
      (gramNodeWeight 1 27 : ℤ) * pairsWide 342 inverseBallLitP1N27 +
      (gramNodeWeight 1 28 : ℤ) * pairsWide 342 inverseBallLitP1N28 +
      (gramNodeWeight 1 29 : ℤ) * pairsWide 342 inverseBallLitP1N29 +
      (gramNodeWeight 1 30 : ℤ) * pairsWide 342 inverseBallLitP1N30 +
      (gramNodeWeight 1 31 : ℤ) * pairsWide 342 inverseBallLitP1N31 +
      zBias 256 342))

/-- The literal of panel `1` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP1 :
    (inverseBallPanelLitP1 : ℤ) = inverseBallPanelSum 1 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP1N0).1, (inverseBallP1N1).1, (inverseBallP1N2).1,
    (inverseBallP1N3).1, (inverseBallP1N4).1, (inverseBallP1N5).1,
    (inverseBallP1N6).1, (inverseBallP1N7).1, (inverseBallP1N8).1,
    (inverseBallP1N9).1, (inverseBallP1N10).1, (inverseBallP1N11).1,
    (inverseBallP1N12).1, (inverseBallP1N13).1, (inverseBallP1N14).1,
    (inverseBallP1N15).1, (inverseBallP1N16).1, (inverseBallP1N17).1,
    (inverseBallP1N18).1, (inverseBallP1N19).1, (inverseBallP1N20).1,
    (inverseBallP1N21).1, (inverseBallP1N22).1, (inverseBallP1N23).1,
    (inverseBallP1N24).1, (inverseBallP1N25).1, (inverseBallP1N26).1,
    (inverseBallP1N27).1, (inverseBallP1N28).1, (inverseBallP1N29).1,
    (inverseBallP1N30).1, (inverseBallP1N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
