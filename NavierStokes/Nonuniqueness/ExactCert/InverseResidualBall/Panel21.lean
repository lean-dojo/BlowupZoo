/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P21G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P21G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P21G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P21G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `21`

## Motivation

What do the `32` nodes of panel `21` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP21` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP21` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP21`, `inverseBallPanelP21` (one example): the literal is
  `inverseBallPanelSum 21` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P21G0.lean` and `P21G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `21` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP21 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 21 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP21N0, inverseBallFlagP21N1, inverseBallFlagP21N2,
    inverseBallFlagP21N3, inverseBallFlagP21N4, inverseBallFlagP21N5,
    inverseBallFlagP21N6, inverseBallFlagP21N7, inverseBallFlagP21N8,
    inverseBallFlagP21N9, inverseBallFlagP21N10, inverseBallFlagP21N11,
    inverseBallFlagP21N12, inverseBallFlagP21N13, inverseBallFlagP21N14,
    inverseBallFlagP21N15, inverseBallFlagP21N16, inverseBallFlagP21N17,
    inverseBallFlagP21N18, inverseBallFlagP21N19, inverseBallFlagP21N20,
    inverseBallFlagP21N21, inverseBallFlagP21N22, inverseBallFlagP21N23,
    inverseBallFlagP21N24, inverseBallFlagP21N25, inverseBallFlagP21N26,
    inverseBallFlagP21N27, inverseBallFlagP21N28, inverseBallFlagP21N29,
    inverseBallFlagP21N30, inverseBallFlagP21N31]

/-- At all `32` nodes of panel `21` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP21 : ∀ i < 32, inverseBallAbsOk 21 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP21N0).2, (inverseBallP21N1).2, (inverseBallP21N2).2,
    (inverseBallP21N3).2, (inverseBallP21N4).2, (inverseBallP21N5).2,
    (inverseBallP21N6).2, (inverseBallP21N7).2, (inverseBallP21N8).2,
    (inverseBallP21N9).2, (inverseBallP21N10).2, (inverseBallP21N11).2,
    (inverseBallP21N12).2, (inverseBallP21N13).2, (inverseBallP21N14).2,
    (inverseBallP21N15).2, (inverseBallP21N16).2, (inverseBallP21N17).2,
    (inverseBallP21N18).2, (inverseBallP21N19).2, (inverseBallP21N20).2,
    (inverseBallP21N21).2, (inverseBallP21N22).2, (inverseBallP21N23).2,
    (inverseBallP21N24).2, (inverseBallP21N25).2, (inverseBallP21N26).2,
    (inverseBallP21N27).2, (inverseBallP21N28).2, (inverseBallP21N29).2,
    (inverseBallP21N30).2, (inverseBallP21N31).2]

/-- The pair rows of the `32` nodes of panel `21` with the node weights, plus the bias. -/
def inverseBallPanelLitP21 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 21 0 : ℤ) * pairsWide 342 inverseBallLitP21N0 +
      (gramNodeWeight 21 1 : ℤ) * pairsWide 342 inverseBallLitP21N1 +
      (gramNodeWeight 21 2 : ℤ) * pairsWide 342 inverseBallLitP21N2 +
      (gramNodeWeight 21 3 : ℤ) * pairsWide 342 inverseBallLitP21N3 +
      (gramNodeWeight 21 4 : ℤ) * pairsWide 342 inverseBallLitP21N4 +
      (gramNodeWeight 21 5 : ℤ) * pairsWide 342 inverseBallLitP21N5 +
      (gramNodeWeight 21 6 : ℤ) * pairsWide 342 inverseBallLitP21N6 +
      (gramNodeWeight 21 7 : ℤ) * pairsWide 342 inverseBallLitP21N7 +
      (gramNodeWeight 21 8 : ℤ) * pairsWide 342 inverseBallLitP21N8 +
      (gramNodeWeight 21 9 : ℤ) * pairsWide 342 inverseBallLitP21N9 +
      (gramNodeWeight 21 10 : ℤ) * pairsWide 342 inverseBallLitP21N10 +
      (gramNodeWeight 21 11 : ℤ) * pairsWide 342 inverseBallLitP21N11 +
      (gramNodeWeight 21 12 : ℤ) * pairsWide 342 inverseBallLitP21N12 +
      (gramNodeWeight 21 13 : ℤ) * pairsWide 342 inverseBallLitP21N13 +
      (gramNodeWeight 21 14 : ℤ) * pairsWide 342 inverseBallLitP21N14 +
      (gramNodeWeight 21 15 : ℤ) * pairsWide 342 inverseBallLitP21N15 +
      (gramNodeWeight 21 16 : ℤ) * pairsWide 342 inverseBallLitP21N16 +
      (gramNodeWeight 21 17 : ℤ) * pairsWide 342 inverseBallLitP21N17 +
      (gramNodeWeight 21 18 : ℤ) * pairsWide 342 inverseBallLitP21N18 +
      (gramNodeWeight 21 19 : ℤ) * pairsWide 342 inverseBallLitP21N19 +
      (gramNodeWeight 21 20 : ℤ) * pairsWide 342 inverseBallLitP21N20 +
      (gramNodeWeight 21 21 : ℤ) * pairsWide 342 inverseBallLitP21N21 +
      (gramNodeWeight 21 22 : ℤ) * pairsWide 342 inverseBallLitP21N22 +
      (gramNodeWeight 21 23 : ℤ) * pairsWide 342 inverseBallLitP21N23 +
      (gramNodeWeight 21 24 : ℤ) * pairsWide 342 inverseBallLitP21N24 +
      (gramNodeWeight 21 25 : ℤ) * pairsWide 342 inverseBallLitP21N25 +
      (gramNodeWeight 21 26 : ℤ) * pairsWide 342 inverseBallLitP21N26 +
      (gramNodeWeight 21 27 : ℤ) * pairsWide 342 inverseBallLitP21N27 +
      (gramNodeWeight 21 28 : ℤ) * pairsWide 342 inverseBallLitP21N28 +
      (gramNodeWeight 21 29 : ℤ) * pairsWide 342 inverseBallLitP21N29 +
      (gramNodeWeight 21 30 : ℤ) * pairsWide 342 inverseBallLitP21N30 +
      (gramNodeWeight 21 31 : ℤ) * pairsWide 342 inverseBallLitP21N31 +
      zBias 256 342))

/-- The literal of panel `21` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP21 :
    (inverseBallPanelLitP21 : ℤ) = inverseBallPanelSum 21 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP21N0).1, (inverseBallP21N1).1, (inverseBallP21N2).1,
    (inverseBallP21N3).1, (inverseBallP21N4).1, (inverseBallP21N5).1,
    (inverseBallP21N6).1, (inverseBallP21N7).1, (inverseBallP21N8).1,
    (inverseBallP21N9).1, (inverseBallP21N10).1, (inverseBallP21N11).1,
    (inverseBallP21N12).1, (inverseBallP21N13).1, (inverseBallP21N14).1,
    (inverseBallP21N15).1, (inverseBallP21N16).1, (inverseBallP21N17).1,
    (inverseBallP21N18).1, (inverseBallP21N19).1, (inverseBallP21N20).1,
    (inverseBallP21N21).1, (inverseBallP21N22).1, (inverseBallP21N23).1,
    (inverseBallP21N24).1, (inverseBallP21N25).1, (inverseBallP21N26).1,
    (inverseBallP21N27).1, (inverseBallP21N28).1, (inverseBallP21N29).1,
    (inverseBallP21N30).1, (inverseBallP21N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
