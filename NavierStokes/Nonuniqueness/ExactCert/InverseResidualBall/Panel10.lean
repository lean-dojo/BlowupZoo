/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P10G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P10G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P10G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P10G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `10`

## Motivation

What do the `32` nodes of panel `10` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP10` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP10` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP10`, `inverseBallPanelP10` (one example): the literal is
  `inverseBallPanelSum 10` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P10G0.lean` and `P10G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `10` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP10 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 10 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP10N0, inverseBallFlagP10N1, inverseBallFlagP10N2,
    inverseBallFlagP10N3, inverseBallFlagP10N4, inverseBallFlagP10N5,
    inverseBallFlagP10N6, inverseBallFlagP10N7, inverseBallFlagP10N8,
    inverseBallFlagP10N9, inverseBallFlagP10N10, inverseBallFlagP10N11,
    inverseBallFlagP10N12, inverseBallFlagP10N13, inverseBallFlagP10N14,
    inverseBallFlagP10N15, inverseBallFlagP10N16, inverseBallFlagP10N17,
    inverseBallFlagP10N18, inverseBallFlagP10N19, inverseBallFlagP10N20,
    inverseBallFlagP10N21, inverseBallFlagP10N22, inverseBallFlagP10N23,
    inverseBallFlagP10N24, inverseBallFlagP10N25, inverseBallFlagP10N26,
    inverseBallFlagP10N27, inverseBallFlagP10N28, inverseBallFlagP10N29,
    inverseBallFlagP10N30, inverseBallFlagP10N31]

/-- At all `32` nodes of panel `10` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP10 : ∀ i < 32, inverseBallAbsOk 10 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP10N0).2, (inverseBallP10N1).2, (inverseBallP10N2).2,
    (inverseBallP10N3).2, (inverseBallP10N4).2, (inverseBallP10N5).2,
    (inverseBallP10N6).2, (inverseBallP10N7).2, (inverseBallP10N8).2,
    (inverseBallP10N9).2, (inverseBallP10N10).2, (inverseBallP10N11).2,
    (inverseBallP10N12).2, (inverseBallP10N13).2, (inverseBallP10N14).2,
    (inverseBallP10N15).2, (inverseBallP10N16).2, (inverseBallP10N17).2,
    (inverseBallP10N18).2, (inverseBallP10N19).2, (inverseBallP10N20).2,
    (inverseBallP10N21).2, (inverseBallP10N22).2, (inverseBallP10N23).2,
    (inverseBallP10N24).2, (inverseBallP10N25).2, (inverseBallP10N26).2,
    (inverseBallP10N27).2, (inverseBallP10N28).2, (inverseBallP10N29).2,
    (inverseBallP10N30).2, (inverseBallP10N31).2]

/-- The pair rows of the `32` nodes of panel `10` with the node weights, plus the bias. -/
def inverseBallPanelLitP10 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 10 0 : ℤ) * pairsWide 342 inverseBallLitP10N0 +
      (gramNodeWeight 10 1 : ℤ) * pairsWide 342 inverseBallLitP10N1 +
      (gramNodeWeight 10 2 : ℤ) * pairsWide 342 inverseBallLitP10N2 +
      (gramNodeWeight 10 3 : ℤ) * pairsWide 342 inverseBallLitP10N3 +
      (gramNodeWeight 10 4 : ℤ) * pairsWide 342 inverseBallLitP10N4 +
      (gramNodeWeight 10 5 : ℤ) * pairsWide 342 inverseBallLitP10N5 +
      (gramNodeWeight 10 6 : ℤ) * pairsWide 342 inverseBallLitP10N6 +
      (gramNodeWeight 10 7 : ℤ) * pairsWide 342 inverseBallLitP10N7 +
      (gramNodeWeight 10 8 : ℤ) * pairsWide 342 inverseBallLitP10N8 +
      (gramNodeWeight 10 9 : ℤ) * pairsWide 342 inverseBallLitP10N9 +
      (gramNodeWeight 10 10 : ℤ) * pairsWide 342 inverseBallLitP10N10 +
      (gramNodeWeight 10 11 : ℤ) * pairsWide 342 inverseBallLitP10N11 +
      (gramNodeWeight 10 12 : ℤ) * pairsWide 342 inverseBallLitP10N12 +
      (gramNodeWeight 10 13 : ℤ) * pairsWide 342 inverseBallLitP10N13 +
      (gramNodeWeight 10 14 : ℤ) * pairsWide 342 inverseBallLitP10N14 +
      (gramNodeWeight 10 15 : ℤ) * pairsWide 342 inverseBallLitP10N15 +
      (gramNodeWeight 10 16 : ℤ) * pairsWide 342 inverseBallLitP10N16 +
      (gramNodeWeight 10 17 : ℤ) * pairsWide 342 inverseBallLitP10N17 +
      (gramNodeWeight 10 18 : ℤ) * pairsWide 342 inverseBallLitP10N18 +
      (gramNodeWeight 10 19 : ℤ) * pairsWide 342 inverseBallLitP10N19 +
      (gramNodeWeight 10 20 : ℤ) * pairsWide 342 inverseBallLitP10N20 +
      (gramNodeWeight 10 21 : ℤ) * pairsWide 342 inverseBallLitP10N21 +
      (gramNodeWeight 10 22 : ℤ) * pairsWide 342 inverseBallLitP10N22 +
      (gramNodeWeight 10 23 : ℤ) * pairsWide 342 inverseBallLitP10N23 +
      (gramNodeWeight 10 24 : ℤ) * pairsWide 342 inverseBallLitP10N24 +
      (gramNodeWeight 10 25 : ℤ) * pairsWide 342 inverseBallLitP10N25 +
      (gramNodeWeight 10 26 : ℤ) * pairsWide 342 inverseBallLitP10N26 +
      (gramNodeWeight 10 27 : ℤ) * pairsWide 342 inverseBallLitP10N27 +
      (gramNodeWeight 10 28 : ℤ) * pairsWide 342 inverseBallLitP10N28 +
      (gramNodeWeight 10 29 : ℤ) * pairsWide 342 inverseBallLitP10N29 +
      (gramNodeWeight 10 30 : ℤ) * pairsWide 342 inverseBallLitP10N30 +
      (gramNodeWeight 10 31 : ℤ) * pairsWide 342 inverseBallLitP10N31 +
      zBias 256 342))

/-- The literal of panel `10` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP10 :
    (inverseBallPanelLitP10 : ℤ) = inverseBallPanelSum 10 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP10N0).1, (inverseBallP10N1).1, (inverseBallP10N2).1,
    (inverseBallP10N3).1, (inverseBallP10N4).1, (inverseBallP10N5).1,
    (inverseBallP10N6).1, (inverseBallP10N7).1, (inverseBallP10N8).1,
    (inverseBallP10N9).1, (inverseBallP10N10).1, (inverseBallP10N11).1,
    (inverseBallP10N12).1, (inverseBallP10N13).1, (inverseBallP10N14).1,
    (inverseBallP10N15).1, (inverseBallP10N16).1, (inverseBallP10N17).1,
    (inverseBallP10N18).1, (inverseBallP10N19).1, (inverseBallP10N20).1,
    (inverseBallP10N21).1, (inverseBallP10N22).1, (inverseBallP10N23).1,
    (inverseBallP10N24).1, (inverseBallP10N25).1, (inverseBallP10N26).1,
    (inverseBallP10N27).1, (inverseBallP10N28).1, (inverseBallP10N29).1,
    (inverseBallP10N30).1, (inverseBallP10N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
