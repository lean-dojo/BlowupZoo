/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P30G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P30G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P30G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P30G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `30`

## Motivation

What do the `32` nodes of panel `30` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP30` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP30` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP30`, `inverseBallPanelP30` (one example): the literal is
  `inverseBallPanelSum 30` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P30G0.lean` and `P30G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `30` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP30 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 30 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP30N0, inverseBallFlagP30N1, inverseBallFlagP30N2,
    inverseBallFlagP30N3, inverseBallFlagP30N4, inverseBallFlagP30N5,
    inverseBallFlagP30N6, inverseBallFlagP30N7, inverseBallFlagP30N8,
    inverseBallFlagP30N9, inverseBallFlagP30N10, inverseBallFlagP30N11,
    inverseBallFlagP30N12, inverseBallFlagP30N13, inverseBallFlagP30N14,
    inverseBallFlagP30N15, inverseBallFlagP30N16, inverseBallFlagP30N17,
    inverseBallFlagP30N18, inverseBallFlagP30N19, inverseBallFlagP30N20,
    inverseBallFlagP30N21, inverseBallFlagP30N22, inverseBallFlagP30N23,
    inverseBallFlagP30N24, inverseBallFlagP30N25, inverseBallFlagP30N26,
    inverseBallFlagP30N27, inverseBallFlagP30N28, inverseBallFlagP30N29,
    inverseBallFlagP30N30, inverseBallFlagP30N31]

/-- At all `32` nodes of panel `30` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP30 : ∀ i < 32, inverseBallAbsOk 30 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP30N0).2, (inverseBallP30N1).2, (inverseBallP30N2).2,
    (inverseBallP30N3).2, (inverseBallP30N4).2, (inverseBallP30N5).2,
    (inverseBallP30N6).2, (inverseBallP30N7).2, (inverseBallP30N8).2,
    (inverseBallP30N9).2, (inverseBallP30N10).2, (inverseBallP30N11).2,
    (inverseBallP30N12).2, (inverseBallP30N13).2, (inverseBallP30N14).2,
    (inverseBallP30N15).2, (inverseBallP30N16).2, (inverseBallP30N17).2,
    (inverseBallP30N18).2, (inverseBallP30N19).2, (inverseBallP30N20).2,
    (inverseBallP30N21).2, (inverseBallP30N22).2, (inverseBallP30N23).2,
    (inverseBallP30N24).2, (inverseBallP30N25).2, (inverseBallP30N26).2,
    (inverseBallP30N27).2, (inverseBallP30N28).2, (inverseBallP30N29).2,
    (inverseBallP30N30).2, (inverseBallP30N31).2]

/-- The pair rows of the `32` nodes of panel `30` with the node weights, plus the bias. -/
def inverseBallPanelLitP30 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 30 0 : ℤ) * pairsWide 342 inverseBallLitP30N0 +
      (gramNodeWeight 30 1 : ℤ) * pairsWide 342 inverseBallLitP30N1 +
      (gramNodeWeight 30 2 : ℤ) * pairsWide 342 inverseBallLitP30N2 +
      (gramNodeWeight 30 3 : ℤ) * pairsWide 342 inverseBallLitP30N3 +
      (gramNodeWeight 30 4 : ℤ) * pairsWide 342 inverseBallLitP30N4 +
      (gramNodeWeight 30 5 : ℤ) * pairsWide 342 inverseBallLitP30N5 +
      (gramNodeWeight 30 6 : ℤ) * pairsWide 342 inverseBallLitP30N6 +
      (gramNodeWeight 30 7 : ℤ) * pairsWide 342 inverseBallLitP30N7 +
      (gramNodeWeight 30 8 : ℤ) * pairsWide 342 inverseBallLitP30N8 +
      (gramNodeWeight 30 9 : ℤ) * pairsWide 342 inverseBallLitP30N9 +
      (gramNodeWeight 30 10 : ℤ) * pairsWide 342 inverseBallLitP30N10 +
      (gramNodeWeight 30 11 : ℤ) * pairsWide 342 inverseBallLitP30N11 +
      (gramNodeWeight 30 12 : ℤ) * pairsWide 342 inverseBallLitP30N12 +
      (gramNodeWeight 30 13 : ℤ) * pairsWide 342 inverseBallLitP30N13 +
      (gramNodeWeight 30 14 : ℤ) * pairsWide 342 inverseBallLitP30N14 +
      (gramNodeWeight 30 15 : ℤ) * pairsWide 342 inverseBallLitP30N15 +
      (gramNodeWeight 30 16 : ℤ) * pairsWide 342 inverseBallLitP30N16 +
      (gramNodeWeight 30 17 : ℤ) * pairsWide 342 inverseBallLitP30N17 +
      (gramNodeWeight 30 18 : ℤ) * pairsWide 342 inverseBallLitP30N18 +
      (gramNodeWeight 30 19 : ℤ) * pairsWide 342 inverseBallLitP30N19 +
      (gramNodeWeight 30 20 : ℤ) * pairsWide 342 inverseBallLitP30N20 +
      (gramNodeWeight 30 21 : ℤ) * pairsWide 342 inverseBallLitP30N21 +
      (gramNodeWeight 30 22 : ℤ) * pairsWide 342 inverseBallLitP30N22 +
      (gramNodeWeight 30 23 : ℤ) * pairsWide 342 inverseBallLitP30N23 +
      (gramNodeWeight 30 24 : ℤ) * pairsWide 342 inverseBallLitP30N24 +
      (gramNodeWeight 30 25 : ℤ) * pairsWide 342 inverseBallLitP30N25 +
      (gramNodeWeight 30 26 : ℤ) * pairsWide 342 inverseBallLitP30N26 +
      (gramNodeWeight 30 27 : ℤ) * pairsWide 342 inverseBallLitP30N27 +
      (gramNodeWeight 30 28 : ℤ) * pairsWide 342 inverseBallLitP30N28 +
      (gramNodeWeight 30 29 : ℤ) * pairsWide 342 inverseBallLitP30N29 +
      (gramNodeWeight 30 30 : ℤ) * pairsWide 342 inverseBallLitP30N30 +
      (gramNodeWeight 30 31 : ℤ) * pairsWide 342 inverseBallLitP30N31 +
      zBias 256 342))

/-- The literal of panel `30` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP30 :
    (inverseBallPanelLitP30 : ℤ) = inverseBallPanelSum 30 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP30N0).1, (inverseBallP30N1).1, (inverseBallP30N2).1,
    (inverseBallP30N3).1, (inverseBallP30N4).1, (inverseBallP30N5).1,
    (inverseBallP30N6).1, (inverseBallP30N7).1, (inverseBallP30N8).1,
    (inverseBallP30N9).1, (inverseBallP30N10).1, (inverseBallP30N11).1,
    (inverseBallP30N12).1, (inverseBallP30N13).1, (inverseBallP30N14).1,
    (inverseBallP30N15).1, (inverseBallP30N16).1, (inverseBallP30N17).1,
    (inverseBallP30N18).1, (inverseBallP30N19).1, (inverseBallP30N20).1,
    (inverseBallP30N21).1, (inverseBallP30N22).1, (inverseBallP30N23).1,
    (inverseBallP30N24).1, (inverseBallP30N25).1, (inverseBallP30N26).1,
    (inverseBallP30N27).1, (inverseBallP30N28).1, (inverseBallP30N29).1,
    (inverseBallP30N30).1, (inverseBallP30N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
