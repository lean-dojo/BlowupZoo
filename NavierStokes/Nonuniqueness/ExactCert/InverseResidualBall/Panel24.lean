/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P24G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P24G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P24G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P24G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `24`

## Motivation

What do the `32` nodes of panel `24` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP24` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP24` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP24`, `inverseBallPanelP24` (one example): the literal is
  `inverseBallPanelSum 24` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P24G0.lean` and `P24G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `24` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP24 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 24 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP24N0, inverseBallFlagP24N1, inverseBallFlagP24N2,
    inverseBallFlagP24N3, inverseBallFlagP24N4, inverseBallFlagP24N5,
    inverseBallFlagP24N6, inverseBallFlagP24N7, inverseBallFlagP24N8,
    inverseBallFlagP24N9, inverseBallFlagP24N10, inverseBallFlagP24N11,
    inverseBallFlagP24N12, inverseBallFlagP24N13, inverseBallFlagP24N14,
    inverseBallFlagP24N15, inverseBallFlagP24N16, inverseBallFlagP24N17,
    inverseBallFlagP24N18, inverseBallFlagP24N19, inverseBallFlagP24N20,
    inverseBallFlagP24N21, inverseBallFlagP24N22, inverseBallFlagP24N23,
    inverseBallFlagP24N24, inverseBallFlagP24N25, inverseBallFlagP24N26,
    inverseBallFlagP24N27, inverseBallFlagP24N28, inverseBallFlagP24N29,
    inverseBallFlagP24N30, inverseBallFlagP24N31]

/-- At all `32` nodes of panel `24` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP24 : ∀ i < 32, inverseBallAbsOk 24 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP24N0).2, (inverseBallP24N1).2, (inverseBallP24N2).2,
    (inverseBallP24N3).2, (inverseBallP24N4).2, (inverseBallP24N5).2,
    (inverseBallP24N6).2, (inverseBallP24N7).2, (inverseBallP24N8).2,
    (inverseBallP24N9).2, (inverseBallP24N10).2, (inverseBallP24N11).2,
    (inverseBallP24N12).2, (inverseBallP24N13).2, (inverseBallP24N14).2,
    (inverseBallP24N15).2, (inverseBallP24N16).2, (inverseBallP24N17).2,
    (inverseBallP24N18).2, (inverseBallP24N19).2, (inverseBallP24N20).2,
    (inverseBallP24N21).2, (inverseBallP24N22).2, (inverseBallP24N23).2,
    (inverseBallP24N24).2, (inverseBallP24N25).2, (inverseBallP24N26).2,
    (inverseBallP24N27).2, (inverseBallP24N28).2, (inverseBallP24N29).2,
    (inverseBallP24N30).2, (inverseBallP24N31).2]

/-- The pair rows of the `32` nodes of panel `24` with the node weights, plus the bias. -/
def inverseBallPanelLitP24 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 24 0 : ℤ) * pairsWide 342 inverseBallLitP24N0 +
      (gramNodeWeight 24 1 : ℤ) * pairsWide 342 inverseBallLitP24N1 +
      (gramNodeWeight 24 2 : ℤ) * pairsWide 342 inverseBallLitP24N2 +
      (gramNodeWeight 24 3 : ℤ) * pairsWide 342 inverseBallLitP24N3 +
      (gramNodeWeight 24 4 : ℤ) * pairsWide 342 inverseBallLitP24N4 +
      (gramNodeWeight 24 5 : ℤ) * pairsWide 342 inverseBallLitP24N5 +
      (gramNodeWeight 24 6 : ℤ) * pairsWide 342 inverseBallLitP24N6 +
      (gramNodeWeight 24 7 : ℤ) * pairsWide 342 inverseBallLitP24N7 +
      (gramNodeWeight 24 8 : ℤ) * pairsWide 342 inverseBallLitP24N8 +
      (gramNodeWeight 24 9 : ℤ) * pairsWide 342 inverseBallLitP24N9 +
      (gramNodeWeight 24 10 : ℤ) * pairsWide 342 inverseBallLitP24N10 +
      (gramNodeWeight 24 11 : ℤ) * pairsWide 342 inverseBallLitP24N11 +
      (gramNodeWeight 24 12 : ℤ) * pairsWide 342 inverseBallLitP24N12 +
      (gramNodeWeight 24 13 : ℤ) * pairsWide 342 inverseBallLitP24N13 +
      (gramNodeWeight 24 14 : ℤ) * pairsWide 342 inverseBallLitP24N14 +
      (gramNodeWeight 24 15 : ℤ) * pairsWide 342 inverseBallLitP24N15 +
      (gramNodeWeight 24 16 : ℤ) * pairsWide 342 inverseBallLitP24N16 +
      (gramNodeWeight 24 17 : ℤ) * pairsWide 342 inverseBallLitP24N17 +
      (gramNodeWeight 24 18 : ℤ) * pairsWide 342 inverseBallLitP24N18 +
      (gramNodeWeight 24 19 : ℤ) * pairsWide 342 inverseBallLitP24N19 +
      (gramNodeWeight 24 20 : ℤ) * pairsWide 342 inverseBallLitP24N20 +
      (gramNodeWeight 24 21 : ℤ) * pairsWide 342 inverseBallLitP24N21 +
      (gramNodeWeight 24 22 : ℤ) * pairsWide 342 inverseBallLitP24N22 +
      (gramNodeWeight 24 23 : ℤ) * pairsWide 342 inverseBallLitP24N23 +
      (gramNodeWeight 24 24 : ℤ) * pairsWide 342 inverseBallLitP24N24 +
      (gramNodeWeight 24 25 : ℤ) * pairsWide 342 inverseBallLitP24N25 +
      (gramNodeWeight 24 26 : ℤ) * pairsWide 342 inverseBallLitP24N26 +
      (gramNodeWeight 24 27 : ℤ) * pairsWide 342 inverseBallLitP24N27 +
      (gramNodeWeight 24 28 : ℤ) * pairsWide 342 inverseBallLitP24N28 +
      (gramNodeWeight 24 29 : ℤ) * pairsWide 342 inverseBallLitP24N29 +
      (gramNodeWeight 24 30 : ℤ) * pairsWide 342 inverseBallLitP24N30 +
      (gramNodeWeight 24 31 : ℤ) * pairsWide 342 inverseBallLitP24N31 +
      zBias 256 342))

/-- The literal of panel `24` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP24 :
    (inverseBallPanelLitP24 : ℤ) = inverseBallPanelSum 24 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP24N0).1, (inverseBallP24N1).1, (inverseBallP24N2).1,
    (inverseBallP24N3).1, (inverseBallP24N4).1, (inverseBallP24N5).1,
    (inverseBallP24N6).1, (inverseBallP24N7).1, (inverseBallP24N8).1,
    (inverseBallP24N9).1, (inverseBallP24N10).1, (inverseBallP24N11).1,
    (inverseBallP24N12).1, (inverseBallP24N13).1, (inverseBallP24N14).1,
    (inverseBallP24N15).1, (inverseBallP24N16).1, (inverseBallP24N17).1,
    (inverseBallP24N18).1, (inverseBallP24N19).1, (inverseBallP24N20).1,
    (inverseBallP24N21).1, (inverseBallP24N22).1, (inverseBallP24N23).1,
    (inverseBallP24N24).1, (inverseBallP24N25).1, (inverseBallP24N26).1,
    (inverseBallP24N27).1, (inverseBallP24N28).1, (inverseBallP24N29).1,
    (inverseBallP24N30).1, (inverseBallP24N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
