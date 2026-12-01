/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P27G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P27G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P27G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P27G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `27`

## Motivation

What do the `32` nodes of panel `27` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP27` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP27` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP27`, `inverseBallPanelP27` (one example): the literal is
  `inverseBallPanelSum 27` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P27G0.lean` and `P27G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `27` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP27 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 27 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP27N0, inverseBallFlagP27N1, inverseBallFlagP27N2,
    inverseBallFlagP27N3, inverseBallFlagP27N4, inverseBallFlagP27N5,
    inverseBallFlagP27N6, inverseBallFlagP27N7, inverseBallFlagP27N8,
    inverseBallFlagP27N9, inverseBallFlagP27N10, inverseBallFlagP27N11,
    inverseBallFlagP27N12, inverseBallFlagP27N13, inverseBallFlagP27N14,
    inverseBallFlagP27N15, inverseBallFlagP27N16, inverseBallFlagP27N17,
    inverseBallFlagP27N18, inverseBallFlagP27N19, inverseBallFlagP27N20,
    inverseBallFlagP27N21, inverseBallFlagP27N22, inverseBallFlagP27N23,
    inverseBallFlagP27N24, inverseBallFlagP27N25, inverseBallFlagP27N26,
    inverseBallFlagP27N27, inverseBallFlagP27N28, inverseBallFlagP27N29,
    inverseBallFlagP27N30, inverseBallFlagP27N31]

/-- At all `32` nodes of panel `27` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP27 : ∀ i < 32, inverseBallAbsOk 27 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP27N0).2, (inverseBallP27N1).2, (inverseBallP27N2).2,
    (inverseBallP27N3).2, (inverseBallP27N4).2, (inverseBallP27N5).2,
    (inverseBallP27N6).2, (inverseBallP27N7).2, (inverseBallP27N8).2,
    (inverseBallP27N9).2, (inverseBallP27N10).2, (inverseBallP27N11).2,
    (inverseBallP27N12).2, (inverseBallP27N13).2, (inverseBallP27N14).2,
    (inverseBallP27N15).2, (inverseBallP27N16).2, (inverseBallP27N17).2,
    (inverseBallP27N18).2, (inverseBallP27N19).2, (inverseBallP27N20).2,
    (inverseBallP27N21).2, (inverseBallP27N22).2, (inverseBallP27N23).2,
    (inverseBallP27N24).2, (inverseBallP27N25).2, (inverseBallP27N26).2,
    (inverseBallP27N27).2, (inverseBallP27N28).2, (inverseBallP27N29).2,
    (inverseBallP27N30).2, (inverseBallP27N31).2]

/-- The pair rows of the `32` nodes of panel `27` with the node weights, plus the bias. -/
def inverseBallPanelLitP27 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 27 0 : ℤ) * pairsWide 342 inverseBallLitP27N0 +
      (gramNodeWeight 27 1 : ℤ) * pairsWide 342 inverseBallLitP27N1 +
      (gramNodeWeight 27 2 : ℤ) * pairsWide 342 inverseBallLitP27N2 +
      (gramNodeWeight 27 3 : ℤ) * pairsWide 342 inverseBallLitP27N3 +
      (gramNodeWeight 27 4 : ℤ) * pairsWide 342 inverseBallLitP27N4 +
      (gramNodeWeight 27 5 : ℤ) * pairsWide 342 inverseBallLitP27N5 +
      (gramNodeWeight 27 6 : ℤ) * pairsWide 342 inverseBallLitP27N6 +
      (gramNodeWeight 27 7 : ℤ) * pairsWide 342 inverseBallLitP27N7 +
      (gramNodeWeight 27 8 : ℤ) * pairsWide 342 inverseBallLitP27N8 +
      (gramNodeWeight 27 9 : ℤ) * pairsWide 342 inverseBallLitP27N9 +
      (gramNodeWeight 27 10 : ℤ) * pairsWide 342 inverseBallLitP27N10 +
      (gramNodeWeight 27 11 : ℤ) * pairsWide 342 inverseBallLitP27N11 +
      (gramNodeWeight 27 12 : ℤ) * pairsWide 342 inverseBallLitP27N12 +
      (gramNodeWeight 27 13 : ℤ) * pairsWide 342 inverseBallLitP27N13 +
      (gramNodeWeight 27 14 : ℤ) * pairsWide 342 inverseBallLitP27N14 +
      (gramNodeWeight 27 15 : ℤ) * pairsWide 342 inverseBallLitP27N15 +
      (gramNodeWeight 27 16 : ℤ) * pairsWide 342 inverseBallLitP27N16 +
      (gramNodeWeight 27 17 : ℤ) * pairsWide 342 inverseBallLitP27N17 +
      (gramNodeWeight 27 18 : ℤ) * pairsWide 342 inverseBallLitP27N18 +
      (gramNodeWeight 27 19 : ℤ) * pairsWide 342 inverseBallLitP27N19 +
      (gramNodeWeight 27 20 : ℤ) * pairsWide 342 inverseBallLitP27N20 +
      (gramNodeWeight 27 21 : ℤ) * pairsWide 342 inverseBallLitP27N21 +
      (gramNodeWeight 27 22 : ℤ) * pairsWide 342 inverseBallLitP27N22 +
      (gramNodeWeight 27 23 : ℤ) * pairsWide 342 inverseBallLitP27N23 +
      (gramNodeWeight 27 24 : ℤ) * pairsWide 342 inverseBallLitP27N24 +
      (gramNodeWeight 27 25 : ℤ) * pairsWide 342 inverseBallLitP27N25 +
      (gramNodeWeight 27 26 : ℤ) * pairsWide 342 inverseBallLitP27N26 +
      (gramNodeWeight 27 27 : ℤ) * pairsWide 342 inverseBallLitP27N27 +
      (gramNodeWeight 27 28 : ℤ) * pairsWide 342 inverseBallLitP27N28 +
      (gramNodeWeight 27 29 : ℤ) * pairsWide 342 inverseBallLitP27N29 +
      (gramNodeWeight 27 30 : ℤ) * pairsWide 342 inverseBallLitP27N30 +
      (gramNodeWeight 27 31 : ℤ) * pairsWide 342 inverseBallLitP27N31 +
      zBias 256 342))

/-- The literal of panel `27` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP27 :
    (inverseBallPanelLitP27 : ℤ) = inverseBallPanelSum 27 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP27N0).1, (inverseBallP27N1).1, (inverseBallP27N2).1,
    (inverseBallP27N3).1, (inverseBallP27N4).1, (inverseBallP27N5).1,
    (inverseBallP27N6).1, (inverseBallP27N7).1, (inverseBallP27N8).1,
    (inverseBallP27N9).1, (inverseBallP27N10).1, (inverseBallP27N11).1,
    (inverseBallP27N12).1, (inverseBallP27N13).1, (inverseBallP27N14).1,
    (inverseBallP27N15).1, (inverseBallP27N16).1, (inverseBallP27N17).1,
    (inverseBallP27N18).1, (inverseBallP27N19).1, (inverseBallP27N20).1,
    (inverseBallP27N21).1, (inverseBallP27N22).1, (inverseBallP27N23).1,
    (inverseBallP27N24).1, (inverseBallP27N25).1, (inverseBallP27N26).1,
    (inverseBallP27N27).1, (inverseBallP27N28).1, (inverseBallP27N29).1,
    (inverseBallP27N30).1, (inverseBallP27N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
