/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P19G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P19G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P19G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P19G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `19`

## Motivation

What do the `32` nodes of panel `19` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP19` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP19` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP19`, `inverseBallPanelP19` (one example): the literal is
  `inverseBallPanelSum 19` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P19G0.lean` and `P19G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `19` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP19 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 19 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP19N0, inverseBallFlagP19N1, inverseBallFlagP19N2,
    inverseBallFlagP19N3, inverseBallFlagP19N4, inverseBallFlagP19N5,
    inverseBallFlagP19N6, inverseBallFlagP19N7, inverseBallFlagP19N8,
    inverseBallFlagP19N9, inverseBallFlagP19N10, inverseBallFlagP19N11,
    inverseBallFlagP19N12, inverseBallFlagP19N13, inverseBallFlagP19N14,
    inverseBallFlagP19N15, inverseBallFlagP19N16, inverseBallFlagP19N17,
    inverseBallFlagP19N18, inverseBallFlagP19N19, inverseBallFlagP19N20,
    inverseBallFlagP19N21, inverseBallFlagP19N22, inverseBallFlagP19N23,
    inverseBallFlagP19N24, inverseBallFlagP19N25, inverseBallFlagP19N26,
    inverseBallFlagP19N27, inverseBallFlagP19N28, inverseBallFlagP19N29,
    inverseBallFlagP19N30, inverseBallFlagP19N31]

/-- At all `32` nodes of panel `19` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP19 : ∀ i < 32, inverseBallAbsOk 19 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP19N0).2, (inverseBallP19N1).2, (inverseBallP19N2).2,
    (inverseBallP19N3).2, (inverseBallP19N4).2, (inverseBallP19N5).2,
    (inverseBallP19N6).2, (inverseBallP19N7).2, (inverseBallP19N8).2,
    (inverseBallP19N9).2, (inverseBallP19N10).2, (inverseBallP19N11).2,
    (inverseBallP19N12).2, (inverseBallP19N13).2, (inverseBallP19N14).2,
    (inverseBallP19N15).2, (inverseBallP19N16).2, (inverseBallP19N17).2,
    (inverseBallP19N18).2, (inverseBallP19N19).2, (inverseBallP19N20).2,
    (inverseBallP19N21).2, (inverseBallP19N22).2, (inverseBallP19N23).2,
    (inverseBallP19N24).2, (inverseBallP19N25).2, (inverseBallP19N26).2,
    (inverseBallP19N27).2, (inverseBallP19N28).2, (inverseBallP19N29).2,
    (inverseBallP19N30).2, (inverseBallP19N31).2]

/-- The pair rows of the `32` nodes of panel `19` with the node weights, plus the bias. -/
def inverseBallPanelLitP19 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 19 0 : ℤ) * pairsWide 342 inverseBallLitP19N0 +
      (gramNodeWeight 19 1 : ℤ) * pairsWide 342 inverseBallLitP19N1 +
      (gramNodeWeight 19 2 : ℤ) * pairsWide 342 inverseBallLitP19N2 +
      (gramNodeWeight 19 3 : ℤ) * pairsWide 342 inverseBallLitP19N3 +
      (gramNodeWeight 19 4 : ℤ) * pairsWide 342 inverseBallLitP19N4 +
      (gramNodeWeight 19 5 : ℤ) * pairsWide 342 inverseBallLitP19N5 +
      (gramNodeWeight 19 6 : ℤ) * pairsWide 342 inverseBallLitP19N6 +
      (gramNodeWeight 19 7 : ℤ) * pairsWide 342 inverseBallLitP19N7 +
      (gramNodeWeight 19 8 : ℤ) * pairsWide 342 inverseBallLitP19N8 +
      (gramNodeWeight 19 9 : ℤ) * pairsWide 342 inverseBallLitP19N9 +
      (gramNodeWeight 19 10 : ℤ) * pairsWide 342 inverseBallLitP19N10 +
      (gramNodeWeight 19 11 : ℤ) * pairsWide 342 inverseBallLitP19N11 +
      (gramNodeWeight 19 12 : ℤ) * pairsWide 342 inverseBallLitP19N12 +
      (gramNodeWeight 19 13 : ℤ) * pairsWide 342 inverseBallLitP19N13 +
      (gramNodeWeight 19 14 : ℤ) * pairsWide 342 inverseBallLitP19N14 +
      (gramNodeWeight 19 15 : ℤ) * pairsWide 342 inverseBallLitP19N15 +
      (gramNodeWeight 19 16 : ℤ) * pairsWide 342 inverseBallLitP19N16 +
      (gramNodeWeight 19 17 : ℤ) * pairsWide 342 inverseBallLitP19N17 +
      (gramNodeWeight 19 18 : ℤ) * pairsWide 342 inverseBallLitP19N18 +
      (gramNodeWeight 19 19 : ℤ) * pairsWide 342 inverseBallLitP19N19 +
      (gramNodeWeight 19 20 : ℤ) * pairsWide 342 inverseBallLitP19N20 +
      (gramNodeWeight 19 21 : ℤ) * pairsWide 342 inverseBallLitP19N21 +
      (gramNodeWeight 19 22 : ℤ) * pairsWide 342 inverseBallLitP19N22 +
      (gramNodeWeight 19 23 : ℤ) * pairsWide 342 inverseBallLitP19N23 +
      (gramNodeWeight 19 24 : ℤ) * pairsWide 342 inverseBallLitP19N24 +
      (gramNodeWeight 19 25 : ℤ) * pairsWide 342 inverseBallLitP19N25 +
      (gramNodeWeight 19 26 : ℤ) * pairsWide 342 inverseBallLitP19N26 +
      (gramNodeWeight 19 27 : ℤ) * pairsWide 342 inverseBallLitP19N27 +
      (gramNodeWeight 19 28 : ℤ) * pairsWide 342 inverseBallLitP19N28 +
      (gramNodeWeight 19 29 : ℤ) * pairsWide 342 inverseBallLitP19N29 +
      (gramNodeWeight 19 30 : ℤ) * pairsWide 342 inverseBallLitP19N30 +
      (gramNodeWeight 19 31 : ℤ) * pairsWide 342 inverseBallLitP19N31 +
      zBias 256 342))

/-- The literal of panel `19` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP19 :
    (inverseBallPanelLitP19 : ℤ) = inverseBallPanelSum 19 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP19N0).1, (inverseBallP19N1).1, (inverseBallP19N2).1,
    (inverseBallP19N3).1, (inverseBallP19N4).1, (inverseBallP19N5).1,
    (inverseBallP19N6).1, (inverseBallP19N7).1, (inverseBallP19N8).1,
    (inverseBallP19N9).1, (inverseBallP19N10).1, (inverseBallP19N11).1,
    (inverseBallP19N12).1, (inverseBallP19N13).1, (inverseBallP19N14).1,
    (inverseBallP19N15).1, (inverseBallP19N16).1, (inverseBallP19N17).1,
    (inverseBallP19N18).1, (inverseBallP19N19).1, (inverseBallP19N20).1,
    (inverseBallP19N21).1, (inverseBallP19N22).1, (inverseBallP19N23).1,
    (inverseBallP19N24).1, (inverseBallP19N25).1, (inverseBallP19N26).1,
    (inverseBallP19N27).1, (inverseBallP19N28).1, (inverseBallP19N29).1,
    (inverseBallP19N30).1, (inverseBallP19N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
