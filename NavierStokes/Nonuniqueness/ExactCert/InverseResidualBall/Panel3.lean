/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P3G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P3G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P3G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P3G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `3`

## Motivation

What do the `32` nodes of panel `3` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP3` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP3` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP3`, `inverseBallPanelP3` (one example): the literal is
  `inverseBallPanelSum 3` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P3G0.lean` and `P3G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `3` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP3 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 3 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP3N0, inverseBallFlagP3N1, inverseBallFlagP3N2,
    inverseBallFlagP3N3, inverseBallFlagP3N4, inverseBallFlagP3N5,
    inverseBallFlagP3N6, inverseBallFlagP3N7, inverseBallFlagP3N8,
    inverseBallFlagP3N9, inverseBallFlagP3N10, inverseBallFlagP3N11,
    inverseBallFlagP3N12, inverseBallFlagP3N13, inverseBallFlagP3N14,
    inverseBallFlagP3N15, inverseBallFlagP3N16, inverseBallFlagP3N17,
    inverseBallFlagP3N18, inverseBallFlagP3N19, inverseBallFlagP3N20,
    inverseBallFlagP3N21, inverseBallFlagP3N22, inverseBallFlagP3N23,
    inverseBallFlagP3N24, inverseBallFlagP3N25, inverseBallFlagP3N26,
    inverseBallFlagP3N27, inverseBallFlagP3N28, inverseBallFlagP3N29,
    inverseBallFlagP3N30, inverseBallFlagP3N31]

/-- At all `32` nodes of panel `3` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP3 : ∀ i < 32, inverseBallAbsOk 3 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP3N0).2, (inverseBallP3N1).2, (inverseBallP3N2).2,
    (inverseBallP3N3).2, (inverseBallP3N4).2, (inverseBallP3N5).2,
    (inverseBallP3N6).2, (inverseBallP3N7).2, (inverseBallP3N8).2,
    (inverseBallP3N9).2, (inverseBallP3N10).2, (inverseBallP3N11).2,
    (inverseBallP3N12).2, (inverseBallP3N13).2, (inverseBallP3N14).2,
    (inverseBallP3N15).2, (inverseBallP3N16).2, (inverseBallP3N17).2,
    (inverseBallP3N18).2, (inverseBallP3N19).2, (inverseBallP3N20).2,
    (inverseBallP3N21).2, (inverseBallP3N22).2, (inverseBallP3N23).2,
    (inverseBallP3N24).2, (inverseBallP3N25).2, (inverseBallP3N26).2,
    (inverseBallP3N27).2, (inverseBallP3N28).2, (inverseBallP3N29).2,
    (inverseBallP3N30).2, (inverseBallP3N31).2]

/-- The pair rows of the `32` nodes of panel `3` with the node weights, plus the bias. -/
def inverseBallPanelLitP3 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 3 0 : ℤ) * pairsWide 342 inverseBallLitP3N0 +
      (gramNodeWeight 3 1 : ℤ) * pairsWide 342 inverseBallLitP3N1 +
      (gramNodeWeight 3 2 : ℤ) * pairsWide 342 inverseBallLitP3N2 +
      (gramNodeWeight 3 3 : ℤ) * pairsWide 342 inverseBallLitP3N3 +
      (gramNodeWeight 3 4 : ℤ) * pairsWide 342 inverseBallLitP3N4 +
      (gramNodeWeight 3 5 : ℤ) * pairsWide 342 inverseBallLitP3N5 +
      (gramNodeWeight 3 6 : ℤ) * pairsWide 342 inverseBallLitP3N6 +
      (gramNodeWeight 3 7 : ℤ) * pairsWide 342 inverseBallLitP3N7 +
      (gramNodeWeight 3 8 : ℤ) * pairsWide 342 inverseBallLitP3N8 +
      (gramNodeWeight 3 9 : ℤ) * pairsWide 342 inverseBallLitP3N9 +
      (gramNodeWeight 3 10 : ℤ) * pairsWide 342 inverseBallLitP3N10 +
      (gramNodeWeight 3 11 : ℤ) * pairsWide 342 inverseBallLitP3N11 +
      (gramNodeWeight 3 12 : ℤ) * pairsWide 342 inverseBallLitP3N12 +
      (gramNodeWeight 3 13 : ℤ) * pairsWide 342 inverseBallLitP3N13 +
      (gramNodeWeight 3 14 : ℤ) * pairsWide 342 inverseBallLitP3N14 +
      (gramNodeWeight 3 15 : ℤ) * pairsWide 342 inverseBallLitP3N15 +
      (gramNodeWeight 3 16 : ℤ) * pairsWide 342 inverseBallLitP3N16 +
      (gramNodeWeight 3 17 : ℤ) * pairsWide 342 inverseBallLitP3N17 +
      (gramNodeWeight 3 18 : ℤ) * pairsWide 342 inverseBallLitP3N18 +
      (gramNodeWeight 3 19 : ℤ) * pairsWide 342 inverseBallLitP3N19 +
      (gramNodeWeight 3 20 : ℤ) * pairsWide 342 inverseBallLitP3N20 +
      (gramNodeWeight 3 21 : ℤ) * pairsWide 342 inverseBallLitP3N21 +
      (gramNodeWeight 3 22 : ℤ) * pairsWide 342 inverseBallLitP3N22 +
      (gramNodeWeight 3 23 : ℤ) * pairsWide 342 inverseBallLitP3N23 +
      (gramNodeWeight 3 24 : ℤ) * pairsWide 342 inverseBallLitP3N24 +
      (gramNodeWeight 3 25 : ℤ) * pairsWide 342 inverseBallLitP3N25 +
      (gramNodeWeight 3 26 : ℤ) * pairsWide 342 inverseBallLitP3N26 +
      (gramNodeWeight 3 27 : ℤ) * pairsWide 342 inverseBallLitP3N27 +
      (gramNodeWeight 3 28 : ℤ) * pairsWide 342 inverseBallLitP3N28 +
      (gramNodeWeight 3 29 : ℤ) * pairsWide 342 inverseBallLitP3N29 +
      (gramNodeWeight 3 30 : ℤ) * pairsWide 342 inverseBallLitP3N30 +
      (gramNodeWeight 3 31 : ℤ) * pairsWide 342 inverseBallLitP3N31 +
      zBias 256 342))

/-- The literal of panel `3` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP3 :
    (inverseBallPanelLitP3 : ℤ) = inverseBallPanelSum 3 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP3N0).1, (inverseBallP3N1).1, (inverseBallP3N2).1,
    (inverseBallP3N3).1, (inverseBallP3N4).1, (inverseBallP3N5).1,
    (inverseBallP3N6).1, (inverseBallP3N7).1, (inverseBallP3N8).1,
    (inverseBallP3N9).1, (inverseBallP3N10).1, (inverseBallP3N11).1,
    (inverseBallP3N12).1, (inverseBallP3N13).1, (inverseBallP3N14).1,
    (inverseBallP3N15).1, (inverseBallP3N16).1, (inverseBallP3N17).1,
    (inverseBallP3N18).1, (inverseBallP3N19).1, (inverseBallP3N20).1,
    (inverseBallP3N21).1, (inverseBallP3N22).1, (inverseBallP3N23).1,
    (inverseBallP3N24).1, (inverseBallP3N25).1, (inverseBallP3N26).1,
    (inverseBallP3N27).1, (inverseBallP3N28).1, (inverseBallP3N29).1,
    (inverseBallP3N30).1, (inverseBallP3N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
