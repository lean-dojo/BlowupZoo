/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P7G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P7G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P7G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P7G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `7`

## Motivation

What do the `32` nodes of panel `7` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP7` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP7` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP7`, `inverseBallPanelP7` (one example): the literal is
  `inverseBallPanelSum 7` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P7G0.lean` and `P7G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `7` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP7 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 7 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP7N0, inverseBallFlagP7N1, inverseBallFlagP7N2,
    inverseBallFlagP7N3, inverseBallFlagP7N4, inverseBallFlagP7N5,
    inverseBallFlagP7N6, inverseBallFlagP7N7, inverseBallFlagP7N8,
    inverseBallFlagP7N9, inverseBallFlagP7N10, inverseBallFlagP7N11,
    inverseBallFlagP7N12, inverseBallFlagP7N13, inverseBallFlagP7N14,
    inverseBallFlagP7N15, inverseBallFlagP7N16, inverseBallFlagP7N17,
    inverseBallFlagP7N18, inverseBallFlagP7N19, inverseBallFlagP7N20,
    inverseBallFlagP7N21, inverseBallFlagP7N22, inverseBallFlagP7N23,
    inverseBallFlagP7N24, inverseBallFlagP7N25, inverseBallFlagP7N26,
    inverseBallFlagP7N27, inverseBallFlagP7N28, inverseBallFlagP7N29,
    inverseBallFlagP7N30, inverseBallFlagP7N31]

/-- At all `32` nodes of panel `7` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP7 : ∀ i < 32, inverseBallAbsOk 7 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP7N0).2, (inverseBallP7N1).2, (inverseBallP7N2).2,
    (inverseBallP7N3).2, (inverseBallP7N4).2, (inverseBallP7N5).2,
    (inverseBallP7N6).2, (inverseBallP7N7).2, (inverseBallP7N8).2,
    (inverseBallP7N9).2, (inverseBallP7N10).2, (inverseBallP7N11).2,
    (inverseBallP7N12).2, (inverseBallP7N13).2, (inverseBallP7N14).2,
    (inverseBallP7N15).2, (inverseBallP7N16).2, (inverseBallP7N17).2,
    (inverseBallP7N18).2, (inverseBallP7N19).2, (inverseBallP7N20).2,
    (inverseBallP7N21).2, (inverseBallP7N22).2, (inverseBallP7N23).2,
    (inverseBallP7N24).2, (inverseBallP7N25).2, (inverseBallP7N26).2,
    (inverseBallP7N27).2, (inverseBallP7N28).2, (inverseBallP7N29).2,
    (inverseBallP7N30).2, (inverseBallP7N31).2]

/-- The pair rows of the `32` nodes of panel `7` with the node weights, plus the bias. -/
def inverseBallPanelLitP7 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 7 0 : ℤ) * pairsWide 342 inverseBallLitP7N0 +
      (gramNodeWeight 7 1 : ℤ) * pairsWide 342 inverseBallLitP7N1 +
      (gramNodeWeight 7 2 : ℤ) * pairsWide 342 inverseBallLitP7N2 +
      (gramNodeWeight 7 3 : ℤ) * pairsWide 342 inverseBallLitP7N3 +
      (gramNodeWeight 7 4 : ℤ) * pairsWide 342 inverseBallLitP7N4 +
      (gramNodeWeight 7 5 : ℤ) * pairsWide 342 inverseBallLitP7N5 +
      (gramNodeWeight 7 6 : ℤ) * pairsWide 342 inverseBallLitP7N6 +
      (gramNodeWeight 7 7 : ℤ) * pairsWide 342 inverseBallLitP7N7 +
      (gramNodeWeight 7 8 : ℤ) * pairsWide 342 inverseBallLitP7N8 +
      (gramNodeWeight 7 9 : ℤ) * pairsWide 342 inverseBallLitP7N9 +
      (gramNodeWeight 7 10 : ℤ) * pairsWide 342 inverseBallLitP7N10 +
      (gramNodeWeight 7 11 : ℤ) * pairsWide 342 inverseBallLitP7N11 +
      (gramNodeWeight 7 12 : ℤ) * pairsWide 342 inverseBallLitP7N12 +
      (gramNodeWeight 7 13 : ℤ) * pairsWide 342 inverseBallLitP7N13 +
      (gramNodeWeight 7 14 : ℤ) * pairsWide 342 inverseBallLitP7N14 +
      (gramNodeWeight 7 15 : ℤ) * pairsWide 342 inverseBallLitP7N15 +
      (gramNodeWeight 7 16 : ℤ) * pairsWide 342 inverseBallLitP7N16 +
      (gramNodeWeight 7 17 : ℤ) * pairsWide 342 inverseBallLitP7N17 +
      (gramNodeWeight 7 18 : ℤ) * pairsWide 342 inverseBallLitP7N18 +
      (gramNodeWeight 7 19 : ℤ) * pairsWide 342 inverseBallLitP7N19 +
      (gramNodeWeight 7 20 : ℤ) * pairsWide 342 inverseBallLitP7N20 +
      (gramNodeWeight 7 21 : ℤ) * pairsWide 342 inverseBallLitP7N21 +
      (gramNodeWeight 7 22 : ℤ) * pairsWide 342 inverseBallLitP7N22 +
      (gramNodeWeight 7 23 : ℤ) * pairsWide 342 inverseBallLitP7N23 +
      (gramNodeWeight 7 24 : ℤ) * pairsWide 342 inverseBallLitP7N24 +
      (gramNodeWeight 7 25 : ℤ) * pairsWide 342 inverseBallLitP7N25 +
      (gramNodeWeight 7 26 : ℤ) * pairsWide 342 inverseBallLitP7N26 +
      (gramNodeWeight 7 27 : ℤ) * pairsWide 342 inverseBallLitP7N27 +
      (gramNodeWeight 7 28 : ℤ) * pairsWide 342 inverseBallLitP7N28 +
      (gramNodeWeight 7 29 : ℤ) * pairsWide 342 inverseBallLitP7N29 +
      (gramNodeWeight 7 30 : ℤ) * pairsWide 342 inverseBallLitP7N30 +
      (gramNodeWeight 7 31 : ℤ) * pairsWide 342 inverseBallLitP7N31 +
      zBias 256 342))

/-- The literal of panel `7` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP7 :
    (inverseBallPanelLitP7 : ℤ) = inverseBallPanelSum 7 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP7N0).1, (inverseBallP7N1).1, (inverseBallP7N2).1,
    (inverseBallP7N3).1, (inverseBallP7N4).1, (inverseBallP7N5).1,
    (inverseBallP7N6).1, (inverseBallP7N7).1, (inverseBallP7N8).1,
    (inverseBallP7N9).1, (inverseBallP7N10).1, (inverseBallP7N11).1,
    (inverseBallP7N12).1, (inverseBallP7N13).1, (inverseBallP7N14).1,
    (inverseBallP7N15).1, (inverseBallP7N16).1, (inverseBallP7N17).1,
    (inverseBallP7N18).1, (inverseBallP7N19).1, (inverseBallP7N20).1,
    (inverseBallP7N21).1, (inverseBallP7N22).1, (inverseBallP7N23).1,
    (inverseBallP7N24).1, (inverseBallP7N25).1, (inverseBallP7N26).1,
    (inverseBallP7N27).1, (inverseBallP7N28).1, (inverseBallP7N29).1,
    (inverseBallP7N30).1, (inverseBallP7N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
