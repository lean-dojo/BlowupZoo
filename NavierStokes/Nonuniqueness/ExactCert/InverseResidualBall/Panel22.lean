/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P22G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P22G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P22G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P22G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `22`

## Motivation

What do the `32` nodes of panel `22` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP22` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP22` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP22`, `inverseBallPanelP22` (one example): the literal is
  `inverseBallPanelSum 22` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P22G0.lean` and `P22G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `22` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP22 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 22 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP22N0, inverseBallFlagP22N1, inverseBallFlagP22N2,
    inverseBallFlagP22N3, inverseBallFlagP22N4, inverseBallFlagP22N5,
    inverseBallFlagP22N6, inverseBallFlagP22N7, inverseBallFlagP22N8,
    inverseBallFlagP22N9, inverseBallFlagP22N10, inverseBallFlagP22N11,
    inverseBallFlagP22N12, inverseBallFlagP22N13, inverseBallFlagP22N14,
    inverseBallFlagP22N15, inverseBallFlagP22N16, inverseBallFlagP22N17,
    inverseBallFlagP22N18, inverseBallFlagP22N19, inverseBallFlagP22N20,
    inverseBallFlagP22N21, inverseBallFlagP22N22, inverseBallFlagP22N23,
    inverseBallFlagP22N24, inverseBallFlagP22N25, inverseBallFlagP22N26,
    inverseBallFlagP22N27, inverseBallFlagP22N28, inverseBallFlagP22N29,
    inverseBallFlagP22N30, inverseBallFlagP22N31]

/-- At all `32` nodes of panel `22` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP22 : ∀ i < 32, inverseBallAbsOk 22 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP22N0).2, (inverseBallP22N1).2, (inverseBallP22N2).2,
    (inverseBallP22N3).2, (inverseBallP22N4).2, (inverseBallP22N5).2,
    (inverseBallP22N6).2, (inverseBallP22N7).2, (inverseBallP22N8).2,
    (inverseBallP22N9).2, (inverseBallP22N10).2, (inverseBallP22N11).2,
    (inverseBallP22N12).2, (inverseBallP22N13).2, (inverseBallP22N14).2,
    (inverseBallP22N15).2, (inverseBallP22N16).2, (inverseBallP22N17).2,
    (inverseBallP22N18).2, (inverseBallP22N19).2, (inverseBallP22N20).2,
    (inverseBallP22N21).2, (inverseBallP22N22).2, (inverseBallP22N23).2,
    (inverseBallP22N24).2, (inverseBallP22N25).2, (inverseBallP22N26).2,
    (inverseBallP22N27).2, (inverseBallP22N28).2, (inverseBallP22N29).2,
    (inverseBallP22N30).2, (inverseBallP22N31).2]

/-- The pair rows of the `32` nodes of panel `22` with the node weights, plus the bias. -/
def inverseBallPanelLitP22 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 22 0 : ℤ) * pairsWide 342 inverseBallLitP22N0 +
      (gramNodeWeight 22 1 : ℤ) * pairsWide 342 inverseBallLitP22N1 +
      (gramNodeWeight 22 2 : ℤ) * pairsWide 342 inverseBallLitP22N2 +
      (gramNodeWeight 22 3 : ℤ) * pairsWide 342 inverseBallLitP22N3 +
      (gramNodeWeight 22 4 : ℤ) * pairsWide 342 inverseBallLitP22N4 +
      (gramNodeWeight 22 5 : ℤ) * pairsWide 342 inverseBallLitP22N5 +
      (gramNodeWeight 22 6 : ℤ) * pairsWide 342 inverseBallLitP22N6 +
      (gramNodeWeight 22 7 : ℤ) * pairsWide 342 inverseBallLitP22N7 +
      (gramNodeWeight 22 8 : ℤ) * pairsWide 342 inverseBallLitP22N8 +
      (gramNodeWeight 22 9 : ℤ) * pairsWide 342 inverseBallLitP22N9 +
      (gramNodeWeight 22 10 : ℤ) * pairsWide 342 inverseBallLitP22N10 +
      (gramNodeWeight 22 11 : ℤ) * pairsWide 342 inverseBallLitP22N11 +
      (gramNodeWeight 22 12 : ℤ) * pairsWide 342 inverseBallLitP22N12 +
      (gramNodeWeight 22 13 : ℤ) * pairsWide 342 inverseBallLitP22N13 +
      (gramNodeWeight 22 14 : ℤ) * pairsWide 342 inverseBallLitP22N14 +
      (gramNodeWeight 22 15 : ℤ) * pairsWide 342 inverseBallLitP22N15 +
      (gramNodeWeight 22 16 : ℤ) * pairsWide 342 inverseBallLitP22N16 +
      (gramNodeWeight 22 17 : ℤ) * pairsWide 342 inverseBallLitP22N17 +
      (gramNodeWeight 22 18 : ℤ) * pairsWide 342 inverseBallLitP22N18 +
      (gramNodeWeight 22 19 : ℤ) * pairsWide 342 inverseBallLitP22N19 +
      (gramNodeWeight 22 20 : ℤ) * pairsWide 342 inverseBallLitP22N20 +
      (gramNodeWeight 22 21 : ℤ) * pairsWide 342 inverseBallLitP22N21 +
      (gramNodeWeight 22 22 : ℤ) * pairsWide 342 inverseBallLitP22N22 +
      (gramNodeWeight 22 23 : ℤ) * pairsWide 342 inverseBallLitP22N23 +
      (gramNodeWeight 22 24 : ℤ) * pairsWide 342 inverseBallLitP22N24 +
      (gramNodeWeight 22 25 : ℤ) * pairsWide 342 inverseBallLitP22N25 +
      (gramNodeWeight 22 26 : ℤ) * pairsWide 342 inverseBallLitP22N26 +
      (gramNodeWeight 22 27 : ℤ) * pairsWide 342 inverseBallLitP22N27 +
      (gramNodeWeight 22 28 : ℤ) * pairsWide 342 inverseBallLitP22N28 +
      (gramNodeWeight 22 29 : ℤ) * pairsWide 342 inverseBallLitP22N29 +
      (gramNodeWeight 22 30 : ℤ) * pairsWide 342 inverseBallLitP22N30 +
      (gramNodeWeight 22 31 : ℤ) * pairsWide 342 inverseBallLitP22N31 +
      zBias 256 342))

/-- The literal of panel `22` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP22 :
    (inverseBallPanelLitP22 : ℤ) = inverseBallPanelSum 22 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP22N0).1, (inverseBallP22N1).1, (inverseBallP22N2).1,
    (inverseBallP22N3).1, (inverseBallP22N4).1, (inverseBallP22N5).1,
    (inverseBallP22N6).1, (inverseBallP22N7).1, (inverseBallP22N8).1,
    (inverseBallP22N9).1, (inverseBallP22N10).1, (inverseBallP22N11).1,
    (inverseBallP22N12).1, (inverseBallP22N13).1, (inverseBallP22N14).1,
    (inverseBallP22N15).1, (inverseBallP22N16).1, (inverseBallP22N17).1,
    (inverseBallP22N18).1, (inverseBallP22N19).1, (inverseBallP22N20).1,
    (inverseBallP22N21).1, (inverseBallP22N22).1, (inverseBallP22N23).1,
    (inverseBallP22N24).1, (inverseBallP22N25).1, (inverseBallP22N26).1,
    (inverseBallP22N27).1, (inverseBallP22N28).1, (inverseBallP22N29).1,
    (inverseBallP22N30).1, (inverseBallP22N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
