/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P37G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P37G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P37G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P37G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `37`

## Motivation

What do the `32` nodes of panel `37` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP37` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP37` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP37`, `inverseBallPanelP37` (one example): the literal is
  `inverseBallPanelSum 37` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P37G0.lean` and `P37G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `37` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP37 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 37 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP37N0, inverseBallFlagP37N1, inverseBallFlagP37N2,
    inverseBallFlagP37N3, inverseBallFlagP37N4, inverseBallFlagP37N5,
    inverseBallFlagP37N6, inverseBallFlagP37N7, inverseBallFlagP37N8,
    inverseBallFlagP37N9, inverseBallFlagP37N10, inverseBallFlagP37N11,
    inverseBallFlagP37N12, inverseBallFlagP37N13, inverseBallFlagP37N14,
    inverseBallFlagP37N15, inverseBallFlagP37N16, inverseBallFlagP37N17,
    inverseBallFlagP37N18, inverseBallFlagP37N19, inverseBallFlagP37N20,
    inverseBallFlagP37N21, inverseBallFlagP37N22, inverseBallFlagP37N23,
    inverseBallFlagP37N24, inverseBallFlagP37N25, inverseBallFlagP37N26,
    inverseBallFlagP37N27, inverseBallFlagP37N28, inverseBallFlagP37N29,
    inverseBallFlagP37N30, inverseBallFlagP37N31]

/-- At all `32` nodes of panel `37` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP37 : ∀ i < 32, inverseBallAbsOk 37 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP37N0).2, (inverseBallP37N1).2, (inverseBallP37N2).2,
    (inverseBallP37N3).2, (inverseBallP37N4).2, (inverseBallP37N5).2,
    (inverseBallP37N6).2, (inverseBallP37N7).2, (inverseBallP37N8).2,
    (inverseBallP37N9).2, (inverseBallP37N10).2, (inverseBallP37N11).2,
    (inverseBallP37N12).2, (inverseBallP37N13).2, (inverseBallP37N14).2,
    (inverseBallP37N15).2, (inverseBallP37N16).2, (inverseBallP37N17).2,
    (inverseBallP37N18).2, (inverseBallP37N19).2, (inverseBallP37N20).2,
    (inverseBallP37N21).2, (inverseBallP37N22).2, (inverseBallP37N23).2,
    (inverseBallP37N24).2, (inverseBallP37N25).2, (inverseBallP37N26).2,
    (inverseBallP37N27).2, (inverseBallP37N28).2, (inverseBallP37N29).2,
    (inverseBallP37N30).2, (inverseBallP37N31).2]

/-- The pair rows of the `32` nodes of panel `37` with the node weights, plus the bias. -/
def inverseBallPanelLitP37 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 37 0 : ℤ) * pairsWide 342 inverseBallLitP37N0 +
      (gramNodeWeight 37 1 : ℤ) * pairsWide 342 inverseBallLitP37N1 +
      (gramNodeWeight 37 2 : ℤ) * pairsWide 342 inverseBallLitP37N2 +
      (gramNodeWeight 37 3 : ℤ) * pairsWide 342 inverseBallLitP37N3 +
      (gramNodeWeight 37 4 : ℤ) * pairsWide 342 inverseBallLitP37N4 +
      (gramNodeWeight 37 5 : ℤ) * pairsWide 342 inverseBallLitP37N5 +
      (gramNodeWeight 37 6 : ℤ) * pairsWide 342 inverseBallLitP37N6 +
      (gramNodeWeight 37 7 : ℤ) * pairsWide 342 inverseBallLitP37N7 +
      (gramNodeWeight 37 8 : ℤ) * pairsWide 342 inverseBallLitP37N8 +
      (gramNodeWeight 37 9 : ℤ) * pairsWide 342 inverseBallLitP37N9 +
      (gramNodeWeight 37 10 : ℤ) * pairsWide 342 inverseBallLitP37N10 +
      (gramNodeWeight 37 11 : ℤ) * pairsWide 342 inverseBallLitP37N11 +
      (gramNodeWeight 37 12 : ℤ) * pairsWide 342 inverseBallLitP37N12 +
      (gramNodeWeight 37 13 : ℤ) * pairsWide 342 inverseBallLitP37N13 +
      (gramNodeWeight 37 14 : ℤ) * pairsWide 342 inverseBallLitP37N14 +
      (gramNodeWeight 37 15 : ℤ) * pairsWide 342 inverseBallLitP37N15 +
      (gramNodeWeight 37 16 : ℤ) * pairsWide 342 inverseBallLitP37N16 +
      (gramNodeWeight 37 17 : ℤ) * pairsWide 342 inverseBallLitP37N17 +
      (gramNodeWeight 37 18 : ℤ) * pairsWide 342 inverseBallLitP37N18 +
      (gramNodeWeight 37 19 : ℤ) * pairsWide 342 inverseBallLitP37N19 +
      (gramNodeWeight 37 20 : ℤ) * pairsWide 342 inverseBallLitP37N20 +
      (gramNodeWeight 37 21 : ℤ) * pairsWide 342 inverseBallLitP37N21 +
      (gramNodeWeight 37 22 : ℤ) * pairsWide 342 inverseBallLitP37N22 +
      (gramNodeWeight 37 23 : ℤ) * pairsWide 342 inverseBallLitP37N23 +
      (gramNodeWeight 37 24 : ℤ) * pairsWide 342 inverseBallLitP37N24 +
      (gramNodeWeight 37 25 : ℤ) * pairsWide 342 inverseBallLitP37N25 +
      (gramNodeWeight 37 26 : ℤ) * pairsWide 342 inverseBallLitP37N26 +
      (gramNodeWeight 37 27 : ℤ) * pairsWide 342 inverseBallLitP37N27 +
      (gramNodeWeight 37 28 : ℤ) * pairsWide 342 inverseBallLitP37N28 +
      (gramNodeWeight 37 29 : ℤ) * pairsWide 342 inverseBallLitP37N29 +
      (gramNodeWeight 37 30 : ℤ) * pairsWide 342 inverseBallLitP37N30 +
      (gramNodeWeight 37 31 : ℤ) * pairsWide 342 inverseBallLitP37N31 +
      zBias 256 342))

/-- The literal of panel `37` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP37 :
    (inverseBallPanelLitP37 : ℤ) = inverseBallPanelSum 37 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP37N0).1, (inverseBallP37N1).1, (inverseBallP37N2).1,
    (inverseBallP37N3).1, (inverseBallP37N4).1, (inverseBallP37N5).1,
    (inverseBallP37N6).1, (inverseBallP37N7).1, (inverseBallP37N8).1,
    (inverseBallP37N9).1, (inverseBallP37N10).1, (inverseBallP37N11).1,
    (inverseBallP37N12).1, (inverseBallP37N13).1, (inverseBallP37N14).1,
    (inverseBallP37N15).1, (inverseBallP37N16).1, (inverseBallP37N17).1,
    (inverseBallP37N18).1, (inverseBallP37N19).1, (inverseBallP37N20).1,
    (inverseBallP37N21).1, (inverseBallP37N22).1, (inverseBallP37N23).1,
    (inverseBallP37N24).1, (inverseBallP37N25).1, (inverseBallP37N26).1,
    (inverseBallP37N27).1, (inverseBallP37N28).1, (inverseBallP37N29).1,
    (inverseBallP37N30).1, (inverseBallP37N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
