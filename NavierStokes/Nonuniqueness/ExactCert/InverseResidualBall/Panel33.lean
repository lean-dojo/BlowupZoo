/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P33G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P33G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P33G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P33G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `33`

## Motivation

What do the `32` nodes of panel `33` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP33` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP33` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP33`, `inverseBallPanelP33` (one example): the literal is
  `inverseBallPanelSum 33` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P33G0.lean` and `P33G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `33` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP33 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 33 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP33N0, inverseBallFlagP33N1, inverseBallFlagP33N2,
    inverseBallFlagP33N3, inverseBallFlagP33N4, inverseBallFlagP33N5,
    inverseBallFlagP33N6, inverseBallFlagP33N7, inverseBallFlagP33N8,
    inverseBallFlagP33N9, inverseBallFlagP33N10, inverseBallFlagP33N11,
    inverseBallFlagP33N12, inverseBallFlagP33N13, inverseBallFlagP33N14,
    inverseBallFlagP33N15, inverseBallFlagP33N16, inverseBallFlagP33N17,
    inverseBallFlagP33N18, inverseBallFlagP33N19, inverseBallFlagP33N20,
    inverseBallFlagP33N21, inverseBallFlagP33N22, inverseBallFlagP33N23,
    inverseBallFlagP33N24, inverseBallFlagP33N25, inverseBallFlagP33N26,
    inverseBallFlagP33N27, inverseBallFlagP33N28, inverseBallFlagP33N29,
    inverseBallFlagP33N30, inverseBallFlagP33N31]

/-- At all `32` nodes of panel `33` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP33 : ∀ i < 32, inverseBallAbsOk 33 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP33N0).2, (inverseBallP33N1).2, (inverseBallP33N2).2,
    (inverseBallP33N3).2, (inverseBallP33N4).2, (inverseBallP33N5).2,
    (inverseBallP33N6).2, (inverseBallP33N7).2, (inverseBallP33N8).2,
    (inverseBallP33N9).2, (inverseBallP33N10).2, (inverseBallP33N11).2,
    (inverseBallP33N12).2, (inverseBallP33N13).2, (inverseBallP33N14).2,
    (inverseBallP33N15).2, (inverseBallP33N16).2, (inverseBallP33N17).2,
    (inverseBallP33N18).2, (inverseBallP33N19).2, (inverseBallP33N20).2,
    (inverseBallP33N21).2, (inverseBallP33N22).2, (inverseBallP33N23).2,
    (inverseBallP33N24).2, (inverseBallP33N25).2, (inverseBallP33N26).2,
    (inverseBallP33N27).2, (inverseBallP33N28).2, (inverseBallP33N29).2,
    (inverseBallP33N30).2, (inverseBallP33N31).2]

/-- The pair rows of the `32` nodes of panel `33` with the node weights, plus the bias. -/
def inverseBallPanelLitP33 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 33 0 : ℤ) * pairsWide 342 inverseBallLitP33N0 +
      (gramNodeWeight 33 1 : ℤ) * pairsWide 342 inverseBallLitP33N1 +
      (gramNodeWeight 33 2 : ℤ) * pairsWide 342 inverseBallLitP33N2 +
      (gramNodeWeight 33 3 : ℤ) * pairsWide 342 inverseBallLitP33N3 +
      (gramNodeWeight 33 4 : ℤ) * pairsWide 342 inverseBallLitP33N4 +
      (gramNodeWeight 33 5 : ℤ) * pairsWide 342 inverseBallLitP33N5 +
      (gramNodeWeight 33 6 : ℤ) * pairsWide 342 inverseBallLitP33N6 +
      (gramNodeWeight 33 7 : ℤ) * pairsWide 342 inverseBallLitP33N7 +
      (gramNodeWeight 33 8 : ℤ) * pairsWide 342 inverseBallLitP33N8 +
      (gramNodeWeight 33 9 : ℤ) * pairsWide 342 inverseBallLitP33N9 +
      (gramNodeWeight 33 10 : ℤ) * pairsWide 342 inverseBallLitP33N10 +
      (gramNodeWeight 33 11 : ℤ) * pairsWide 342 inverseBallLitP33N11 +
      (gramNodeWeight 33 12 : ℤ) * pairsWide 342 inverseBallLitP33N12 +
      (gramNodeWeight 33 13 : ℤ) * pairsWide 342 inverseBallLitP33N13 +
      (gramNodeWeight 33 14 : ℤ) * pairsWide 342 inverseBallLitP33N14 +
      (gramNodeWeight 33 15 : ℤ) * pairsWide 342 inverseBallLitP33N15 +
      (gramNodeWeight 33 16 : ℤ) * pairsWide 342 inverseBallLitP33N16 +
      (gramNodeWeight 33 17 : ℤ) * pairsWide 342 inverseBallLitP33N17 +
      (gramNodeWeight 33 18 : ℤ) * pairsWide 342 inverseBallLitP33N18 +
      (gramNodeWeight 33 19 : ℤ) * pairsWide 342 inverseBallLitP33N19 +
      (gramNodeWeight 33 20 : ℤ) * pairsWide 342 inverseBallLitP33N20 +
      (gramNodeWeight 33 21 : ℤ) * pairsWide 342 inverseBallLitP33N21 +
      (gramNodeWeight 33 22 : ℤ) * pairsWide 342 inverseBallLitP33N22 +
      (gramNodeWeight 33 23 : ℤ) * pairsWide 342 inverseBallLitP33N23 +
      (gramNodeWeight 33 24 : ℤ) * pairsWide 342 inverseBallLitP33N24 +
      (gramNodeWeight 33 25 : ℤ) * pairsWide 342 inverseBallLitP33N25 +
      (gramNodeWeight 33 26 : ℤ) * pairsWide 342 inverseBallLitP33N26 +
      (gramNodeWeight 33 27 : ℤ) * pairsWide 342 inverseBallLitP33N27 +
      (gramNodeWeight 33 28 : ℤ) * pairsWide 342 inverseBallLitP33N28 +
      (gramNodeWeight 33 29 : ℤ) * pairsWide 342 inverseBallLitP33N29 +
      (gramNodeWeight 33 30 : ℤ) * pairsWide 342 inverseBallLitP33N30 +
      (gramNodeWeight 33 31 : ℤ) * pairsWide 342 inverseBallLitP33N31 +
      zBias 256 342))

/-- The literal of panel `33` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP33 :
    (inverseBallPanelLitP33 : ℤ) = inverseBallPanelSum 33 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP33N0).1, (inverseBallP33N1).1, (inverseBallP33N2).1,
    (inverseBallP33N3).1, (inverseBallP33N4).1, (inverseBallP33N5).1,
    (inverseBallP33N6).1, (inverseBallP33N7).1, (inverseBallP33N8).1,
    (inverseBallP33N9).1, (inverseBallP33N10).1, (inverseBallP33N11).1,
    (inverseBallP33N12).1, (inverseBallP33N13).1, (inverseBallP33N14).1,
    (inverseBallP33N15).1, (inverseBallP33N16).1, (inverseBallP33N17).1,
    (inverseBallP33N18).1, (inverseBallP33N19).1, (inverseBallP33N20).1,
    (inverseBallP33N21).1, (inverseBallP33N22).1, (inverseBallP33N23).1,
    (inverseBallP33N24).1, (inverseBallP33N25).1, (inverseBallP33N26).1,
    (inverseBallP33N27).1, (inverseBallP33N28).1, (inverseBallP33N29).1,
    (inverseBallP33N30).1, (inverseBallP33N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
