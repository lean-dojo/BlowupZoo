/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P17G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P17G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P17G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P17G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `17`

## Motivation

What do the `32` nodes of panel `17` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP17` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP17` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP17`, `inverseBallPanelP17` (one example): the literal is
  `inverseBallPanelSum 17` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P17G0.lean` and `P17G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `17` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP17 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 17 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP17N0, inverseBallFlagP17N1, inverseBallFlagP17N2,
    inverseBallFlagP17N3, inverseBallFlagP17N4, inverseBallFlagP17N5,
    inverseBallFlagP17N6, inverseBallFlagP17N7, inverseBallFlagP17N8,
    inverseBallFlagP17N9, inverseBallFlagP17N10, inverseBallFlagP17N11,
    inverseBallFlagP17N12, inverseBallFlagP17N13, inverseBallFlagP17N14,
    inverseBallFlagP17N15, inverseBallFlagP17N16, inverseBallFlagP17N17,
    inverseBallFlagP17N18, inverseBallFlagP17N19, inverseBallFlagP17N20,
    inverseBallFlagP17N21, inverseBallFlagP17N22, inverseBallFlagP17N23,
    inverseBallFlagP17N24, inverseBallFlagP17N25, inverseBallFlagP17N26,
    inverseBallFlagP17N27, inverseBallFlagP17N28, inverseBallFlagP17N29,
    inverseBallFlagP17N30, inverseBallFlagP17N31]

/-- At all `32` nodes of panel `17` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP17 : ∀ i < 32, inverseBallAbsOk 17 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP17N0).2, (inverseBallP17N1).2, (inverseBallP17N2).2,
    (inverseBallP17N3).2, (inverseBallP17N4).2, (inverseBallP17N5).2,
    (inverseBallP17N6).2, (inverseBallP17N7).2, (inverseBallP17N8).2,
    (inverseBallP17N9).2, (inverseBallP17N10).2, (inverseBallP17N11).2,
    (inverseBallP17N12).2, (inverseBallP17N13).2, (inverseBallP17N14).2,
    (inverseBallP17N15).2, (inverseBallP17N16).2, (inverseBallP17N17).2,
    (inverseBallP17N18).2, (inverseBallP17N19).2, (inverseBallP17N20).2,
    (inverseBallP17N21).2, (inverseBallP17N22).2, (inverseBallP17N23).2,
    (inverseBallP17N24).2, (inverseBallP17N25).2, (inverseBallP17N26).2,
    (inverseBallP17N27).2, (inverseBallP17N28).2, (inverseBallP17N29).2,
    (inverseBallP17N30).2, (inverseBallP17N31).2]

/-- The pair rows of the `32` nodes of panel `17` with the node weights, plus the bias. -/
def inverseBallPanelLitP17 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 17 0 : ℤ) * pairsWide 342 inverseBallLitP17N0 +
      (gramNodeWeight 17 1 : ℤ) * pairsWide 342 inverseBallLitP17N1 +
      (gramNodeWeight 17 2 : ℤ) * pairsWide 342 inverseBallLitP17N2 +
      (gramNodeWeight 17 3 : ℤ) * pairsWide 342 inverseBallLitP17N3 +
      (gramNodeWeight 17 4 : ℤ) * pairsWide 342 inverseBallLitP17N4 +
      (gramNodeWeight 17 5 : ℤ) * pairsWide 342 inverseBallLitP17N5 +
      (gramNodeWeight 17 6 : ℤ) * pairsWide 342 inverseBallLitP17N6 +
      (gramNodeWeight 17 7 : ℤ) * pairsWide 342 inverseBallLitP17N7 +
      (gramNodeWeight 17 8 : ℤ) * pairsWide 342 inverseBallLitP17N8 +
      (gramNodeWeight 17 9 : ℤ) * pairsWide 342 inverseBallLitP17N9 +
      (gramNodeWeight 17 10 : ℤ) * pairsWide 342 inverseBallLitP17N10 +
      (gramNodeWeight 17 11 : ℤ) * pairsWide 342 inverseBallLitP17N11 +
      (gramNodeWeight 17 12 : ℤ) * pairsWide 342 inverseBallLitP17N12 +
      (gramNodeWeight 17 13 : ℤ) * pairsWide 342 inverseBallLitP17N13 +
      (gramNodeWeight 17 14 : ℤ) * pairsWide 342 inverseBallLitP17N14 +
      (gramNodeWeight 17 15 : ℤ) * pairsWide 342 inverseBallLitP17N15 +
      (gramNodeWeight 17 16 : ℤ) * pairsWide 342 inverseBallLitP17N16 +
      (gramNodeWeight 17 17 : ℤ) * pairsWide 342 inverseBallLitP17N17 +
      (gramNodeWeight 17 18 : ℤ) * pairsWide 342 inverseBallLitP17N18 +
      (gramNodeWeight 17 19 : ℤ) * pairsWide 342 inverseBallLitP17N19 +
      (gramNodeWeight 17 20 : ℤ) * pairsWide 342 inverseBallLitP17N20 +
      (gramNodeWeight 17 21 : ℤ) * pairsWide 342 inverseBallLitP17N21 +
      (gramNodeWeight 17 22 : ℤ) * pairsWide 342 inverseBallLitP17N22 +
      (gramNodeWeight 17 23 : ℤ) * pairsWide 342 inverseBallLitP17N23 +
      (gramNodeWeight 17 24 : ℤ) * pairsWide 342 inverseBallLitP17N24 +
      (gramNodeWeight 17 25 : ℤ) * pairsWide 342 inverseBallLitP17N25 +
      (gramNodeWeight 17 26 : ℤ) * pairsWide 342 inverseBallLitP17N26 +
      (gramNodeWeight 17 27 : ℤ) * pairsWide 342 inverseBallLitP17N27 +
      (gramNodeWeight 17 28 : ℤ) * pairsWide 342 inverseBallLitP17N28 +
      (gramNodeWeight 17 29 : ℤ) * pairsWide 342 inverseBallLitP17N29 +
      (gramNodeWeight 17 30 : ℤ) * pairsWide 342 inverseBallLitP17N30 +
      (gramNodeWeight 17 31 : ℤ) * pairsWide 342 inverseBallLitP17N31 +
      zBias 256 342))

/-- The literal of panel `17` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP17 :
    (inverseBallPanelLitP17 : ℤ) = inverseBallPanelSum 17 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP17N0).1, (inverseBallP17N1).1, (inverseBallP17N2).1,
    (inverseBallP17N3).1, (inverseBallP17N4).1, (inverseBallP17N5).1,
    (inverseBallP17N6).1, (inverseBallP17N7).1, (inverseBallP17N8).1,
    (inverseBallP17N9).1, (inverseBallP17N10).1, (inverseBallP17N11).1,
    (inverseBallP17N12).1, (inverseBallP17N13).1, (inverseBallP17N14).1,
    (inverseBallP17N15).1, (inverseBallP17N16).1, (inverseBallP17N17).1,
    (inverseBallP17N18).1, (inverseBallP17N19).1, (inverseBallP17N20).1,
    (inverseBallP17N21).1, (inverseBallP17N22).1, (inverseBallP17N23).1,
    (inverseBallP17N24).1, (inverseBallP17N25).1, (inverseBallP17N26).1,
    (inverseBallP17N27).1, (inverseBallP17N28).1, (inverseBallP17N29).1,
    (inverseBallP17N30).1, (inverseBallP17N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
