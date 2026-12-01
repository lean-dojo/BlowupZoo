/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P2G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P2G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P2G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P2G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `2`

## Motivation

What do the `32` nodes of panel `2` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP2` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP2` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP2`, `inverseBallPanelP2` (one example): the literal is
  `inverseBallPanelSum 2` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P2G0.lean` and `P2G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `2` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP2 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 2 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP2N0, inverseBallFlagP2N1, inverseBallFlagP2N2,
    inverseBallFlagP2N3, inverseBallFlagP2N4, inverseBallFlagP2N5,
    inverseBallFlagP2N6, inverseBallFlagP2N7, inverseBallFlagP2N8,
    inverseBallFlagP2N9, inverseBallFlagP2N10, inverseBallFlagP2N11,
    inverseBallFlagP2N12, inverseBallFlagP2N13, inverseBallFlagP2N14,
    inverseBallFlagP2N15, inverseBallFlagP2N16, inverseBallFlagP2N17,
    inverseBallFlagP2N18, inverseBallFlagP2N19, inverseBallFlagP2N20,
    inverseBallFlagP2N21, inverseBallFlagP2N22, inverseBallFlagP2N23,
    inverseBallFlagP2N24, inverseBallFlagP2N25, inverseBallFlagP2N26,
    inverseBallFlagP2N27, inverseBallFlagP2N28, inverseBallFlagP2N29,
    inverseBallFlagP2N30, inverseBallFlagP2N31]

/-- At all `32` nodes of panel `2` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP2 : ∀ i < 32, inverseBallAbsOk 2 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP2N0).2, (inverseBallP2N1).2, (inverseBallP2N2).2,
    (inverseBallP2N3).2, (inverseBallP2N4).2, (inverseBallP2N5).2,
    (inverseBallP2N6).2, (inverseBallP2N7).2, (inverseBallP2N8).2,
    (inverseBallP2N9).2, (inverseBallP2N10).2, (inverseBallP2N11).2,
    (inverseBallP2N12).2, (inverseBallP2N13).2, (inverseBallP2N14).2,
    (inverseBallP2N15).2, (inverseBallP2N16).2, (inverseBallP2N17).2,
    (inverseBallP2N18).2, (inverseBallP2N19).2, (inverseBallP2N20).2,
    (inverseBallP2N21).2, (inverseBallP2N22).2, (inverseBallP2N23).2,
    (inverseBallP2N24).2, (inverseBallP2N25).2, (inverseBallP2N26).2,
    (inverseBallP2N27).2, (inverseBallP2N28).2, (inverseBallP2N29).2,
    (inverseBallP2N30).2, (inverseBallP2N31).2]

/-- The pair rows of the `32` nodes of panel `2` with the node weights, plus the bias. -/
def inverseBallPanelLitP2 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 2 0 : ℤ) * pairsWide 342 inverseBallLitP2N0 +
      (gramNodeWeight 2 1 : ℤ) * pairsWide 342 inverseBallLitP2N1 +
      (gramNodeWeight 2 2 : ℤ) * pairsWide 342 inverseBallLitP2N2 +
      (gramNodeWeight 2 3 : ℤ) * pairsWide 342 inverseBallLitP2N3 +
      (gramNodeWeight 2 4 : ℤ) * pairsWide 342 inverseBallLitP2N4 +
      (gramNodeWeight 2 5 : ℤ) * pairsWide 342 inverseBallLitP2N5 +
      (gramNodeWeight 2 6 : ℤ) * pairsWide 342 inverseBallLitP2N6 +
      (gramNodeWeight 2 7 : ℤ) * pairsWide 342 inverseBallLitP2N7 +
      (gramNodeWeight 2 8 : ℤ) * pairsWide 342 inverseBallLitP2N8 +
      (gramNodeWeight 2 9 : ℤ) * pairsWide 342 inverseBallLitP2N9 +
      (gramNodeWeight 2 10 : ℤ) * pairsWide 342 inverseBallLitP2N10 +
      (gramNodeWeight 2 11 : ℤ) * pairsWide 342 inverseBallLitP2N11 +
      (gramNodeWeight 2 12 : ℤ) * pairsWide 342 inverseBallLitP2N12 +
      (gramNodeWeight 2 13 : ℤ) * pairsWide 342 inverseBallLitP2N13 +
      (gramNodeWeight 2 14 : ℤ) * pairsWide 342 inverseBallLitP2N14 +
      (gramNodeWeight 2 15 : ℤ) * pairsWide 342 inverseBallLitP2N15 +
      (gramNodeWeight 2 16 : ℤ) * pairsWide 342 inverseBallLitP2N16 +
      (gramNodeWeight 2 17 : ℤ) * pairsWide 342 inverseBallLitP2N17 +
      (gramNodeWeight 2 18 : ℤ) * pairsWide 342 inverseBallLitP2N18 +
      (gramNodeWeight 2 19 : ℤ) * pairsWide 342 inverseBallLitP2N19 +
      (gramNodeWeight 2 20 : ℤ) * pairsWide 342 inverseBallLitP2N20 +
      (gramNodeWeight 2 21 : ℤ) * pairsWide 342 inverseBallLitP2N21 +
      (gramNodeWeight 2 22 : ℤ) * pairsWide 342 inverseBallLitP2N22 +
      (gramNodeWeight 2 23 : ℤ) * pairsWide 342 inverseBallLitP2N23 +
      (gramNodeWeight 2 24 : ℤ) * pairsWide 342 inverseBallLitP2N24 +
      (gramNodeWeight 2 25 : ℤ) * pairsWide 342 inverseBallLitP2N25 +
      (gramNodeWeight 2 26 : ℤ) * pairsWide 342 inverseBallLitP2N26 +
      (gramNodeWeight 2 27 : ℤ) * pairsWide 342 inverseBallLitP2N27 +
      (gramNodeWeight 2 28 : ℤ) * pairsWide 342 inverseBallLitP2N28 +
      (gramNodeWeight 2 29 : ℤ) * pairsWide 342 inverseBallLitP2N29 +
      (gramNodeWeight 2 30 : ℤ) * pairsWide 342 inverseBallLitP2N30 +
      (gramNodeWeight 2 31 : ℤ) * pairsWide 342 inverseBallLitP2N31 +
      zBias 256 342))

/-- The literal of panel `2` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP2 :
    (inverseBallPanelLitP2 : ℤ) = inverseBallPanelSum 2 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP2N0).1, (inverseBallP2N1).1, (inverseBallP2N2).1,
    (inverseBallP2N3).1, (inverseBallP2N4).1, (inverseBallP2N5).1,
    (inverseBallP2N6).1, (inverseBallP2N7).1, (inverseBallP2N8).1,
    (inverseBallP2N9).1, (inverseBallP2N10).1, (inverseBallP2N11).1,
    (inverseBallP2N12).1, (inverseBallP2N13).1, (inverseBallP2N14).1,
    (inverseBallP2N15).1, (inverseBallP2N16).1, (inverseBallP2N17).1,
    (inverseBallP2N18).1, (inverseBallP2N19).1, (inverseBallP2N20).1,
    (inverseBallP2N21).1, (inverseBallP2N22).1, (inverseBallP2N23).1,
    (inverseBallP2N24).1, (inverseBallP2N25).1, (inverseBallP2N26).1,
    (inverseBallP2N27).1, (inverseBallP2N28).1, (inverseBallP2N29).1,
    (inverseBallP2N30).1, (inverseBallP2N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
