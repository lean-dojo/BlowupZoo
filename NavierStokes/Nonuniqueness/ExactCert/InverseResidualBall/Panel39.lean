/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P39G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P39G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P39G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P39G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `39`

## Motivation

What do the `32` nodes of panel `39` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP39` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP39` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP39`, `inverseBallPanelP39` (one example): the literal is
  `inverseBallPanelSum 39` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P39G0.lean` and `P39G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `39` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP39 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 39 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP39N0, inverseBallFlagP39N1, inverseBallFlagP39N2,
    inverseBallFlagP39N3, inverseBallFlagP39N4, inverseBallFlagP39N5,
    inverseBallFlagP39N6, inverseBallFlagP39N7, inverseBallFlagP39N8,
    inverseBallFlagP39N9, inverseBallFlagP39N10, inverseBallFlagP39N11,
    inverseBallFlagP39N12, inverseBallFlagP39N13, inverseBallFlagP39N14,
    inverseBallFlagP39N15, inverseBallFlagP39N16, inverseBallFlagP39N17,
    inverseBallFlagP39N18, inverseBallFlagP39N19, inverseBallFlagP39N20,
    inverseBallFlagP39N21, inverseBallFlagP39N22, inverseBallFlagP39N23,
    inverseBallFlagP39N24, inverseBallFlagP39N25, inverseBallFlagP39N26,
    inverseBallFlagP39N27, inverseBallFlagP39N28, inverseBallFlagP39N29,
    inverseBallFlagP39N30, inverseBallFlagP39N31]

/-- At all `32` nodes of panel `39` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP39 : ∀ i < 32, inverseBallAbsOk 39 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP39N0).2, (inverseBallP39N1).2, (inverseBallP39N2).2,
    (inverseBallP39N3).2, (inverseBallP39N4).2, (inverseBallP39N5).2,
    (inverseBallP39N6).2, (inverseBallP39N7).2, (inverseBallP39N8).2,
    (inverseBallP39N9).2, (inverseBallP39N10).2, (inverseBallP39N11).2,
    (inverseBallP39N12).2, (inverseBallP39N13).2, (inverseBallP39N14).2,
    (inverseBallP39N15).2, (inverseBallP39N16).2, (inverseBallP39N17).2,
    (inverseBallP39N18).2, (inverseBallP39N19).2, (inverseBallP39N20).2,
    (inverseBallP39N21).2, (inverseBallP39N22).2, (inverseBallP39N23).2,
    (inverseBallP39N24).2, (inverseBallP39N25).2, (inverseBallP39N26).2,
    (inverseBallP39N27).2, (inverseBallP39N28).2, (inverseBallP39N29).2,
    (inverseBallP39N30).2, (inverseBallP39N31).2]

/-- The pair rows of the `32` nodes of panel `39` with the node weights, plus the bias. -/
def inverseBallPanelLitP39 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 39 0 : ℤ) * pairsWide 342 inverseBallLitP39N0 +
      (gramNodeWeight 39 1 : ℤ) * pairsWide 342 inverseBallLitP39N1 +
      (gramNodeWeight 39 2 : ℤ) * pairsWide 342 inverseBallLitP39N2 +
      (gramNodeWeight 39 3 : ℤ) * pairsWide 342 inverseBallLitP39N3 +
      (gramNodeWeight 39 4 : ℤ) * pairsWide 342 inverseBallLitP39N4 +
      (gramNodeWeight 39 5 : ℤ) * pairsWide 342 inverseBallLitP39N5 +
      (gramNodeWeight 39 6 : ℤ) * pairsWide 342 inverseBallLitP39N6 +
      (gramNodeWeight 39 7 : ℤ) * pairsWide 342 inverseBallLitP39N7 +
      (gramNodeWeight 39 8 : ℤ) * pairsWide 342 inverseBallLitP39N8 +
      (gramNodeWeight 39 9 : ℤ) * pairsWide 342 inverseBallLitP39N9 +
      (gramNodeWeight 39 10 : ℤ) * pairsWide 342 inverseBallLitP39N10 +
      (gramNodeWeight 39 11 : ℤ) * pairsWide 342 inverseBallLitP39N11 +
      (gramNodeWeight 39 12 : ℤ) * pairsWide 342 inverseBallLitP39N12 +
      (gramNodeWeight 39 13 : ℤ) * pairsWide 342 inverseBallLitP39N13 +
      (gramNodeWeight 39 14 : ℤ) * pairsWide 342 inverseBallLitP39N14 +
      (gramNodeWeight 39 15 : ℤ) * pairsWide 342 inverseBallLitP39N15 +
      (gramNodeWeight 39 16 : ℤ) * pairsWide 342 inverseBallLitP39N16 +
      (gramNodeWeight 39 17 : ℤ) * pairsWide 342 inverseBallLitP39N17 +
      (gramNodeWeight 39 18 : ℤ) * pairsWide 342 inverseBallLitP39N18 +
      (gramNodeWeight 39 19 : ℤ) * pairsWide 342 inverseBallLitP39N19 +
      (gramNodeWeight 39 20 : ℤ) * pairsWide 342 inverseBallLitP39N20 +
      (gramNodeWeight 39 21 : ℤ) * pairsWide 342 inverseBallLitP39N21 +
      (gramNodeWeight 39 22 : ℤ) * pairsWide 342 inverseBallLitP39N22 +
      (gramNodeWeight 39 23 : ℤ) * pairsWide 342 inverseBallLitP39N23 +
      (gramNodeWeight 39 24 : ℤ) * pairsWide 342 inverseBallLitP39N24 +
      (gramNodeWeight 39 25 : ℤ) * pairsWide 342 inverseBallLitP39N25 +
      (gramNodeWeight 39 26 : ℤ) * pairsWide 342 inverseBallLitP39N26 +
      (gramNodeWeight 39 27 : ℤ) * pairsWide 342 inverseBallLitP39N27 +
      (gramNodeWeight 39 28 : ℤ) * pairsWide 342 inverseBallLitP39N28 +
      (gramNodeWeight 39 29 : ℤ) * pairsWide 342 inverseBallLitP39N29 +
      (gramNodeWeight 39 30 : ℤ) * pairsWide 342 inverseBallLitP39N30 +
      (gramNodeWeight 39 31 : ℤ) * pairsWide 342 inverseBallLitP39N31 +
      zBias 256 342))

/-- The literal of panel `39` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP39 :
    (inverseBallPanelLitP39 : ℤ) = inverseBallPanelSum 39 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP39N0).1, (inverseBallP39N1).1, (inverseBallP39N2).1,
    (inverseBallP39N3).1, (inverseBallP39N4).1, (inverseBallP39N5).1,
    (inverseBallP39N6).1, (inverseBallP39N7).1, (inverseBallP39N8).1,
    (inverseBallP39N9).1, (inverseBallP39N10).1, (inverseBallP39N11).1,
    (inverseBallP39N12).1, (inverseBallP39N13).1, (inverseBallP39N14).1,
    (inverseBallP39N15).1, (inverseBallP39N16).1, (inverseBallP39N17).1,
    (inverseBallP39N18).1, (inverseBallP39N19).1, (inverseBallP39N20).1,
    (inverseBallP39N21).1, (inverseBallP39N22).1, (inverseBallP39N23).1,
    (inverseBallP39N24).1, (inverseBallP39N25).1, (inverseBallP39N26).1,
    (inverseBallP39N27).1, (inverseBallP39N28).1, (inverseBallP39N29).1,
    (inverseBallP39N30).1, (inverseBallP39N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
