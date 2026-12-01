/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P5G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P5G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P5G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P5G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `5`

## Motivation

What do the `32` nodes of panel `5` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP5` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP5` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP5`, `inverseBallPanelP5` (one example): the literal is
  `inverseBallPanelSum 5` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P5G0.lean` and `P5G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `5` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP5 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 5 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP5N0, inverseBallFlagP5N1, inverseBallFlagP5N2,
    inverseBallFlagP5N3, inverseBallFlagP5N4, inverseBallFlagP5N5,
    inverseBallFlagP5N6, inverseBallFlagP5N7, inverseBallFlagP5N8,
    inverseBallFlagP5N9, inverseBallFlagP5N10, inverseBallFlagP5N11,
    inverseBallFlagP5N12, inverseBallFlagP5N13, inverseBallFlagP5N14,
    inverseBallFlagP5N15, inverseBallFlagP5N16, inverseBallFlagP5N17,
    inverseBallFlagP5N18, inverseBallFlagP5N19, inverseBallFlagP5N20,
    inverseBallFlagP5N21, inverseBallFlagP5N22, inverseBallFlagP5N23,
    inverseBallFlagP5N24, inverseBallFlagP5N25, inverseBallFlagP5N26,
    inverseBallFlagP5N27, inverseBallFlagP5N28, inverseBallFlagP5N29,
    inverseBallFlagP5N30, inverseBallFlagP5N31]

/-- At all `32` nodes of panel `5` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP5 : ∀ i < 32, inverseBallAbsOk 5 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP5N0).2, (inverseBallP5N1).2, (inverseBallP5N2).2,
    (inverseBallP5N3).2, (inverseBallP5N4).2, (inverseBallP5N5).2,
    (inverseBallP5N6).2, (inverseBallP5N7).2, (inverseBallP5N8).2,
    (inverseBallP5N9).2, (inverseBallP5N10).2, (inverseBallP5N11).2,
    (inverseBallP5N12).2, (inverseBallP5N13).2, (inverseBallP5N14).2,
    (inverseBallP5N15).2, (inverseBallP5N16).2, (inverseBallP5N17).2,
    (inverseBallP5N18).2, (inverseBallP5N19).2, (inverseBallP5N20).2,
    (inverseBallP5N21).2, (inverseBallP5N22).2, (inverseBallP5N23).2,
    (inverseBallP5N24).2, (inverseBallP5N25).2, (inverseBallP5N26).2,
    (inverseBallP5N27).2, (inverseBallP5N28).2, (inverseBallP5N29).2,
    (inverseBallP5N30).2, (inverseBallP5N31).2]

/-- The pair rows of the `32` nodes of panel `5` with the node weights, plus the bias. -/
def inverseBallPanelLitP5 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 5 0 : ℤ) * pairsWide 342 inverseBallLitP5N0 +
      (gramNodeWeight 5 1 : ℤ) * pairsWide 342 inverseBallLitP5N1 +
      (gramNodeWeight 5 2 : ℤ) * pairsWide 342 inverseBallLitP5N2 +
      (gramNodeWeight 5 3 : ℤ) * pairsWide 342 inverseBallLitP5N3 +
      (gramNodeWeight 5 4 : ℤ) * pairsWide 342 inverseBallLitP5N4 +
      (gramNodeWeight 5 5 : ℤ) * pairsWide 342 inverseBallLitP5N5 +
      (gramNodeWeight 5 6 : ℤ) * pairsWide 342 inverseBallLitP5N6 +
      (gramNodeWeight 5 7 : ℤ) * pairsWide 342 inverseBallLitP5N7 +
      (gramNodeWeight 5 8 : ℤ) * pairsWide 342 inverseBallLitP5N8 +
      (gramNodeWeight 5 9 : ℤ) * pairsWide 342 inverseBallLitP5N9 +
      (gramNodeWeight 5 10 : ℤ) * pairsWide 342 inverseBallLitP5N10 +
      (gramNodeWeight 5 11 : ℤ) * pairsWide 342 inverseBallLitP5N11 +
      (gramNodeWeight 5 12 : ℤ) * pairsWide 342 inverseBallLitP5N12 +
      (gramNodeWeight 5 13 : ℤ) * pairsWide 342 inverseBallLitP5N13 +
      (gramNodeWeight 5 14 : ℤ) * pairsWide 342 inverseBallLitP5N14 +
      (gramNodeWeight 5 15 : ℤ) * pairsWide 342 inverseBallLitP5N15 +
      (gramNodeWeight 5 16 : ℤ) * pairsWide 342 inverseBallLitP5N16 +
      (gramNodeWeight 5 17 : ℤ) * pairsWide 342 inverseBallLitP5N17 +
      (gramNodeWeight 5 18 : ℤ) * pairsWide 342 inverseBallLitP5N18 +
      (gramNodeWeight 5 19 : ℤ) * pairsWide 342 inverseBallLitP5N19 +
      (gramNodeWeight 5 20 : ℤ) * pairsWide 342 inverseBallLitP5N20 +
      (gramNodeWeight 5 21 : ℤ) * pairsWide 342 inverseBallLitP5N21 +
      (gramNodeWeight 5 22 : ℤ) * pairsWide 342 inverseBallLitP5N22 +
      (gramNodeWeight 5 23 : ℤ) * pairsWide 342 inverseBallLitP5N23 +
      (gramNodeWeight 5 24 : ℤ) * pairsWide 342 inverseBallLitP5N24 +
      (gramNodeWeight 5 25 : ℤ) * pairsWide 342 inverseBallLitP5N25 +
      (gramNodeWeight 5 26 : ℤ) * pairsWide 342 inverseBallLitP5N26 +
      (gramNodeWeight 5 27 : ℤ) * pairsWide 342 inverseBallLitP5N27 +
      (gramNodeWeight 5 28 : ℤ) * pairsWide 342 inverseBallLitP5N28 +
      (gramNodeWeight 5 29 : ℤ) * pairsWide 342 inverseBallLitP5N29 +
      (gramNodeWeight 5 30 : ℤ) * pairsWide 342 inverseBallLitP5N30 +
      (gramNodeWeight 5 31 : ℤ) * pairsWide 342 inverseBallLitP5N31 +
      zBias 256 342))

/-- The literal of panel `5` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP5 :
    (inverseBallPanelLitP5 : ℤ) = inverseBallPanelSum 5 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP5N0).1, (inverseBallP5N1).1, (inverseBallP5N2).1,
    (inverseBallP5N3).1, (inverseBallP5N4).1, (inverseBallP5N5).1,
    (inverseBallP5N6).1, (inverseBallP5N7).1, (inverseBallP5N8).1,
    (inverseBallP5N9).1, (inverseBallP5N10).1, (inverseBallP5N11).1,
    (inverseBallP5N12).1, (inverseBallP5N13).1, (inverseBallP5N14).1,
    (inverseBallP5N15).1, (inverseBallP5N16).1, (inverseBallP5N17).1,
    (inverseBallP5N18).1, (inverseBallP5N19).1, (inverseBallP5N20).1,
    (inverseBallP5N21).1, (inverseBallP5N22).1, (inverseBallP5N23).1,
    (inverseBallP5N24).1, (inverseBallP5N25).1, (inverseBallP5N26).1,
    (inverseBallP5N27).1, (inverseBallP5N28).1, (inverseBallP5N29).1,
    (inverseBallP5N30).1, (inverseBallP5N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
