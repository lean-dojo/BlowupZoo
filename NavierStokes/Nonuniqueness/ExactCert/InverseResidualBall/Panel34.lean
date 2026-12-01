/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P34G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P34G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P34G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P34G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `34`

## Motivation

What do the `32` nodes of panel `34` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP34` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP34` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP34`, `inverseBallPanelP34` (one example): the literal is
  `inverseBallPanelSum 34` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P34G0.lean` and `P34G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `34` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP34 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 34 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP34N0, inverseBallFlagP34N1, inverseBallFlagP34N2,
    inverseBallFlagP34N3, inverseBallFlagP34N4, inverseBallFlagP34N5,
    inverseBallFlagP34N6, inverseBallFlagP34N7, inverseBallFlagP34N8,
    inverseBallFlagP34N9, inverseBallFlagP34N10, inverseBallFlagP34N11,
    inverseBallFlagP34N12, inverseBallFlagP34N13, inverseBallFlagP34N14,
    inverseBallFlagP34N15, inverseBallFlagP34N16, inverseBallFlagP34N17,
    inverseBallFlagP34N18, inverseBallFlagP34N19, inverseBallFlagP34N20,
    inverseBallFlagP34N21, inverseBallFlagP34N22, inverseBallFlagP34N23,
    inverseBallFlagP34N24, inverseBallFlagP34N25, inverseBallFlagP34N26,
    inverseBallFlagP34N27, inverseBallFlagP34N28, inverseBallFlagP34N29,
    inverseBallFlagP34N30, inverseBallFlagP34N31]

/-- At all `32` nodes of panel `34` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP34 : ∀ i < 32, inverseBallAbsOk 34 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP34N0).2, (inverseBallP34N1).2, (inverseBallP34N2).2,
    (inverseBallP34N3).2, (inverseBallP34N4).2, (inverseBallP34N5).2,
    (inverseBallP34N6).2, (inverseBallP34N7).2, (inverseBallP34N8).2,
    (inverseBallP34N9).2, (inverseBallP34N10).2, (inverseBallP34N11).2,
    (inverseBallP34N12).2, (inverseBallP34N13).2, (inverseBallP34N14).2,
    (inverseBallP34N15).2, (inverseBallP34N16).2, (inverseBallP34N17).2,
    (inverseBallP34N18).2, (inverseBallP34N19).2, (inverseBallP34N20).2,
    (inverseBallP34N21).2, (inverseBallP34N22).2, (inverseBallP34N23).2,
    (inverseBallP34N24).2, (inverseBallP34N25).2, (inverseBallP34N26).2,
    (inverseBallP34N27).2, (inverseBallP34N28).2, (inverseBallP34N29).2,
    (inverseBallP34N30).2, (inverseBallP34N31).2]

/-- The pair rows of the `32` nodes of panel `34` with the node weights, plus the bias. -/
def inverseBallPanelLitP34 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 34 0 : ℤ) * pairsWide 342 inverseBallLitP34N0 +
      (gramNodeWeight 34 1 : ℤ) * pairsWide 342 inverseBallLitP34N1 +
      (gramNodeWeight 34 2 : ℤ) * pairsWide 342 inverseBallLitP34N2 +
      (gramNodeWeight 34 3 : ℤ) * pairsWide 342 inverseBallLitP34N3 +
      (gramNodeWeight 34 4 : ℤ) * pairsWide 342 inverseBallLitP34N4 +
      (gramNodeWeight 34 5 : ℤ) * pairsWide 342 inverseBallLitP34N5 +
      (gramNodeWeight 34 6 : ℤ) * pairsWide 342 inverseBallLitP34N6 +
      (gramNodeWeight 34 7 : ℤ) * pairsWide 342 inverseBallLitP34N7 +
      (gramNodeWeight 34 8 : ℤ) * pairsWide 342 inverseBallLitP34N8 +
      (gramNodeWeight 34 9 : ℤ) * pairsWide 342 inverseBallLitP34N9 +
      (gramNodeWeight 34 10 : ℤ) * pairsWide 342 inverseBallLitP34N10 +
      (gramNodeWeight 34 11 : ℤ) * pairsWide 342 inverseBallLitP34N11 +
      (gramNodeWeight 34 12 : ℤ) * pairsWide 342 inverseBallLitP34N12 +
      (gramNodeWeight 34 13 : ℤ) * pairsWide 342 inverseBallLitP34N13 +
      (gramNodeWeight 34 14 : ℤ) * pairsWide 342 inverseBallLitP34N14 +
      (gramNodeWeight 34 15 : ℤ) * pairsWide 342 inverseBallLitP34N15 +
      (gramNodeWeight 34 16 : ℤ) * pairsWide 342 inverseBallLitP34N16 +
      (gramNodeWeight 34 17 : ℤ) * pairsWide 342 inverseBallLitP34N17 +
      (gramNodeWeight 34 18 : ℤ) * pairsWide 342 inverseBallLitP34N18 +
      (gramNodeWeight 34 19 : ℤ) * pairsWide 342 inverseBallLitP34N19 +
      (gramNodeWeight 34 20 : ℤ) * pairsWide 342 inverseBallLitP34N20 +
      (gramNodeWeight 34 21 : ℤ) * pairsWide 342 inverseBallLitP34N21 +
      (gramNodeWeight 34 22 : ℤ) * pairsWide 342 inverseBallLitP34N22 +
      (gramNodeWeight 34 23 : ℤ) * pairsWide 342 inverseBallLitP34N23 +
      (gramNodeWeight 34 24 : ℤ) * pairsWide 342 inverseBallLitP34N24 +
      (gramNodeWeight 34 25 : ℤ) * pairsWide 342 inverseBallLitP34N25 +
      (gramNodeWeight 34 26 : ℤ) * pairsWide 342 inverseBallLitP34N26 +
      (gramNodeWeight 34 27 : ℤ) * pairsWide 342 inverseBallLitP34N27 +
      (gramNodeWeight 34 28 : ℤ) * pairsWide 342 inverseBallLitP34N28 +
      (gramNodeWeight 34 29 : ℤ) * pairsWide 342 inverseBallLitP34N29 +
      (gramNodeWeight 34 30 : ℤ) * pairsWide 342 inverseBallLitP34N30 +
      (gramNodeWeight 34 31 : ℤ) * pairsWide 342 inverseBallLitP34N31 +
      zBias 256 342))

/-- The literal of panel `34` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP34 :
    (inverseBallPanelLitP34 : ℤ) = inverseBallPanelSum 34 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP34N0).1, (inverseBallP34N1).1, (inverseBallP34N2).1,
    (inverseBallP34N3).1, (inverseBallP34N4).1, (inverseBallP34N5).1,
    (inverseBallP34N6).1, (inverseBallP34N7).1, (inverseBallP34N8).1,
    (inverseBallP34N9).1, (inverseBallP34N10).1, (inverseBallP34N11).1,
    (inverseBallP34N12).1, (inverseBallP34N13).1, (inverseBallP34N14).1,
    (inverseBallP34N15).1, (inverseBallP34N16).1, (inverseBallP34N17).1,
    (inverseBallP34N18).1, (inverseBallP34N19).1, (inverseBallP34N20).1,
    (inverseBallP34N21).1, (inverseBallP34N22).1, (inverseBallP34N23).1,
    (inverseBallP34N24).1, (inverseBallP34N25).1, (inverseBallP34N26).1,
    (inverseBallP34N27).1, (inverseBallP34N28).1, (inverseBallP34N29).1,
    (inverseBallP34N30).1, (inverseBallP34N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
