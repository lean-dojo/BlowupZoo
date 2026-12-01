/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P38G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P38G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P38G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P38G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `38`

## Motivation

What do the `32` nodes of panel `38` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP38` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP38` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP38`, `inverseBallPanelP38` (one example): the literal is
  `inverseBallPanelSum 38` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P38G0.lean` and `P38G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `38` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP38 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 38 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP38N0, inverseBallFlagP38N1, inverseBallFlagP38N2,
    inverseBallFlagP38N3, inverseBallFlagP38N4, inverseBallFlagP38N5,
    inverseBallFlagP38N6, inverseBallFlagP38N7, inverseBallFlagP38N8,
    inverseBallFlagP38N9, inverseBallFlagP38N10, inverseBallFlagP38N11,
    inverseBallFlagP38N12, inverseBallFlagP38N13, inverseBallFlagP38N14,
    inverseBallFlagP38N15, inverseBallFlagP38N16, inverseBallFlagP38N17,
    inverseBallFlagP38N18, inverseBallFlagP38N19, inverseBallFlagP38N20,
    inverseBallFlagP38N21, inverseBallFlagP38N22, inverseBallFlagP38N23,
    inverseBallFlagP38N24, inverseBallFlagP38N25, inverseBallFlagP38N26,
    inverseBallFlagP38N27, inverseBallFlagP38N28, inverseBallFlagP38N29,
    inverseBallFlagP38N30, inverseBallFlagP38N31]

/-- At all `32` nodes of panel `38` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP38 : ∀ i < 32, inverseBallAbsOk 38 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP38N0).2, (inverseBallP38N1).2, (inverseBallP38N2).2,
    (inverseBallP38N3).2, (inverseBallP38N4).2, (inverseBallP38N5).2,
    (inverseBallP38N6).2, (inverseBallP38N7).2, (inverseBallP38N8).2,
    (inverseBallP38N9).2, (inverseBallP38N10).2, (inverseBallP38N11).2,
    (inverseBallP38N12).2, (inverseBallP38N13).2, (inverseBallP38N14).2,
    (inverseBallP38N15).2, (inverseBallP38N16).2, (inverseBallP38N17).2,
    (inverseBallP38N18).2, (inverseBallP38N19).2, (inverseBallP38N20).2,
    (inverseBallP38N21).2, (inverseBallP38N22).2, (inverseBallP38N23).2,
    (inverseBallP38N24).2, (inverseBallP38N25).2, (inverseBallP38N26).2,
    (inverseBallP38N27).2, (inverseBallP38N28).2, (inverseBallP38N29).2,
    (inverseBallP38N30).2, (inverseBallP38N31).2]

/-- The pair rows of the `32` nodes of panel `38` with the node weights, plus the bias. -/
def inverseBallPanelLitP38 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 38 0 : ℤ) * pairsWide 342 inverseBallLitP38N0 +
      (gramNodeWeight 38 1 : ℤ) * pairsWide 342 inverseBallLitP38N1 +
      (gramNodeWeight 38 2 : ℤ) * pairsWide 342 inverseBallLitP38N2 +
      (gramNodeWeight 38 3 : ℤ) * pairsWide 342 inverseBallLitP38N3 +
      (gramNodeWeight 38 4 : ℤ) * pairsWide 342 inverseBallLitP38N4 +
      (gramNodeWeight 38 5 : ℤ) * pairsWide 342 inverseBallLitP38N5 +
      (gramNodeWeight 38 6 : ℤ) * pairsWide 342 inverseBallLitP38N6 +
      (gramNodeWeight 38 7 : ℤ) * pairsWide 342 inverseBallLitP38N7 +
      (gramNodeWeight 38 8 : ℤ) * pairsWide 342 inverseBallLitP38N8 +
      (gramNodeWeight 38 9 : ℤ) * pairsWide 342 inverseBallLitP38N9 +
      (gramNodeWeight 38 10 : ℤ) * pairsWide 342 inverseBallLitP38N10 +
      (gramNodeWeight 38 11 : ℤ) * pairsWide 342 inverseBallLitP38N11 +
      (gramNodeWeight 38 12 : ℤ) * pairsWide 342 inverseBallLitP38N12 +
      (gramNodeWeight 38 13 : ℤ) * pairsWide 342 inverseBallLitP38N13 +
      (gramNodeWeight 38 14 : ℤ) * pairsWide 342 inverseBallLitP38N14 +
      (gramNodeWeight 38 15 : ℤ) * pairsWide 342 inverseBallLitP38N15 +
      (gramNodeWeight 38 16 : ℤ) * pairsWide 342 inverseBallLitP38N16 +
      (gramNodeWeight 38 17 : ℤ) * pairsWide 342 inverseBallLitP38N17 +
      (gramNodeWeight 38 18 : ℤ) * pairsWide 342 inverseBallLitP38N18 +
      (gramNodeWeight 38 19 : ℤ) * pairsWide 342 inverseBallLitP38N19 +
      (gramNodeWeight 38 20 : ℤ) * pairsWide 342 inverseBallLitP38N20 +
      (gramNodeWeight 38 21 : ℤ) * pairsWide 342 inverseBallLitP38N21 +
      (gramNodeWeight 38 22 : ℤ) * pairsWide 342 inverseBallLitP38N22 +
      (gramNodeWeight 38 23 : ℤ) * pairsWide 342 inverseBallLitP38N23 +
      (gramNodeWeight 38 24 : ℤ) * pairsWide 342 inverseBallLitP38N24 +
      (gramNodeWeight 38 25 : ℤ) * pairsWide 342 inverseBallLitP38N25 +
      (gramNodeWeight 38 26 : ℤ) * pairsWide 342 inverseBallLitP38N26 +
      (gramNodeWeight 38 27 : ℤ) * pairsWide 342 inverseBallLitP38N27 +
      (gramNodeWeight 38 28 : ℤ) * pairsWide 342 inverseBallLitP38N28 +
      (gramNodeWeight 38 29 : ℤ) * pairsWide 342 inverseBallLitP38N29 +
      (gramNodeWeight 38 30 : ℤ) * pairsWide 342 inverseBallLitP38N30 +
      (gramNodeWeight 38 31 : ℤ) * pairsWide 342 inverseBallLitP38N31 +
      zBias 256 342))

/-- The literal of panel `38` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP38 :
    (inverseBallPanelLitP38 : ℤ) = inverseBallPanelSum 38 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP38N0).1, (inverseBallP38N1).1, (inverseBallP38N2).1,
    (inverseBallP38N3).1, (inverseBallP38N4).1, (inverseBallP38N5).1,
    (inverseBallP38N6).1, (inverseBallP38N7).1, (inverseBallP38N8).1,
    (inverseBallP38N9).1, (inverseBallP38N10).1, (inverseBallP38N11).1,
    (inverseBallP38N12).1, (inverseBallP38N13).1, (inverseBallP38N14).1,
    (inverseBallP38N15).1, (inverseBallP38N16).1, (inverseBallP38N17).1,
    (inverseBallP38N18).1, (inverseBallP38N19).1, (inverseBallP38N20).1,
    (inverseBallP38N21).1, (inverseBallP38N22).1, (inverseBallP38N23).1,
    (inverseBallP38N24).1, (inverseBallP38N25).1, (inverseBallP38N26).1,
    (inverseBallP38N27).1, (inverseBallP38N28).1, (inverseBallP38N29).1,
    (inverseBallP38N30).1, (inverseBallP38N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
