/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P23G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P23G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P23G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P23G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `23`

## Motivation

What do the `32` nodes of panel `23` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP23` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP23` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP23`, `inverseBallPanelP23` (one example): the literal is
  `inverseBallPanelSum 23` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P23G0.lean` and `P23G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `23` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP23 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 23 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP23N0, inverseBallFlagP23N1, inverseBallFlagP23N2,
    inverseBallFlagP23N3, inverseBallFlagP23N4, inverseBallFlagP23N5,
    inverseBallFlagP23N6, inverseBallFlagP23N7, inverseBallFlagP23N8,
    inverseBallFlagP23N9, inverseBallFlagP23N10, inverseBallFlagP23N11,
    inverseBallFlagP23N12, inverseBallFlagP23N13, inverseBallFlagP23N14,
    inverseBallFlagP23N15, inverseBallFlagP23N16, inverseBallFlagP23N17,
    inverseBallFlagP23N18, inverseBallFlagP23N19, inverseBallFlagP23N20,
    inverseBallFlagP23N21, inverseBallFlagP23N22, inverseBallFlagP23N23,
    inverseBallFlagP23N24, inverseBallFlagP23N25, inverseBallFlagP23N26,
    inverseBallFlagP23N27, inverseBallFlagP23N28, inverseBallFlagP23N29,
    inverseBallFlagP23N30, inverseBallFlagP23N31]

/-- At all `32` nodes of panel `23` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP23 : ∀ i < 32, inverseBallAbsOk 23 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP23N0).2, (inverseBallP23N1).2, (inverseBallP23N2).2,
    (inverseBallP23N3).2, (inverseBallP23N4).2, (inverseBallP23N5).2,
    (inverseBallP23N6).2, (inverseBallP23N7).2, (inverseBallP23N8).2,
    (inverseBallP23N9).2, (inverseBallP23N10).2, (inverseBallP23N11).2,
    (inverseBallP23N12).2, (inverseBallP23N13).2, (inverseBallP23N14).2,
    (inverseBallP23N15).2, (inverseBallP23N16).2, (inverseBallP23N17).2,
    (inverseBallP23N18).2, (inverseBallP23N19).2, (inverseBallP23N20).2,
    (inverseBallP23N21).2, (inverseBallP23N22).2, (inverseBallP23N23).2,
    (inverseBallP23N24).2, (inverseBallP23N25).2, (inverseBallP23N26).2,
    (inverseBallP23N27).2, (inverseBallP23N28).2, (inverseBallP23N29).2,
    (inverseBallP23N30).2, (inverseBallP23N31).2]

/-- The pair rows of the `32` nodes of panel `23` with the node weights, plus the bias. -/
def inverseBallPanelLitP23 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 23 0 : ℤ) * pairsWide 342 inverseBallLitP23N0 +
      (gramNodeWeight 23 1 : ℤ) * pairsWide 342 inverseBallLitP23N1 +
      (gramNodeWeight 23 2 : ℤ) * pairsWide 342 inverseBallLitP23N2 +
      (gramNodeWeight 23 3 : ℤ) * pairsWide 342 inverseBallLitP23N3 +
      (gramNodeWeight 23 4 : ℤ) * pairsWide 342 inverseBallLitP23N4 +
      (gramNodeWeight 23 5 : ℤ) * pairsWide 342 inverseBallLitP23N5 +
      (gramNodeWeight 23 6 : ℤ) * pairsWide 342 inverseBallLitP23N6 +
      (gramNodeWeight 23 7 : ℤ) * pairsWide 342 inverseBallLitP23N7 +
      (gramNodeWeight 23 8 : ℤ) * pairsWide 342 inverseBallLitP23N8 +
      (gramNodeWeight 23 9 : ℤ) * pairsWide 342 inverseBallLitP23N9 +
      (gramNodeWeight 23 10 : ℤ) * pairsWide 342 inverseBallLitP23N10 +
      (gramNodeWeight 23 11 : ℤ) * pairsWide 342 inverseBallLitP23N11 +
      (gramNodeWeight 23 12 : ℤ) * pairsWide 342 inverseBallLitP23N12 +
      (gramNodeWeight 23 13 : ℤ) * pairsWide 342 inverseBallLitP23N13 +
      (gramNodeWeight 23 14 : ℤ) * pairsWide 342 inverseBallLitP23N14 +
      (gramNodeWeight 23 15 : ℤ) * pairsWide 342 inverseBallLitP23N15 +
      (gramNodeWeight 23 16 : ℤ) * pairsWide 342 inverseBallLitP23N16 +
      (gramNodeWeight 23 17 : ℤ) * pairsWide 342 inverseBallLitP23N17 +
      (gramNodeWeight 23 18 : ℤ) * pairsWide 342 inverseBallLitP23N18 +
      (gramNodeWeight 23 19 : ℤ) * pairsWide 342 inverseBallLitP23N19 +
      (gramNodeWeight 23 20 : ℤ) * pairsWide 342 inverseBallLitP23N20 +
      (gramNodeWeight 23 21 : ℤ) * pairsWide 342 inverseBallLitP23N21 +
      (gramNodeWeight 23 22 : ℤ) * pairsWide 342 inverseBallLitP23N22 +
      (gramNodeWeight 23 23 : ℤ) * pairsWide 342 inverseBallLitP23N23 +
      (gramNodeWeight 23 24 : ℤ) * pairsWide 342 inverseBallLitP23N24 +
      (gramNodeWeight 23 25 : ℤ) * pairsWide 342 inverseBallLitP23N25 +
      (gramNodeWeight 23 26 : ℤ) * pairsWide 342 inverseBallLitP23N26 +
      (gramNodeWeight 23 27 : ℤ) * pairsWide 342 inverseBallLitP23N27 +
      (gramNodeWeight 23 28 : ℤ) * pairsWide 342 inverseBallLitP23N28 +
      (gramNodeWeight 23 29 : ℤ) * pairsWide 342 inverseBallLitP23N29 +
      (gramNodeWeight 23 30 : ℤ) * pairsWide 342 inverseBallLitP23N30 +
      (gramNodeWeight 23 31 : ℤ) * pairsWide 342 inverseBallLitP23N31 +
      zBias 256 342))

/-- The literal of panel `23` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP23 :
    (inverseBallPanelLitP23 : ℤ) = inverseBallPanelSum 23 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP23N0).1, (inverseBallP23N1).1, (inverseBallP23N2).1,
    (inverseBallP23N3).1, (inverseBallP23N4).1, (inverseBallP23N5).1,
    (inverseBallP23N6).1, (inverseBallP23N7).1, (inverseBallP23N8).1,
    (inverseBallP23N9).1, (inverseBallP23N10).1, (inverseBallP23N11).1,
    (inverseBallP23N12).1, (inverseBallP23N13).1, (inverseBallP23N14).1,
    (inverseBallP23N15).1, (inverseBallP23N16).1, (inverseBallP23N17).1,
    (inverseBallP23N18).1, (inverseBallP23N19).1, (inverseBallP23N20).1,
    (inverseBallP23N21).1, (inverseBallP23N22).1, (inverseBallP23N23).1,
    (inverseBallP23N24).1, (inverseBallP23N25).1, (inverseBallP23N26).1,
    (inverseBallP23N27).1, (inverseBallP23N28).1, (inverseBallP23N29).1,
    (inverseBallP23N30).1, (inverseBallP23N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
