/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P26G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P26G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P26G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P26G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `26`

## Motivation

What do the `32` nodes of panel `26` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP26` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP26` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP26`, `inverseBallPanelP26` (one example): the literal is
  `inverseBallPanelSum 26` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P26G0.lean` and `P26G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `26` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP26 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 26 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP26N0, inverseBallFlagP26N1, inverseBallFlagP26N2,
    inverseBallFlagP26N3, inverseBallFlagP26N4, inverseBallFlagP26N5,
    inverseBallFlagP26N6, inverseBallFlagP26N7, inverseBallFlagP26N8,
    inverseBallFlagP26N9, inverseBallFlagP26N10, inverseBallFlagP26N11,
    inverseBallFlagP26N12, inverseBallFlagP26N13, inverseBallFlagP26N14,
    inverseBallFlagP26N15, inverseBallFlagP26N16, inverseBallFlagP26N17,
    inverseBallFlagP26N18, inverseBallFlagP26N19, inverseBallFlagP26N20,
    inverseBallFlagP26N21, inverseBallFlagP26N22, inverseBallFlagP26N23,
    inverseBallFlagP26N24, inverseBallFlagP26N25, inverseBallFlagP26N26,
    inverseBallFlagP26N27, inverseBallFlagP26N28, inverseBallFlagP26N29,
    inverseBallFlagP26N30, inverseBallFlagP26N31]

/-- At all `32` nodes of panel `26` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP26 : ∀ i < 32, inverseBallAbsOk 26 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP26N0).2, (inverseBallP26N1).2, (inverseBallP26N2).2,
    (inverseBallP26N3).2, (inverseBallP26N4).2, (inverseBallP26N5).2,
    (inverseBallP26N6).2, (inverseBallP26N7).2, (inverseBallP26N8).2,
    (inverseBallP26N9).2, (inverseBallP26N10).2, (inverseBallP26N11).2,
    (inverseBallP26N12).2, (inverseBallP26N13).2, (inverseBallP26N14).2,
    (inverseBallP26N15).2, (inverseBallP26N16).2, (inverseBallP26N17).2,
    (inverseBallP26N18).2, (inverseBallP26N19).2, (inverseBallP26N20).2,
    (inverseBallP26N21).2, (inverseBallP26N22).2, (inverseBallP26N23).2,
    (inverseBallP26N24).2, (inverseBallP26N25).2, (inverseBallP26N26).2,
    (inverseBallP26N27).2, (inverseBallP26N28).2, (inverseBallP26N29).2,
    (inverseBallP26N30).2, (inverseBallP26N31).2]

/-- The pair rows of the `32` nodes of panel `26` with the node weights, plus the bias. -/
def inverseBallPanelLitP26 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 26 0 : ℤ) * pairsWide 342 inverseBallLitP26N0 +
      (gramNodeWeight 26 1 : ℤ) * pairsWide 342 inverseBallLitP26N1 +
      (gramNodeWeight 26 2 : ℤ) * pairsWide 342 inverseBallLitP26N2 +
      (gramNodeWeight 26 3 : ℤ) * pairsWide 342 inverseBallLitP26N3 +
      (gramNodeWeight 26 4 : ℤ) * pairsWide 342 inverseBallLitP26N4 +
      (gramNodeWeight 26 5 : ℤ) * pairsWide 342 inverseBallLitP26N5 +
      (gramNodeWeight 26 6 : ℤ) * pairsWide 342 inverseBallLitP26N6 +
      (gramNodeWeight 26 7 : ℤ) * pairsWide 342 inverseBallLitP26N7 +
      (gramNodeWeight 26 8 : ℤ) * pairsWide 342 inverseBallLitP26N8 +
      (gramNodeWeight 26 9 : ℤ) * pairsWide 342 inverseBallLitP26N9 +
      (gramNodeWeight 26 10 : ℤ) * pairsWide 342 inverseBallLitP26N10 +
      (gramNodeWeight 26 11 : ℤ) * pairsWide 342 inverseBallLitP26N11 +
      (gramNodeWeight 26 12 : ℤ) * pairsWide 342 inverseBallLitP26N12 +
      (gramNodeWeight 26 13 : ℤ) * pairsWide 342 inverseBallLitP26N13 +
      (gramNodeWeight 26 14 : ℤ) * pairsWide 342 inverseBallLitP26N14 +
      (gramNodeWeight 26 15 : ℤ) * pairsWide 342 inverseBallLitP26N15 +
      (gramNodeWeight 26 16 : ℤ) * pairsWide 342 inverseBallLitP26N16 +
      (gramNodeWeight 26 17 : ℤ) * pairsWide 342 inverseBallLitP26N17 +
      (gramNodeWeight 26 18 : ℤ) * pairsWide 342 inverseBallLitP26N18 +
      (gramNodeWeight 26 19 : ℤ) * pairsWide 342 inverseBallLitP26N19 +
      (gramNodeWeight 26 20 : ℤ) * pairsWide 342 inverseBallLitP26N20 +
      (gramNodeWeight 26 21 : ℤ) * pairsWide 342 inverseBallLitP26N21 +
      (gramNodeWeight 26 22 : ℤ) * pairsWide 342 inverseBallLitP26N22 +
      (gramNodeWeight 26 23 : ℤ) * pairsWide 342 inverseBallLitP26N23 +
      (gramNodeWeight 26 24 : ℤ) * pairsWide 342 inverseBallLitP26N24 +
      (gramNodeWeight 26 25 : ℤ) * pairsWide 342 inverseBallLitP26N25 +
      (gramNodeWeight 26 26 : ℤ) * pairsWide 342 inverseBallLitP26N26 +
      (gramNodeWeight 26 27 : ℤ) * pairsWide 342 inverseBallLitP26N27 +
      (gramNodeWeight 26 28 : ℤ) * pairsWide 342 inverseBallLitP26N28 +
      (gramNodeWeight 26 29 : ℤ) * pairsWide 342 inverseBallLitP26N29 +
      (gramNodeWeight 26 30 : ℤ) * pairsWide 342 inverseBallLitP26N30 +
      (gramNodeWeight 26 31 : ℤ) * pairsWide 342 inverseBallLitP26N31 +
      zBias 256 342))

/-- The literal of panel `26` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP26 :
    (inverseBallPanelLitP26 : ℤ) = inverseBallPanelSum 26 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP26N0).1, (inverseBallP26N1).1, (inverseBallP26N2).1,
    (inverseBallP26N3).1, (inverseBallP26N4).1, (inverseBallP26N5).1,
    (inverseBallP26N6).1, (inverseBallP26N7).1, (inverseBallP26N8).1,
    (inverseBallP26N9).1, (inverseBallP26N10).1, (inverseBallP26N11).1,
    (inverseBallP26N12).1, (inverseBallP26N13).1, (inverseBallP26N14).1,
    (inverseBallP26N15).1, (inverseBallP26N16).1, (inverseBallP26N17).1,
    (inverseBallP26N18).1, (inverseBallP26N19).1, (inverseBallP26N20).1,
    (inverseBallP26N21).1, (inverseBallP26N22).1, (inverseBallP26N23).1,
    (inverseBallP26N24).1, (inverseBallP26N25).1, (inverseBallP26N26).1,
    (inverseBallP26N27).1, (inverseBallP26N28).1, (inverseBallP26N29).1,
    (inverseBallP26N30).1, (inverseBallP26N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
