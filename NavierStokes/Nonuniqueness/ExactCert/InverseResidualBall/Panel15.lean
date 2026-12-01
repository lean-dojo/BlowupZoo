/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P15G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P15G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P15G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P15G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `15`

## Motivation

What do the `32` nodes of panel `15` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP15` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP15` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP15`, `inverseBallPanelP15` (one example): the literal is
  `inverseBallPanelSum 15` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P15G0.lean` and `P15G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `15` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP15 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 15 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP15N0, inverseBallFlagP15N1, inverseBallFlagP15N2,
    inverseBallFlagP15N3, inverseBallFlagP15N4, inverseBallFlagP15N5,
    inverseBallFlagP15N6, inverseBallFlagP15N7, inverseBallFlagP15N8,
    inverseBallFlagP15N9, inverseBallFlagP15N10, inverseBallFlagP15N11,
    inverseBallFlagP15N12, inverseBallFlagP15N13, inverseBallFlagP15N14,
    inverseBallFlagP15N15, inverseBallFlagP15N16, inverseBallFlagP15N17,
    inverseBallFlagP15N18, inverseBallFlagP15N19, inverseBallFlagP15N20,
    inverseBallFlagP15N21, inverseBallFlagP15N22, inverseBallFlagP15N23,
    inverseBallFlagP15N24, inverseBallFlagP15N25, inverseBallFlagP15N26,
    inverseBallFlagP15N27, inverseBallFlagP15N28, inverseBallFlagP15N29,
    inverseBallFlagP15N30, inverseBallFlagP15N31]

/-- At all `32` nodes of panel `15` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP15 : ∀ i < 32, inverseBallAbsOk 15 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP15N0).2, (inverseBallP15N1).2, (inverseBallP15N2).2,
    (inverseBallP15N3).2, (inverseBallP15N4).2, (inverseBallP15N5).2,
    (inverseBallP15N6).2, (inverseBallP15N7).2, (inverseBallP15N8).2,
    (inverseBallP15N9).2, (inverseBallP15N10).2, (inverseBallP15N11).2,
    (inverseBallP15N12).2, (inverseBallP15N13).2, (inverseBallP15N14).2,
    (inverseBallP15N15).2, (inverseBallP15N16).2, (inverseBallP15N17).2,
    (inverseBallP15N18).2, (inverseBallP15N19).2, (inverseBallP15N20).2,
    (inverseBallP15N21).2, (inverseBallP15N22).2, (inverseBallP15N23).2,
    (inverseBallP15N24).2, (inverseBallP15N25).2, (inverseBallP15N26).2,
    (inverseBallP15N27).2, (inverseBallP15N28).2, (inverseBallP15N29).2,
    (inverseBallP15N30).2, (inverseBallP15N31).2]

/-- The pair rows of the `32` nodes of panel `15` with the node weights, plus the bias. -/
def inverseBallPanelLitP15 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 15 0 : ℤ) * pairsWide 342 inverseBallLitP15N0 +
      (gramNodeWeight 15 1 : ℤ) * pairsWide 342 inverseBallLitP15N1 +
      (gramNodeWeight 15 2 : ℤ) * pairsWide 342 inverseBallLitP15N2 +
      (gramNodeWeight 15 3 : ℤ) * pairsWide 342 inverseBallLitP15N3 +
      (gramNodeWeight 15 4 : ℤ) * pairsWide 342 inverseBallLitP15N4 +
      (gramNodeWeight 15 5 : ℤ) * pairsWide 342 inverseBallLitP15N5 +
      (gramNodeWeight 15 6 : ℤ) * pairsWide 342 inverseBallLitP15N6 +
      (gramNodeWeight 15 7 : ℤ) * pairsWide 342 inverseBallLitP15N7 +
      (gramNodeWeight 15 8 : ℤ) * pairsWide 342 inverseBallLitP15N8 +
      (gramNodeWeight 15 9 : ℤ) * pairsWide 342 inverseBallLitP15N9 +
      (gramNodeWeight 15 10 : ℤ) * pairsWide 342 inverseBallLitP15N10 +
      (gramNodeWeight 15 11 : ℤ) * pairsWide 342 inverseBallLitP15N11 +
      (gramNodeWeight 15 12 : ℤ) * pairsWide 342 inverseBallLitP15N12 +
      (gramNodeWeight 15 13 : ℤ) * pairsWide 342 inverseBallLitP15N13 +
      (gramNodeWeight 15 14 : ℤ) * pairsWide 342 inverseBallLitP15N14 +
      (gramNodeWeight 15 15 : ℤ) * pairsWide 342 inverseBallLitP15N15 +
      (gramNodeWeight 15 16 : ℤ) * pairsWide 342 inverseBallLitP15N16 +
      (gramNodeWeight 15 17 : ℤ) * pairsWide 342 inverseBallLitP15N17 +
      (gramNodeWeight 15 18 : ℤ) * pairsWide 342 inverseBallLitP15N18 +
      (gramNodeWeight 15 19 : ℤ) * pairsWide 342 inverseBallLitP15N19 +
      (gramNodeWeight 15 20 : ℤ) * pairsWide 342 inverseBallLitP15N20 +
      (gramNodeWeight 15 21 : ℤ) * pairsWide 342 inverseBallLitP15N21 +
      (gramNodeWeight 15 22 : ℤ) * pairsWide 342 inverseBallLitP15N22 +
      (gramNodeWeight 15 23 : ℤ) * pairsWide 342 inverseBallLitP15N23 +
      (gramNodeWeight 15 24 : ℤ) * pairsWide 342 inverseBallLitP15N24 +
      (gramNodeWeight 15 25 : ℤ) * pairsWide 342 inverseBallLitP15N25 +
      (gramNodeWeight 15 26 : ℤ) * pairsWide 342 inverseBallLitP15N26 +
      (gramNodeWeight 15 27 : ℤ) * pairsWide 342 inverseBallLitP15N27 +
      (gramNodeWeight 15 28 : ℤ) * pairsWide 342 inverseBallLitP15N28 +
      (gramNodeWeight 15 29 : ℤ) * pairsWide 342 inverseBallLitP15N29 +
      (gramNodeWeight 15 30 : ℤ) * pairsWide 342 inverseBallLitP15N30 +
      (gramNodeWeight 15 31 : ℤ) * pairsWide 342 inverseBallLitP15N31 +
      zBias 256 342))

/-- The literal of panel `15` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP15 :
    (inverseBallPanelLitP15 : ℤ) = inverseBallPanelSum 15 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP15N0).1, (inverseBallP15N1).1, (inverseBallP15N2).1,
    (inverseBallP15N3).1, (inverseBallP15N4).1, (inverseBallP15N5).1,
    (inverseBallP15N6).1, (inverseBallP15N7).1, (inverseBallP15N8).1,
    (inverseBallP15N9).1, (inverseBallP15N10).1, (inverseBallP15N11).1,
    (inverseBallP15N12).1, (inverseBallP15N13).1, (inverseBallP15N14).1,
    (inverseBallP15N15).1, (inverseBallP15N16).1, (inverseBallP15N17).1,
    (inverseBallP15N18).1, (inverseBallP15N19).1, (inverseBallP15N20).1,
    (inverseBallP15N21).1, (inverseBallP15N22).1, (inverseBallP15N23).1,
    (inverseBallP15N24).1, (inverseBallP15N25).1, (inverseBallP15N26).1,
    (inverseBallP15N27).1, (inverseBallP15N28).1, (inverseBallP15N29).1,
    (inverseBallP15N30).1, (inverseBallP15N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
