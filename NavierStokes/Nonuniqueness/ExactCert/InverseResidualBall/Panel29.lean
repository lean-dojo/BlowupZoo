/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P29G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P29G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P29G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P29G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `29`

## Motivation

What do the `32` nodes of panel `29` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP29` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP29` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP29`, `inverseBallPanelP29` (one example): the literal is
  `inverseBallPanelSum 29` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P29G0.lean` and `P29G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `29` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP29 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 29 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP29N0, inverseBallFlagP29N1, inverseBallFlagP29N2,
    inverseBallFlagP29N3, inverseBallFlagP29N4, inverseBallFlagP29N5,
    inverseBallFlagP29N6, inverseBallFlagP29N7, inverseBallFlagP29N8,
    inverseBallFlagP29N9, inverseBallFlagP29N10, inverseBallFlagP29N11,
    inverseBallFlagP29N12, inverseBallFlagP29N13, inverseBallFlagP29N14,
    inverseBallFlagP29N15, inverseBallFlagP29N16, inverseBallFlagP29N17,
    inverseBallFlagP29N18, inverseBallFlagP29N19, inverseBallFlagP29N20,
    inverseBallFlagP29N21, inverseBallFlagP29N22, inverseBallFlagP29N23,
    inverseBallFlagP29N24, inverseBallFlagP29N25, inverseBallFlagP29N26,
    inverseBallFlagP29N27, inverseBallFlagP29N28, inverseBallFlagP29N29,
    inverseBallFlagP29N30, inverseBallFlagP29N31]

/-- At all `32` nodes of panel `29` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP29 : ∀ i < 32, inverseBallAbsOk 29 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP29N0).2, (inverseBallP29N1).2, (inverseBallP29N2).2,
    (inverseBallP29N3).2, (inverseBallP29N4).2, (inverseBallP29N5).2,
    (inverseBallP29N6).2, (inverseBallP29N7).2, (inverseBallP29N8).2,
    (inverseBallP29N9).2, (inverseBallP29N10).2, (inverseBallP29N11).2,
    (inverseBallP29N12).2, (inverseBallP29N13).2, (inverseBallP29N14).2,
    (inverseBallP29N15).2, (inverseBallP29N16).2, (inverseBallP29N17).2,
    (inverseBallP29N18).2, (inverseBallP29N19).2, (inverseBallP29N20).2,
    (inverseBallP29N21).2, (inverseBallP29N22).2, (inverseBallP29N23).2,
    (inverseBallP29N24).2, (inverseBallP29N25).2, (inverseBallP29N26).2,
    (inverseBallP29N27).2, (inverseBallP29N28).2, (inverseBallP29N29).2,
    (inverseBallP29N30).2, (inverseBallP29N31).2]

/-- The pair rows of the `32` nodes of panel `29` with the node weights, plus the bias. -/
def inverseBallPanelLitP29 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 29 0 : ℤ) * pairsWide 342 inverseBallLitP29N0 +
      (gramNodeWeight 29 1 : ℤ) * pairsWide 342 inverseBallLitP29N1 +
      (gramNodeWeight 29 2 : ℤ) * pairsWide 342 inverseBallLitP29N2 +
      (gramNodeWeight 29 3 : ℤ) * pairsWide 342 inverseBallLitP29N3 +
      (gramNodeWeight 29 4 : ℤ) * pairsWide 342 inverseBallLitP29N4 +
      (gramNodeWeight 29 5 : ℤ) * pairsWide 342 inverseBallLitP29N5 +
      (gramNodeWeight 29 6 : ℤ) * pairsWide 342 inverseBallLitP29N6 +
      (gramNodeWeight 29 7 : ℤ) * pairsWide 342 inverseBallLitP29N7 +
      (gramNodeWeight 29 8 : ℤ) * pairsWide 342 inverseBallLitP29N8 +
      (gramNodeWeight 29 9 : ℤ) * pairsWide 342 inverseBallLitP29N9 +
      (gramNodeWeight 29 10 : ℤ) * pairsWide 342 inverseBallLitP29N10 +
      (gramNodeWeight 29 11 : ℤ) * pairsWide 342 inverseBallLitP29N11 +
      (gramNodeWeight 29 12 : ℤ) * pairsWide 342 inverseBallLitP29N12 +
      (gramNodeWeight 29 13 : ℤ) * pairsWide 342 inverseBallLitP29N13 +
      (gramNodeWeight 29 14 : ℤ) * pairsWide 342 inverseBallLitP29N14 +
      (gramNodeWeight 29 15 : ℤ) * pairsWide 342 inverseBallLitP29N15 +
      (gramNodeWeight 29 16 : ℤ) * pairsWide 342 inverseBallLitP29N16 +
      (gramNodeWeight 29 17 : ℤ) * pairsWide 342 inverseBallLitP29N17 +
      (gramNodeWeight 29 18 : ℤ) * pairsWide 342 inverseBallLitP29N18 +
      (gramNodeWeight 29 19 : ℤ) * pairsWide 342 inverseBallLitP29N19 +
      (gramNodeWeight 29 20 : ℤ) * pairsWide 342 inverseBallLitP29N20 +
      (gramNodeWeight 29 21 : ℤ) * pairsWide 342 inverseBallLitP29N21 +
      (gramNodeWeight 29 22 : ℤ) * pairsWide 342 inverseBallLitP29N22 +
      (gramNodeWeight 29 23 : ℤ) * pairsWide 342 inverseBallLitP29N23 +
      (gramNodeWeight 29 24 : ℤ) * pairsWide 342 inverseBallLitP29N24 +
      (gramNodeWeight 29 25 : ℤ) * pairsWide 342 inverseBallLitP29N25 +
      (gramNodeWeight 29 26 : ℤ) * pairsWide 342 inverseBallLitP29N26 +
      (gramNodeWeight 29 27 : ℤ) * pairsWide 342 inverseBallLitP29N27 +
      (gramNodeWeight 29 28 : ℤ) * pairsWide 342 inverseBallLitP29N28 +
      (gramNodeWeight 29 29 : ℤ) * pairsWide 342 inverseBallLitP29N29 +
      (gramNodeWeight 29 30 : ℤ) * pairsWide 342 inverseBallLitP29N30 +
      (gramNodeWeight 29 31 : ℤ) * pairsWide 342 inverseBallLitP29N31 +
      zBias 256 342))

/-- The literal of panel `29` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP29 :
    (inverseBallPanelLitP29 : ℤ) = inverseBallPanelSum 29 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP29N0).1, (inverseBallP29N1).1, (inverseBallP29N2).1,
    (inverseBallP29N3).1, (inverseBallP29N4).1, (inverseBallP29N5).1,
    (inverseBallP29N6).1, (inverseBallP29N7).1, (inverseBallP29N8).1,
    (inverseBallP29N9).1, (inverseBallP29N10).1, (inverseBallP29N11).1,
    (inverseBallP29N12).1, (inverseBallP29N13).1, (inverseBallP29N14).1,
    (inverseBallP29N15).1, (inverseBallP29N16).1, (inverseBallP29N17).1,
    (inverseBallP29N18).1, (inverseBallP29N19).1, (inverseBallP29N20).1,
    (inverseBallP29N21).1, (inverseBallP29N22).1, (inverseBallP29N23).1,
    (inverseBallP29N24).1, (inverseBallP29N25).1, (inverseBallP29N26).1,
    (inverseBallP29N27).1, (inverseBallP29N28).1, (inverseBallP29N29).1,
    (inverseBallP29N30).1, (inverseBallP29N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
