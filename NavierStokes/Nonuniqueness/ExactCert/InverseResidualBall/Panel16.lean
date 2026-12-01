/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P16G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P16G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P16G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P16G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `16`

## Motivation

What do the `32` nodes of panel `16` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP16` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP16` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP16`, `inverseBallPanelP16` (one example): the literal is
  `inverseBallPanelSum 16` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P16G0.lean` and `P16G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `16` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP16 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 16 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP16N0, inverseBallFlagP16N1, inverseBallFlagP16N2,
    inverseBallFlagP16N3, inverseBallFlagP16N4, inverseBallFlagP16N5,
    inverseBallFlagP16N6, inverseBallFlagP16N7, inverseBallFlagP16N8,
    inverseBallFlagP16N9, inverseBallFlagP16N10, inverseBallFlagP16N11,
    inverseBallFlagP16N12, inverseBallFlagP16N13, inverseBallFlagP16N14,
    inverseBallFlagP16N15, inverseBallFlagP16N16, inverseBallFlagP16N17,
    inverseBallFlagP16N18, inverseBallFlagP16N19, inverseBallFlagP16N20,
    inverseBallFlagP16N21, inverseBallFlagP16N22, inverseBallFlagP16N23,
    inverseBallFlagP16N24, inverseBallFlagP16N25, inverseBallFlagP16N26,
    inverseBallFlagP16N27, inverseBallFlagP16N28, inverseBallFlagP16N29,
    inverseBallFlagP16N30, inverseBallFlagP16N31]

/-- At all `32` nodes of panel `16` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP16 : ∀ i < 32, inverseBallAbsOk 16 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP16N0).2, (inverseBallP16N1).2, (inverseBallP16N2).2,
    (inverseBallP16N3).2, (inverseBallP16N4).2, (inverseBallP16N5).2,
    (inverseBallP16N6).2, (inverseBallP16N7).2, (inverseBallP16N8).2,
    (inverseBallP16N9).2, (inverseBallP16N10).2, (inverseBallP16N11).2,
    (inverseBallP16N12).2, (inverseBallP16N13).2, (inverseBallP16N14).2,
    (inverseBallP16N15).2, (inverseBallP16N16).2, (inverseBallP16N17).2,
    (inverseBallP16N18).2, (inverseBallP16N19).2, (inverseBallP16N20).2,
    (inverseBallP16N21).2, (inverseBallP16N22).2, (inverseBallP16N23).2,
    (inverseBallP16N24).2, (inverseBallP16N25).2, (inverseBallP16N26).2,
    (inverseBallP16N27).2, (inverseBallP16N28).2, (inverseBallP16N29).2,
    (inverseBallP16N30).2, (inverseBallP16N31).2]

/-- The pair rows of the `32` nodes of panel `16` with the node weights, plus the bias. -/
def inverseBallPanelLitP16 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 16 0 : ℤ) * pairsWide 342 inverseBallLitP16N0 +
      (gramNodeWeight 16 1 : ℤ) * pairsWide 342 inverseBallLitP16N1 +
      (gramNodeWeight 16 2 : ℤ) * pairsWide 342 inverseBallLitP16N2 +
      (gramNodeWeight 16 3 : ℤ) * pairsWide 342 inverseBallLitP16N3 +
      (gramNodeWeight 16 4 : ℤ) * pairsWide 342 inverseBallLitP16N4 +
      (gramNodeWeight 16 5 : ℤ) * pairsWide 342 inverseBallLitP16N5 +
      (gramNodeWeight 16 6 : ℤ) * pairsWide 342 inverseBallLitP16N6 +
      (gramNodeWeight 16 7 : ℤ) * pairsWide 342 inverseBallLitP16N7 +
      (gramNodeWeight 16 8 : ℤ) * pairsWide 342 inverseBallLitP16N8 +
      (gramNodeWeight 16 9 : ℤ) * pairsWide 342 inverseBallLitP16N9 +
      (gramNodeWeight 16 10 : ℤ) * pairsWide 342 inverseBallLitP16N10 +
      (gramNodeWeight 16 11 : ℤ) * pairsWide 342 inverseBallLitP16N11 +
      (gramNodeWeight 16 12 : ℤ) * pairsWide 342 inverseBallLitP16N12 +
      (gramNodeWeight 16 13 : ℤ) * pairsWide 342 inverseBallLitP16N13 +
      (gramNodeWeight 16 14 : ℤ) * pairsWide 342 inverseBallLitP16N14 +
      (gramNodeWeight 16 15 : ℤ) * pairsWide 342 inverseBallLitP16N15 +
      (gramNodeWeight 16 16 : ℤ) * pairsWide 342 inverseBallLitP16N16 +
      (gramNodeWeight 16 17 : ℤ) * pairsWide 342 inverseBallLitP16N17 +
      (gramNodeWeight 16 18 : ℤ) * pairsWide 342 inverseBallLitP16N18 +
      (gramNodeWeight 16 19 : ℤ) * pairsWide 342 inverseBallLitP16N19 +
      (gramNodeWeight 16 20 : ℤ) * pairsWide 342 inverseBallLitP16N20 +
      (gramNodeWeight 16 21 : ℤ) * pairsWide 342 inverseBallLitP16N21 +
      (gramNodeWeight 16 22 : ℤ) * pairsWide 342 inverseBallLitP16N22 +
      (gramNodeWeight 16 23 : ℤ) * pairsWide 342 inverseBallLitP16N23 +
      (gramNodeWeight 16 24 : ℤ) * pairsWide 342 inverseBallLitP16N24 +
      (gramNodeWeight 16 25 : ℤ) * pairsWide 342 inverseBallLitP16N25 +
      (gramNodeWeight 16 26 : ℤ) * pairsWide 342 inverseBallLitP16N26 +
      (gramNodeWeight 16 27 : ℤ) * pairsWide 342 inverseBallLitP16N27 +
      (gramNodeWeight 16 28 : ℤ) * pairsWide 342 inverseBallLitP16N28 +
      (gramNodeWeight 16 29 : ℤ) * pairsWide 342 inverseBallLitP16N29 +
      (gramNodeWeight 16 30 : ℤ) * pairsWide 342 inverseBallLitP16N30 +
      (gramNodeWeight 16 31 : ℤ) * pairsWide 342 inverseBallLitP16N31 +
      zBias 256 342))

/-- The literal of panel `16` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP16 :
    (inverseBallPanelLitP16 : ℤ) = inverseBallPanelSum 16 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP16N0).1, (inverseBallP16N1).1, (inverseBallP16N2).1,
    (inverseBallP16N3).1, (inverseBallP16N4).1, (inverseBallP16N5).1,
    (inverseBallP16N6).1, (inverseBallP16N7).1, (inverseBallP16N8).1,
    (inverseBallP16N9).1, (inverseBallP16N10).1, (inverseBallP16N11).1,
    (inverseBallP16N12).1, (inverseBallP16N13).1, (inverseBallP16N14).1,
    (inverseBallP16N15).1, (inverseBallP16N16).1, (inverseBallP16N17).1,
    (inverseBallP16N18).1, (inverseBallP16N19).1, (inverseBallP16N20).1,
    (inverseBallP16N21).1, (inverseBallP16N22).1, (inverseBallP16N23).1,
    (inverseBallP16N24).1, (inverseBallP16N25).1, (inverseBallP16N26).1,
    (inverseBallP16N27).1, (inverseBallP16N28).1, (inverseBallP16N29).1,
    (inverseBallP16N30).1, (inverseBallP16N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
