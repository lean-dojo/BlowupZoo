/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P4G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P4G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P4G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P4G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `4`

## Motivation

What do the `32` nodes of panel `4` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP4` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP4` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP4`, `inverseBallPanelP4` (one example): the literal is
  `inverseBallPanelSum 4` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P4G0.lean` and `P4G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `4` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP4 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 4 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP4N0, inverseBallFlagP4N1, inverseBallFlagP4N2,
    inverseBallFlagP4N3, inverseBallFlagP4N4, inverseBallFlagP4N5,
    inverseBallFlagP4N6, inverseBallFlagP4N7, inverseBallFlagP4N8,
    inverseBallFlagP4N9, inverseBallFlagP4N10, inverseBallFlagP4N11,
    inverseBallFlagP4N12, inverseBallFlagP4N13, inverseBallFlagP4N14,
    inverseBallFlagP4N15, inverseBallFlagP4N16, inverseBallFlagP4N17,
    inverseBallFlagP4N18, inverseBallFlagP4N19, inverseBallFlagP4N20,
    inverseBallFlagP4N21, inverseBallFlagP4N22, inverseBallFlagP4N23,
    inverseBallFlagP4N24, inverseBallFlagP4N25, inverseBallFlagP4N26,
    inverseBallFlagP4N27, inverseBallFlagP4N28, inverseBallFlagP4N29,
    inverseBallFlagP4N30, inverseBallFlagP4N31]

/-- At all `32` nodes of panel `4` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP4 : ∀ i < 32, inverseBallAbsOk 4 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP4N0).2, (inverseBallP4N1).2, (inverseBallP4N2).2,
    (inverseBallP4N3).2, (inverseBallP4N4).2, (inverseBallP4N5).2,
    (inverseBallP4N6).2, (inverseBallP4N7).2, (inverseBallP4N8).2,
    (inverseBallP4N9).2, (inverseBallP4N10).2, (inverseBallP4N11).2,
    (inverseBallP4N12).2, (inverseBallP4N13).2, (inverseBallP4N14).2,
    (inverseBallP4N15).2, (inverseBallP4N16).2, (inverseBallP4N17).2,
    (inverseBallP4N18).2, (inverseBallP4N19).2, (inverseBallP4N20).2,
    (inverseBallP4N21).2, (inverseBallP4N22).2, (inverseBallP4N23).2,
    (inverseBallP4N24).2, (inverseBallP4N25).2, (inverseBallP4N26).2,
    (inverseBallP4N27).2, (inverseBallP4N28).2, (inverseBallP4N29).2,
    (inverseBallP4N30).2, (inverseBallP4N31).2]

/-- The pair rows of the `32` nodes of panel `4` with the node weights, plus the bias. -/
def inverseBallPanelLitP4 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 4 0 : ℤ) * pairsWide 342 inverseBallLitP4N0 +
      (gramNodeWeight 4 1 : ℤ) * pairsWide 342 inverseBallLitP4N1 +
      (gramNodeWeight 4 2 : ℤ) * pairsWide 342 inverseBallLitP4N2 +
      (gramNodeWeight 4 3 : ℤ) * pairsWide 342 inverseBallLitP4N3 +
      (gramNodeWeight 4 4 : ℤ) * pairsWide 342 inverseBallLitP4N4 +
      (gramNodeWeight 4 5 : ℤ) * pairsWide 342 inverseBallLitP4N5 +
      (gramNodeWeight 4 6 : ℤ) * pairsWide 342 inverseBallLitP4N6 +
      (gramNodeWeight 4 7 : ℤ) * pairsWide 342 inverseBallLitP4N7 +
      (gramNodeWeight 4 8 : ℤ) * pairsWide 342 inverseBallLitP4N8 +
      (gramNodeWeight 4 9 : ℤ) * pairsWide 342 inverseBallLitP4N9 +
      (gramNodeWeight 4 10 : ℤ) * pairsWide 342 inverseBallLitP4N10 +
      (gramNodeWeight 4 11 : ℤ) * pairsWide 342 inverseBallLitP4N11 +
      (gramNodeWeight 4 12 : ℤ) * pairsWide 342 inverseBallLitP4N12 +
      (gramNodeWeight 4 13 : ℤ) * pairsWide 342 inverseBallLitP4N13 +
      (gramNodeWeight 4 14 : ℤ) * pairsWide 342 inverseBallLitP4N14 +
      (gramNodeWeight 4 15 : ℤ) * pairsWide 342 inverseBallLitP4N15 +
      (gramNodeWeight 4 16 : ℤ) * pairsWide 342 inverseBallLitP4N16 +
      (gramNodeWeight 4 17 : ℤ) * pairsWide 342 inverseBallLitP4N17 +
      (gramNodeWeight 4 18 : ℤ) * pairsWide 342 inverseBallLitP4N18 +
      (gramNodeWeight 4 19 : ℤ) * pairsWide 342 inverseBallLitP4N19 +
      (gramNodeWeight 4 20 : ℤ) * pairsWide 342 inverseBallLitP4N20 +
      (gramNodeWeight 4 21 : ℤ) * pairsWide 342 inverseBallLitP4N21 +
      (gramNodeWeight 4 22 : ℤ) * pairsWide 342 inverseBallLitP4N22 +
      (gramNodeWeight 4 23 : ℤ) * pairsWide 342 inverseBallLitP4N23 +
      (gramNodeWeight 4 24 : ℤ) * pairsWide 342 inverseBallLitP4N24 +
      (gramNodeWeight 4 25 : ℤ) * pairsWide 342 inverseBallLitP4N25 +
      (gramNodeWeight 4 26 : ℤ) * pairsWide 342 inverseBallLitP4N26 +
      (gramNodeWeight 4 27 : ℤ) * pairsWide 342 inverseBallLitP4N27 +
      (gramNodeWeight 4 28 : ℤ) * pairsWide 342 inverseBallLitP4N28 +
      (gramNodeWeight 4 29 : ℤ) * pairsWide 342 inverseBallLitP4N29 +
      (gramNodeWeight 4 30 : ℤ) * pairsWide 342 inverseBallLitP4N30 +
      (gramNodeWeight 4 31 : ℤ) * pairsWide 342 inverseBallLitP4N31 +
      zBias 256 342))

/-- The literal of panel `4` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP4 :
    (inverseBallPanelLitP4 : ℤ) = inverseBallPanelSum 4 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP4N0).1, (inverseBallP4N1).1, (inverseBallP4N2).1,
    (inverseBallP4N3).1, (inverseBallP4N4).1, (inverseBallP4N5).1,
    (inverseBallP4N6).1, (inverseBallP4N7).1, (inverseBallP4N8).1,
    (inverseBallP4N9).1, (inverseBallP4N10).1, (inverseBallP4N11).1,
    (inverseBallP4N12).1, (inverseBallP4N13).1, (inverseBallP4N14).1,
    (inverseBallP4N15).1, (inverseBallP4N16).1, (inverseBallP4N17).1,
    (inverseBallP4N18).1, (inverseBallP4N19).1, (inverseBallP4N20).1,
    (inverseBallP4N21).1, (inverseBallP4N22).1, (inverseBallP4N23).1,
    (inverseBallP4N24).1, (inverseBallP4N25).1, (inverseBallP4N26).1,
    (inverseBallP4N27).1, (inverseBallP4N28).1, (inverseBallP4N29).1,
    (inverseBallP4N30).1, (inverseBallP4N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
