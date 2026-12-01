/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P36G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P36G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P36G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P36G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `36`

## Motivation

What do the `32` nodes of panel `36` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP36` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP36` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP36`, `inverseBallPanelP36` (one example): the literal is
  `inverseBallPanelSum 36` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P36G0.lean` and `P36G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `36` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP36 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 36 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP36N0, inverseBallFlagP36N1, inverseBallFlagP36N2,
    inverseBallFlagP36N3, inverseBallFlagP36N4, inverseBallFlagP36N5,
    inverseBallFlagP36N6, inverseBallFlagP36N7, inverseBallFlagP36N8,
    inverseBallFlagP36N9, inverseBallFlagP36N10, inverseBallFlagP36N11,
    inverseBallFlagP36N12, inverseBallFlagP36N13, inverseBallFlagP36N14,
    inverseBallFlagP36N15, inverseBallFlagP36N16, inverseBallFlagP36N17,
    inverseBallFlagP36N18, inverseBallFlagP36N19, inverseBallFlagP36N20,
    inverseBallFlagP36N21, inverseBallFlagP36N22, inverseBallFlagP36N23,
    inverseBallFlagP36N24, inverseBallFlagP36N25, inverseBallFlagP36N26,
    inverseBallFlagP36N27, inverseBallFlagP36N28, inverseBallFlagP36N29,
    inverseBallFlagP36N30, inverseBallFlagP36N31]

/-- At all `32` nodes of panel `36` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP36 : ∀ i < 32, inverseBallAbsOk 36 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP36N0).2, (inverseBallP36N1).2, (inverseBallP36N2).2,
    (inverseBallP36N3).2, (inverseBallP36N4).2, (inverseBallP36N5).2,
    (inverseBallP36N6).2, (inverseBallP36N7).2, (inverseBallP36N8).2,
    (inverseBallP36N9).2, (inverseBallP36N10).2, (inverseBallP36N11).2,
    (inverseBallP36N12).2, (inverseBallP36N13).2, (inverseBallP36N14).2,
    (inverseBallP36N15).2, (inverseBallP36N16).2, (inverseBallP36N17).2,
    (inverseBallP36N18).2, (inverseBallP36N19).2, (inverseBallP36N20).2,
    (inverseBallP36N21).2, (inverseBallP36N22).2, (inverseBallP36N23).2,
    (inverseBallP36N24).2, (inverseBallP36N25).2, (inverseBallP36N26).2,
    (inverseBallP36N27).2, (inverseBallP36N28).2, (inverseBallP36N29).2,
    (inverseBallP36N30).2, (inverseBallP36N31).2]

/-- The pair rows of the `32` nodes of panel `36` with the node weights, plus the bias. -/
def inverseBallPanelLitP36 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 36 0 : ℤ) * pairsWide 342 inverseBallLitP36N0 +
      (gramNodeWeight 36 1 : ℤ) * pairsWide 342 inverseBallLitP36N1 +
      (gramNodeWeight 36 2 : ℤ) * pairsWide 342 inverseBallLitP36N2 +
      (gramNodeWeight 36 3 : ℤ) * pairsWide 342 inverseBallLitP36N3 +
      (gramNodeWeight 36 4 : ℤ) * pairsWide 342 inverseBallLitP36N4 +
      (gramNodeWeight 36 5 : ℤ) * pairsWide 342 inverseBallLitP36N5 +
      (gramNodeWeight 36 6 : ℤ) * pairsWide 342 inverseBallLitP36N6 +
      (gramNodeWeight 36 7 : ℤ) * pairsWide 342 inverseBallLitP36N7 +
      (gramNodeWeight 36 8 : ℤ) * pairsWide 342 inverseBallLitP36N8 +
      (gramNodeWeight 36 9 : ℤ) * pairsWide 342 inverseBallLitP36N9 +
      (gramNodeWeight 36 10 : ℤ) * pairsWide 342 inverseBallLitP36N10 +
      (gramNodeWeight 36 11 : ℤ) * pairsWide 342 inverseBallLitP36N11 +
      (gramNodeWeight 36 12 : ℤ) * pairsWide 342 inverseBallLitP36N12 +
      (gramNodeWeight 36 13 : ℤ) * pairsWide 342 inverseBallLitP36N13 +
      (gramNodeWeight 36 14 : ℤ) * pairsWide 342 inverseBallLitP36N14 +
      (gramNodeWeight 36 15 : ℤ) * pairsWide 342 inverseBallLitP36N15 +
      (gramNodeWeight 36 16 : ℤ) * pairsWide 342 inverseBallLitP36N16 +
      (gramNodeWeight 36 17 : ℤ) * pairsWide 342 inverseBallLitP36N17 +
      (gramNodeWeight 36 18 : ℤ) * pairsWide 342 inverseBallLitP36N18 +
      (gramNodeWeight 36 19 : ℤ) * pairsWide 342 inverseBallLitP36N19 +
      (gramNodeWeight 36 20 : ℤ) * pairsWide 342 inverseBallLitP36N20 +
      (gramNodeWeight 36 21 : ℤ) * pairsWide 342 inverseBallLitP36N21 +
      (gramNodeWeight 36 22 : ℤ) * pairsWide 342 inverseBallLitP36N22 +
      (gramNodeWeight 36 23 : ℤ) * pairsWide 342 inverseBallLitP36N23 +
      (gramNodeWeight 36 24 : ℤ) * pairsWide 342 inverseBallLitP36N24 +
      (gramNodeWeight 36 25 : ℤ) * pairsWide 342 inverseBallLitP36N25 +
      (gramNodeWeight 36 26 : ℤ) * pairsWide 342 inverseBallLitP36N26 +
      (gramNodeWeight 36 27 : ℤ) * pairsWide 342 inverseBallLitP36N27 +
      (gramNodeWeight 36 28 : ℤ) * pairsWide 342 inverseBallLitP36N28 +
      (gramNodeWeight 36 29 : ℤ) * pairsWide 342 inverseBallLitP36N29 +
      (gramNodeWeight 36 30 : ℤ) * pairsWide 342 inverseBallLitP36N30 +
      (gramNodeWeight 36 31 : ℤ) * pairsWide 342 inverseBallLitP36N31 +
      zBias 256 342))

/-- The literal of panel `36` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP36 :
    (inverseBallPanelLitP36 : ℤ) = inverseBallPanelSum 36 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP36N0).1, (inverseBallP36N1).1, (inverseBallP36N2).1,
    (inverseBallP36N3).1, (inverseBallP36N4).1, (inverseBallP36N5).1,
    (inverseBallP36N6).1, (inverseBallP36N7).1, (inverseBallP36N8).1,
    (inverseBallP36N9).1, (inverseBallP36N10).1, (inverseBallP36N11).1,
    (inverseBallP36N12).1, (inverseBallP36N13).1, (inverseBallP36N14).1,
    (inverseBallP36N15).1, (inverseBallP36N16).1, (inverseBallP36N17).1,
    (inverseBallP36N18).1, (inverseBallP36N19).1, (inverseBallP36N20).1,
    (inverseBallP36N21).1, (inverseBallP36N22).1, (inverseBallP36N23).1,
    (inverseBallP36N24).1, (inverseBallP36N25).1, (inverseBallP36N26).1,
    (inverseBallP36N27).1, (inverseBallP36N28).1, (inverseBallP36N29).1,
    (inverseBallP36N30).1, (inverseBallP36N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
