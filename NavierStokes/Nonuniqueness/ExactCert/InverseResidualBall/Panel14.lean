/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P14G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P14G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P14G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P14G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `14`

## Motivation

What do the `32` nodes of panel `14` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP14` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP14` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP14`, `inverseBallPanelP14` (one example): the literal is
  `inverseBallPanelSum 14` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P14G0.lean` and `P14G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `14` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP14 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 14 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP14N0, inverseBallFlagP14N1, inverseBallFlagP14N2,
    inverseBallFlagP14N3, inverseBallFlagP14N4, inverseBallFlagP14N5,
    inverseBallFlagP14N6, inverseBallFlagP14N7, inverseBallFlagP14N8,
    inverseBallFlagP14N9, inverseBallFlagP14N10, inverseBallFlagP14N11,
    inverseBallFlagP14N12, inverseBallFlagP14N13, inverseBallFlagP14N14,
    inverseBallFlagP14N15, inverseBallFlagP14N16, inverseBallFlagP14N17,
    inverseBallFlagP14N18, inverseBallFlagP14N19, inverseBallFlagP14N20,
    inverseBallFlagP14N21, inverseBallFlagP14N22, inverseBallFlagP14N23,
    inverseBallFlagP14N24, inverseBallFlagP14N25, inverseBallFlagP14N26,
    inverseBallFlagP14N27, inverseBallFlagP14N28, inverseBallFlagP14N29,
    inverseBallFlagP14N30, inverseBallFlagP14N31]

/-- At all `32` nodes of panel `14` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP14 : ∀ i < 32, inverseBallAbsOk 14 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP14N0).2, (inverseBallP14N1).2, (inverseBallP14N2).2,
    (inverseBallP14N3).2, (inverseBallP14N4).2, (inverseBallP14N5).2,
    (inverseBallP14N6).2, (inverseBallP14N7).2, (inverseBallP14N8).2,
    (inverseBallP14N9).2, (inverseBallP14N10).2, (inverseBallP14N11).2,
    (inverseBallP14N12).2, (inverseBallP14N13).2, (inverseBallP14N14).2,
    (inverseBallP14N15).2, (inverseBallP14N16).2, (inverseBallP14N17).2,
    (inverseBallP14N18).2, (inverseBallP14N19).2, (inverseBallP14N20).2,
    (inverseBallP14N21).2, (inverseBallP14N22).2, (inverseBallP14N23).2,
    (inverseBallP14N24).2, (inverseBallP14N25).2, (inverseBallP14N26).2,
    (inverseBallP14N27).2, (inverseBallP14N28).2, (inverseBallP14N29).2,
    (inverseBallP14N30).2, (inverseBallP14N31).2]

/-- The pair rows of the `32` nodes of panel `14` with the node weights, plus the bias. -/
def inverseBallPanelLitP14 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 14 0 : ℤ) * pairsWide 342 inverseBallLitP14N0 +
      (gramNodeWeight 14 1 : ℤ) * pairsWide 342 inverseBallLitP14N1 +
      (gramNodeWeight 14 2 : ℤ) * pairsWide 342 inverseBallLitP14N2 +
      (gramNodeWeight 14 3 : ℤ) * pairsWide 342 inverseBallLitP14N3 +
      (gramNodeWeight 14 4 : ℤ) * pairsWide 342 inverseBallLitP14N4 +
      (gramNodeWeight 14 5 : ℤ) * pairsWide 342 inverseBallLitP14N5 +
      (gramNodeWeight 14 6 : ℤ) * pairsWide 342 inverseBallLitP14N6 +
      (gramNodeWeight 14 7 : ℤ) * pairsWide 342 inverseBallLitP14N7 +
      (gramNodeWeight 14 8 : ℤ) * pairsWide 342 inverseBallLitP14N8 +
      (gramNodeWeight 14 9 : ℤ) * pairsWide 342 inverseBallLitP14N9 +
      (gramNodeWeight 14 10 : ℤ) * pairsWide 342 inverseBallLitP14N10 +
      (gramNodeWeight 14 11 : ℤ) * pairsWide 342 inverseBallLitP14N11 +
      (gramNodeWeight 14 12 : ℤ) * pairsWide 342 inverseBallLitP14N12 +
      (gramNodeWeight 14 13 : ℤ) * pairsWide 342 inverseBallLitP14N13 +
      (gramNodeWeight 14 14 : ℤ) * pairsWide 342 inverseBallLitP14N14 +
      (gramNodeWeight 14 15 : ℤ) * pairsWide 342 inverseBallLitP14N15 +
      (gramNodeWeight 14 16 : ℤ) * pairsWide 342 inverseBallLitP14N16 +
      (gramNodeWeight 14 17 : ℤ) * pairsWide 342 inverseBallLitP14N17 +
      (gramNodeWeight 14 18 : ℤ) * pairsWide 342 inverseBallLitP14N18 +
      (gramNodeWeight 14 19 : ℤ) * pairsWide 342 inverseBallLitP14N19 +
      (gramNodeWeight 14 20 : ℤ) * pairsWide 342 inverseBallLitP14N20 +
      (gramNodeWeight 14 21 : ℤ) * pairsWide 342 inverseBallLitP14N21 +
      (gramNodeWeight 14 22 : ℤ) * pairsWide 342 inverseBallLitP14N22 +
      (gramNodeWeight 14 23 : ℤ) * pairsWide 342 inverseBallLitP14N23 +
      (gramNodeWeight 14 24 : ℤ) * pairsWide 342 inverseBallLitP14N24 +
      (gramNodeWeight 14 25 : ℤ) * pairsWide 342 inverseBallLitP14N25 +
      (gramNodeWeight 14 26 : ℤ) * pairsWide 342 inverseBallLitP14N26 +
      (gramNodeWeight 14 27 : ℤ) * pairsWide 342 inverseBallLitP14N27 +
      (gramNodeWeight 14 28 : ℤ) * pairsWide 342 inverseBallLitP14N28 +
      (gramNodeWeight 14 29 : ℤ) * pairsWide 342 inverseBallLitP14N29 +
      (gramNodeWeight 14 30 : ℤ) * pairsWide 342 inverseBallLitP14N30 +
      (gramNodeWeight 14 31 : ℤ) * pairsWide 342 inverseBallLitP14N31 +
      zBias 256 342))

/-- The literal of panel `14` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP14 :
    (inverseBallPanelLitP14 : ℤ) = inverseBallPanelSum 14 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP14N0).1, (inverseBallP14N1).1, (inverseBallP14N2).1,
    (inverseBallP14N3).1, (inverseBallP14N4).1, (inverseBallP14N5).1,
    (inverseBallP14N6).1, (inverseBallP14N7).1, (inverseBallP14N8).1,
    (inverseBallP14N9).1, (inverseBallP14N10).1, (inverseBallP14N11).1,
    (inverseBallP14N12).1, (inverseBallP14N13).1, (inverseBallP14N14).1,
    (inverseBallP14N15).1, (inverseBallP14N16).1, (inverseBallP14N17).1,
    (inverseBallP14N18).1, (inverseBallP14N19).1, (inverseBallP14N20).1,
    (inverseBallP14N21).1, (inverseBallP14N22).1, (inverseBallP14N23).1,
    (inverseBallP14N24).1, (inverseBallP14N25).1, (inverseBallP14N26).1,
    (inverseBallP14N27).1, (inverseBallP14N28).1, (inverseBallP14N29).1,
    (inverseBallP14N30).1, (inverseBallP14N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
