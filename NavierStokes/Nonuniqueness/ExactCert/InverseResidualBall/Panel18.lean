/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P18G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P18G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P18G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P18G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `18`

## Motivation

What do the `32` nodes of panel `18` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP18` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP18` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP18`, `inverseBallPanelP18` (one example): the literal is
  `inverseBallPanelSum 18` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P18G0.lean` and `P18G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `18` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP18 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 18 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP18N0, inverseBallFlagP18N1, inverseBallFlagP18N2,
    inverseBallFlagP18N3, inverseBallFlagP18N4, inverseBallFlagP18N5,
    inverseBallFlagP18N6, inverseBallFlagP18N7, inverseBallFlagP18N8,
    inverseBallFlagP18N9, inverseBallFlagP18N10, inverseBallFlagP18N11,
    inverseBallFlagP18N12, inverseBallFlagP18N13, inverseBallFlagP18N14,
    inverseBallFlagP18N15, inverseBallFlagP18N16, inverseBallFlagP18N17,
    inverseBallFlagP18N18, inverseBallFlagP18N19, inverseBallFlagP18N20,
    inverseBallFlagP18N21, inverseBallFlagP18N22, inverseBallFlagP18N23,
    inverseBallFlagP18N24, inverseBallFlagP18N25, inverseBallFlagP18N26,
    inverseBallFlagP18N27, inverseBallFlagP18N28, inverseBallFlagP18N29,
    inverseBallFlagP18N30, inverseBallFlagP18N31]

/-- At all `32` nodes of panel `18` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP18 : ∀ i < 32, inverseBallAbsOk 18 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP18N0).2, (inverseBallP18N1).2, (inverseBallP18N2).2,
    (inverseBallP18N3).2, (inverseBallP18N4).2, (inverseBallP18N5).2,
    (inverseBallP18N6).2, (inverseBallP18N7).2, (inverseBallP18N8).2,
    (inverseBallP18N9).2, (inverseBallP18N10).2, (inverseBallP18N11).2,
    (inverseBallP18N12).2, (inverseBallP18N13).2, (inverseBallP18N14).2,
    (inverseBallP18N15).2, (inverseBallP18N16).2, (inverseBallP18N17).2,
    (inverseBallP18N18).2, (inverseBallP18N19).2, (inverseBallP18N20).2,
    (inverseBallP18N21).2, (inverseBallP18N22).2, (inverseBallP18N23).2,
    (inverseBallP18N24).2, (inverseBallP18N25).2, (inverseBallP18N26).2,
    (inverseBallP18N27).2, (inverseBallP18N28).2, (inverseBallP18N29).2,
    (inverseBallP18N30).2, (inverseBallP18N31).2]

/-- The pair rows of the `32` nodes of panel `18` with the node weights, plus the bias. -/
def inverseBallPanelLitP18 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 18 0 : ℤ) * pairsWide 342 inverseBallLitP18N0 +
      (gramNodeWeight 18 1 : ℤ) * pairsWide 342 inverseBallLitP18N1 +
      (gramNodeWeight 18 2 : ℤ) * pairsWide 342 inverseBallLitP18N2 +
      (gramNodeWeight 18 3 : ℤ) * pairsWide 342 inverseBallLitP18N3 +
      (gramNodeWeight 18 4 : ℤ) * pairsWide 342 inverseBallLitP18N4 +
      (gramNodeWeight 18 5 : ℤ) * pairsWide 342 inverseBallLitP18N5 +
      (gramNodeWeight 18 6 : ℤ) * pairsWide 342 inverseBallLitP18N6 +
      (gramNodeWeight 18 7 : ℤ) * pairsWide 342 inverseBallLitP18N7 +
      (gramNodeWeight 18 8 : ℤ) * pairsWide 342 inverseBallLitP18N8 +
      (gramNodeWeight 18 9 : ℤ) * pairsWide 342 inverseBallLitP18N9 +
      (gramNodeWeight 18 10 : ℤ) * pairsWide 342 inverseBallLitP18N10 +
      (gramNodeWeight 18 11 : ℤ) * pairsWide 342 inverseBallLitP18N11 +
      (gramNodeWeight 18 12 : ℤ) * pairsWide 342 inverseBallLitP18N12 +
      (gramNodeWeight 18 13 : ℤ) * pairsWide 342 inverseBallLitP18N13 +
      (gramNodeWeight 18 14 : ℤ) * pairsWide 342 inverseBallLitP18N14 +
      (gramNodeWeight 18 15 : ℤ) * pairsWide 342 inverseBallLitP18N15 +
      (gramNodeWeight 18 16 : ℤ) * pairsWide 342 inverseBallLitP18N16 +
      (gramNodeWeight 18 17 : ℤ) * pairsWide 342 inverseBallLitP18N17 +
      (gramNodeWeight 18 18 : ℤ) * pairsWide 342 inverseBallLitP18N18 +
      (gramNodeWeight 18 19 : ℤ) * pairsWide 342 inverseBallLitP18N19 +
      (gramNodeWeight 18 20 : ℤ) * pairsWide 342 inverseBallLitP18N20 +
      (gramNodeWeight 18 21 : ℤ) * pairsWide 342 inverseBallLitP18N21 +
      (gramNodeWeight 18 22 : ℤ) * pairsWide 342 inverseBallLitP18N22 +
      (gramNodeWeight 18 23 : ℤ) * pairsWide 342 inverseBallLitP18N23 +
      (gramNodeWeight 18 24 : ℤ) * pairsWide 342 inverseBallLitP18N24 +
      (gramNodeWeight 18 25 : ℤ) * pairsWide 342 inverseBallLitP18N25 +
      (gramNodeWeight 18 26 : ℤ) * pairsWide 342 inverseBallLitP18N26 +
      (gramNodeWeight 18 27 : ℤ) * pairsWide 342 inverseBallLitP18N27 +
      (gramNodeWeight 18 28 : ℤ) * pairsWide 342 inverseBallLitP18N28 +
      (gramNodeWeight 18 29 : ℤ) * pairsWide 342 inverseBallLitP18N29 +
      (gramNodeWeight 18 30 : ℤ) * pairsWide 342 inverseBallLitP18N30 +
      (gramNodeWeight 18 31 : ℤ) * pairsWide 342 inverseBallLitP18N31 +
      zBias 256 342))

/-- The literal of panel `18` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP18 :
    (inverseBallPanelLitP18 : ℤ) = inverseBallPanelSum 18 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP18N0).1, (inverseBallP18N1).1, (inverseBallP18N2).1,
    (inverseBallP18N3).1, (inverseBallP18N4).1, (inverseBallP18N5).1,
    (inverseBallP18N6).1, (inverseBallP18N7).1, (inverseBallP18N8).1,
    (inverseBallP18N9).1, (inverseBallP18N10).1, (inverseBallP18N11).1,
    (inverseBallP18N12).1, (inverseBallP18N13).1, (inverseBallP18N14).1,
    (inverseBallP18N15).1, (inverseBallP18N16).1, (inverseBallP18N17).1,
    (inverseBallP18N18).1, (inverseBallP18N19).1, (inverseBallP18N20).1,
    (inverseBallP18N21).1, (inverseBallP18N22).1, (inverseBallP18N23).1,
    (inverseBallP18N24).1, (inverseBallP18N25).1, (inverseBallP18N26).1,
    (inverseBallP18N27).1, (inverseBallP18N28).1, (inverseBallP18N29).1,
    (inverseBallP18N30).1, (inverseBallP18N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
