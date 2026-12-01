/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P12G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P12G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P12G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P12G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `12`

## Motivation

What do the `32` nodes of panel `12` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP12` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP12` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP12`, `inverseBallPanelP12` (one example): the literal is
  `inverseBallPanelSum 12` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P12G0.lean` and `P12G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `12` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP12 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 12 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP12N0, inverseBallFlagP12N1, inverseBallFlagP12N2,
    inverseBallFlagP12N3, inverseBallFlagP12N4, inverseBallFlagP12N5,
    inverseBallFlagP12N6, inverseBallFlagP12N7, inverseBallFlagP12N8,
    inverseBallFlagP12N9, inverseBallFlagP12N10, inverseBallFlagP12N11,
    inverseBallFlagP12N12, inverseBallFlagP12N13, inverseBallFlagP12N14,
    inverseBallFlagP12N15, inverseBallFlagP12N16, inverseBallFlagP12N17,
    inverseBallFlagP12N18, inverseBallFlagP12N19, inverseBallFlagP12N20,
    inverseBallFlagP12N21, inverseBallFlagP12N22, inverseBallFlagP12N23,
    inverseBallFlagP12N24, inverseBallFlagP12N25, inverseBallFlagP12N26,
    inverseBallFlagP12N27, inverseBallFlagP12N28, inverseBallFlagP12N29,
    inverseBallFlagP12N30, inverseBallFlagP12N31]

/-- At all `32` nodes of panel `12` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP12 : ∀ i < 32, inverseBallAbsOk 12 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP12N0).2, (inverseBallP12N1).2, (inverseBallP12N2).2,
    (inverseBallP12N3).2, (inverseBallP12N4).2, (inverseBallP12N5).2,
    (inverseBallP12N6).2, (inverseBallP12N7).2, (inverseBallP12N8).2,
    (inverseBallP12N9).2, (inverseBallP12N10).2, (inverseBallP12N11).2,
    (inverseBallP12N12).2, (inverseBallP12N13).2, (inverseBallP12N14).2,
    (inverseBallP12N15).2, (inverseBallP12N16).2, (inverseBallP12N17).2,
    (inverseBallP12N18).2, (inverseBallP12N19).2, (inverseBallP12N20).2,
    (inverseBallP12N21).2, (inverseBallP12N22).2, (inverseBallP12N23).2,
    (inverseBallP12N24).2, (inverseBallP12N25).2, (inverseBallP12N26).2,
    (inverseBallP12N27).2, (inverseBallP12N28).2, (inverseBallP12N29).2,
    (inverseBallP12N30).2, (inverseBallP12N31).2]

/-- The pair rows of the `32` nodes of panel `12` with the node weights, plus the bias. -/
def inverseBallPanelLitP12 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 12 0 : ℤ) * pairsWide 342 inverseBallLitP12N0 +
      (gramNodeWeight 12 1 : ℤ) * pairsWide 342 inverseBallLitP12N1 +
      (gramNodeWeight 12 2 : ℤ) * pairsWide 342 inverseBallLitP12N2 +
      (gramNodeWeight 12 3 : ℤ) * pairsWide 342 inverseBallLitP12N3 +
      (gramNodeWeight 12 4 : ℤ) * pairsWide 342 inverseBallLitP12N4 +
      (gramNodeWeight 12 5 : ℤ) * pairsWide 342 inverseBallLitP12N5 +
      (gramNodeWeight 12 6 : ℤ) * pairsWide 342 inverseBallLitP12N6 +
      (gramNodeWeight 12 7 : ℤ) * pairsWide 342 inverseBallLitP12N7 +
      (gramNodeWeight 12 8 : ℤ) * pairsWide 342 inverseBallLitP12N8 +
      (gramNodeWeight 12 9 : ℤ) * pairsWide 342 inverseBallLitP12N9 +
      (gramNodeWeight 12 10 : ℤ) * pairsWide 342 inverseBallLitP12N10 +
      (gramNodeWeight 12 11 : ℤ) * pairsWide 342 inverseBallLitP12N11 +
      (gramNodeWeight 12 12 : ℤ) * pairsWide 342 inverseBallLitP12N12 +
      (gramNodeWeight 12 13 : ℤ) * pairsWide 342 inverseBallLitP12N13 +
      (gramNodeWeight 12 14 : ℤ) * pairsWide 342 inverseBallLitP12N14 +
      (gramNodeWeight 12 15 : ℤ) * pairsWide 342 inverseBallLitP12N15 +
      (gramNodeWeight 12 16 : ℤ) * pairsWide 342 inverseBallLitP12N16 +
      (gramNodeWeight 12 17 : ℤ) * pairsWide 342 inverseBallLitP12N17 +
      (gramNodeWeight 12 18 : ℤ) * pairsWide 342 inverseBallLitP12N18 +
      (gramNodeWeight 12 19 : ℤ) * pairsWide 342 inverseBallLitP12N19 +
      (gramNodeWeight 12 20 : ℤ) * pairsWide 342 inverseBallLitP12N20 +
      (gramNodeWeight 12 21 : ℤ) * pairsWide 342 inverseBallLitP12N21 +
      (gramNodeWeight 12 22 : ℤ) * pairsWide 342 inverseBallLitP12N22 +
      (gramNodeWeight 12 23 : ℤ) * pairsWide 342 inverseBallLitP12N23 +
      (gramNodeWeight 12 24 : ℤ) * pairsWide 342 inverseBallLitP12N24 +
      (gramNodeWeight 12 25 : ℤ) * pairsWide 342 inverseBallLitP12N25 +
      (gramNodeWeight 12 26 : ℤ) * pairsWide 342 inverseBallLitP12N26 +
      (gramNodeWeight 12 27 : ℤ) * pairsWide 342 inverseBallLitP12N27 +
      (gramNodeWeight 12 28 : ℤ) * pairsWide 342 inverseBallLitP12N28 +
      (gramNodeWeight 12 29 : ℤ) * pairsWide 342 inverseBallLitP12N29 +
      (gramNodeWeight 12 30 : ℤ) * pairsWide 342 inverseBallLitP12N30 +
      (gramNodeWeight 12 31 : ℤ) * pairsWide 342 inverseBallLitP12N31 +
      zBias 256 342))

/-- The literal of panel `12` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP12 :
    (inverseBallPanelLitP12 : ℤ) = inverseBallPanelSum 12 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP12N0).1, (inverseBallP12N1).1, (inverseBallP12N2).1,
    (inverseBallP12N3).1, (inverseBallP12N4).1, (inverseBallP12N5).1,
    (inverseBallP12N6).1, (inverseBallP12N7).1, (inverseBallP12N8).1,
    (inverseBallP12N9).1, (inverseBallP12N10).1, (inverseBallP12N11).1,
    (inverseBallP12N12).1, (inverseBallP12N13).1, (inverseBallP12N14).1,
    (inverseBallP12N15).1, (inverseBallP12N16).1, (inverseBallP12N17).1,
    (inverseBallP12N18).1, (inverseBallP12N19).1, (inverseBallP12N20).1,
    (inverseBallP12N21).1, (inverseBallP12N22).1, (inverseBallP12N23).1,
    (inverseBallP12N24).1, (inverseBallP12N25).1, (inverseBallP12N26).1,
    (inverseBallP12N27).1, (inverseBallP12N28).1, (inverseBallP12N29).1,
    (inverseBallP12N30).1, (inverseBallP12N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
