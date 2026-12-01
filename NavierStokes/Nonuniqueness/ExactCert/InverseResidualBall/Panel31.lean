/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P31G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P31G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P31G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P31G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `31`

## Motivation

What do the `32` nodes of panel `31` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP31` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP31` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP31`, `inverseBallPanelP31` (one example): the literal is
  `inverseBallPanelSum 31` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P31G0.lean` and `P31G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `31` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP31 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 31 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP31N0, inverseBallFlagP31N1, inverseBallFlagP31N2,
    inverseBallFlagP31N3, inverseBallFlagP31N4, inverseBallFlagP31N5,
    inverseBallFlagP31N6, inverseBallFlagP31N7, inverseBallFlagP31N8,
    inverseBallFlagP31N9, inverseBallFlagP31N10, inverseBallFlagP31N11,
    inverseBallFlagP31N12, inverseBallFlagP31N13, inverseBallFlagP31N14,
    inverseBallFlagP31N15, inverseBallFlagP31N16, inverseBallFlagP31N17,
    inverseBallFlagP31N18, inverseBallFlagP31N19, inverseBallFlagP31N20,
    inverseBallFlagP31N21, inverseBallFlagP31N22, inverseBallFlagP31N23,
    inverseBallFlagP31N24, inverseBallFlagP31N25, inverseBallFlagP31N26,
    inverseBallFlagP31N27, inverseBallFlagP31N28, inverseBallFlagP31N29,
    inverseBallFlagP31N30, inverseBallFlagP31N31]

/-- At all `32` nodes of panel `31` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP31 : ∀ i < 32, inverseBallAbsOk 31 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP31N0).2, (inverseBallP31N1).2, (inverseBallP31N2).2,
    (inverseBallP31N3).2, (inverseBallP31N4).2, (inverseBallP31N5).2,
    (inverseBallP31N6).2, (inverseBallP31N7).2, (inverseBallP31N8).2,
    (inverseBallP31N9).2, (inverseBallP31N10).2, (inverseBallP31N11).2,
    (inverseBallP31N12).2, (inverseBallP31N13).2, (inverseBallP31N14).2,
    (inverseBallP31N15).2, (inverseBallP31N16).2, (inverseBallP31N17).2,
    (inverseBallP31N18).2, (inverseBallP31N19).2, (inverseBallP31N20).2,
    (inverseBallP31N21).2, (inverseBallP31N22).2, (inverseBallP31N23).2,
    (inverseBallP31N24).2, (inverseBallP31N25).2, (inverseBallP31N26).2,
    (inverseBallP31N27).2, (inverseBallP31N28).2, (inverseBallP31N29).2,
    (inverseBallP31N30).2, (inverseBallP31N31).2]

/-- The pair rows of the `32` nodes of panel `31` with the node weights, plus the bias. -/
def inverseBallPanelLitP31 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 31 0 : ℤ) * pairsWide 342 inverseBallLitP31N0 +
      (gramNodeWeight 31 1 : ℤ) * pairsWide 342 inverseBallLitP31N1 +
      (gramNodeWeight 31 2 : ℤ) * pairsWide 342 inverseBallLitP31N2 +
      (gramNodeWeight 31 3 : ℤ) * pairsWide 342 inverseBallLitP31N3 +
      (gramNodeWeight 31 4 : ℤ) * pairsWide 342 inverseBallLitP31N4 +
      (gramNodeWeight 31 5 : ℤ) * pairsWide 342 inverseBallLitP31N5 +
      (gramNodeWeight 31 6 : ℤ) * pairsWide 342 inverseBallLitP31N6 +
      (gramNodeWeight 31 7 : ℤ) * pairsWide 342 inverseBallLitP31N7 +
      (gramNodeWeight 31 8 : ℤ) * pairsWide 342 inverseBallLitP31N8 +
      (gramNodeWeight 31 9 : ℤ) * pairsWide 342 inverseBallLitP31N9 +
      (gramNodeWeight 31 10 : ℤ) * pairsWide 342 inverseBallLitP31N10 +
      (gramNodeWeight 31 11 : ℤ) * pairsWide 342 inverseBallLitP31N11 +
      (gramNodeWeight 31 12 : ℤ) * pairsWide 342 inverseBallLitP31N12 +
      (gramNodeWeight 31 13 : ℤ) * pairsWide 342 inverseBallLitP31N13 +
      (gramNodeWeight 31 14 : ℤ) * pairsWide 342 inverseBallLitP31N14 +
      (gramNodeWeight 31 15 : ℤ) * pairsWide 342 inverseBallLitP31N15 +
      (gramNodeWeight 31 16 : ℤ) * pairsWide 342 inverseBallLitP31N16 +
      (gramNodeWeight 31 17 : ℤ) * pairsWide 342 inverseBallLitP31N17 +
      (gramNodeWeight 31 18 : ℤ) * pairsWide 342 inverseBallLitP31N18 +
      (gramNodeWeight 31 19 : ℤ) * pairsWide 342 inverseBallLitP31N19 +
      (gramNodeWeight 31 20 : ℤ) * pairsWide 342 inverseBallLitP31N20 +
      (gramNodeWeight 31 21 : ℤ) * pairsWide 342 inverseBallLitP31N21 +
      (gramNodeWeight 31 22 : ℤ) * pairsWide 342 inverseBallLitP31N22 +
      (gramNodeWeight 31 23 : ℤ) * pairsWide 342 inverseBallLitP31N23 +
      (gramNodeWeight 31 24 : ℤ) * pairsWide 342 inverseBallLitP31N24 +
      (gramNodeWeight 31 25 : ℤ) * pairsWide 342 inverseBallLitP31N25 +
      (gramNodeWeight 31 26 : ℤ) * pairsWide 342 inverseBallLitP31N26 +
      (gramNodeWeight 31 27 : ℤ) * pairsWide 342 inverseBallLitP31N27 +
      (gramNodeWeight 31 28 : ℤ) * pairsWide 342 inverseBallLitP31N28 +
      (gramNodeWeight 31 29 : ℤ) * pairsWide 342 inverseBallLitP31N29 +
      (gramNodeWeight 31 30 : ℤ) * pairsWide 342 inverseBallLitP31N30 +
      (gramNodeWeight 31 31 : ℤ) * pairsWide 342 inverseBallLitP31N31 +
      zBias 256 342))

/-- The literal of panel `31` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP31 :
    (inverseBallPanelLitP31 : ℤ) = inverseBallPanelSum 31 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP31N0).1, (inverseBallP31N1).1, (inverseBallP31N2).1,
    (inverseBallP31N3).1, (inverseBallP31N4).1, (inverseBallP31N5).1,
    (inverseBallP31N6).1, (inverseBallP31N7).1, (inverseBallP31N8).1,
    (inverseBallP31N9).1, (inverseBallP31N10).1, (inverseBallP31N11).1,
    (inverseBallP31N12).1, (inverseBallP31N13).1, (inverseBallP31N14).1,
    (inverseBallP31N15).1, (inverseBallP31N16).1, (inverseBallP31N17).1,
    (inverseBallP31N18).1, (inverseBallP31N19).1, (inverseBallP31N20).1,
    (inverseBallP31N21).1, (inverseBallP31N22).1, (inverseBallP31N23).1,
    (inverseBallP31N24).1, (inverseBallP31N25).1, (inverseBallP31N26).1,
    (inverseBallP31N27).1, (inverseBallP31N28).1, (inverseBallP31N29).1,
    (inverseBallP31N30).1, (inverseBallP31N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
