/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P35G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P35G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P35G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P35G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `35`

## Motivation

What do the `32` nodes of panel `35` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP35` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP35` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP35`, `inverseBallPanelP35` (one example): the literal is
  `inverseBallPanelSum 35` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P35G0.lean` and `P35G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `35` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP35 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 35 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP35N0, inverseBallFlagP35N1, inverseBallFlagP35N2,
    inverseBallFlagP35N3, inverseBallFlagP35N4, inverseBallFlagP35N5,
    inverseBallFlagP35N6, inverseBallFlagP35N7, inverseBallFlagP35N8,
    inverseBallFlagP35N9, inverseBallFlagP35N10, inverseBallFlagP35N11,
    inverseBallFlagP35N12, inverseBallFlagP35N13, inverseBallFlagP35N14,
    inverseBallFlagP35N15, inverseBallFlagP35N16, inverseBallFlagP35N17,
    inverseBallFlagP35N18, inverseBallFlagP35N19, inverseBallFlagP35N20,
    inverseBallFlagP35N21, inverseBallFlagP35N22, inverseBallFlagP35N23,
    inverseBallFlagP35N24, inverseBallFlagP35N25, inverseBallFlagP35N26,
    inverseBallFlagP35N27, inverseBallFlagP35N28, inverseBallFlagP35N29,
    inverseBallFlagP35N30, inverseBallFlagP35N31]

/-- At all `32` nodes of panel `35` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP35 : ∀ i < 32, inverseBallAbsOk 35 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP35N0).2, (inverseBallP35N1).2, (inverseBallP35N2).2,
    (inverseBallP35N3).2, (inverseBallP35N4).2, (inverseBallP35N5).2,
    (inverseBallP35N6).2, (inverseBallP35N7).2, (inverseBallP35N8).2,
    (inverseBallP35N9).2, (inverseBallP35N10).2, (inverseBallP35N11).2,
    (inverseBallP35N12).2, (inverseBallP35N13).2, (inverseBallP35N14).2,
    (inverseBallP35N15).2, (inverseBallP35N16).2, (inverseBallP35N17).2,
    (inverseBallP35N18).2, (inverseBallP35N19).2, (inverseBallP35N20).2,
    (inverseBallP35N21).2, (inverseBallP35N22).2, (inverseBallP35N23).2,
    (inverseBallP35N24).2, (inverseBallP35N25).2, (inverseBallP35N26).2,
    (inverseBallP35N27).2, (inverseBallP35N28).2, (inverseBallP35N29).2,
    (inverseBallP35N30).2, (inverseBallP35N31).2]

/-- The pair rows of the `32` nodes of panel `35` with the node weights, plus the bias. -/
def inverseBallPanelLitP35 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 35 0 : ℤ) * pairsWide 342 inverseBallLitP35N0 +
      (gramNodeWeight 35 1 : ℤ) * pairsWide 342 inverseBallLitP35N1 +
      (gramNodeWeight 35 2 : ℤ) * pairsWide 342 inverseBallLitP35N2 +
      (gramNodeWeight 35 3 : ℤ) * pairsWide 342 inverseBallLitP35N3 +
      (gramNodeWeight 35 4 : ℤ) * pairsWide 342 inverseBallLitP35N4 +
      (gramNodeWeight 35 5 : ℤ) * pairsWide 342 inverseBallLitP35N5 +
      (gramNodeWeight 35 6 : ℤ) * pairsWide 342 inverseBallLitP35N6 +
      (gramNodeWeight 35 7 : ℤ) * pairsWide 342 inverseBallLitP35N7 +
      (gramNodeWeight 35 8 : ℤ) * pairsWide 342 inverseBallLitP35N8 +
      (gramNodeWeight 35 9 : ℤ) * pairsWide 342 inverseBallLitP35N9 +
      (gramNodeWeight 35 10 : ℤ) * pairsWide 342 inverseBallLitP35N10 +
      (gramNodeWeight 35 11 : ℤ) * pairsWide 342 inverseBallLitP35N11 +
      (gramNodeWeight 35 12 : ℤ) * pairsWide 342 inverseBallLitP35N12 +
      (gramNodeWeight 35 13 : ℤ) * pairsWide 342 inverseBallLitP35N13 +
      (gramNodeWeight 35 14 : ℤ) * pairsWide 342 inverseBallLitP35N14 +
      (gramNodeWeight 35 15 : ℤ) * pairsWide 342 inverseBallLitP35N15 +
      (gramNodeWeight 35 16 : ℤ) * pairsWide 342 inverseBallLitP35N16 +
      (gramNodeWeight 35 17 : ℤ) * pairsWide 342 inverseBallLitP35N17 +
      (gramNodeWeight 35 18 : ℤ) * pairsWide 342 inverseBallLitP35N18 +
      (gramNodeWeight 35 19 : ℤ) * pairsWide 342 inverseBallLitP35N19 +
      (gramNodeWeight 35 20 : ℤ) * pairsWide 342 inverseBallLitP35N20 +
      (gramNodeWeight 35 21 : ℤ) * pairsWide 342 inverseBallLitP35N21 +
      (gramNodeWeight 35 22 : ℤ) * pairsWide 342 inverseBallLitP35N22 +
      (gramNodeWeight 35 23 : ℤ) * pairsWide 342 inverseBallLitP35N23 +
      (gramNodeWeight 35 24 : ℤ) * pairsWide 342 inverseBallLitP35N24 +
      (gramNodeWeight 35 25 : ℤ) * pairsWide 342 inverseBallLitP35N25 +
      (gramNodeWeight 35 26 : ℤ) * pairsWide 342 inverseBallLitP35N26 +
      (gramNodeWeight 35 27 : ℤ) * pairsWide 342 inverseBallLitP35N27 +
      (gramNodeWeight 35 28 : ℤ) * pairsWide 342 inverseBallLitP35N28 +
      (gramNodeWeight 35 29 : ℤ) * pairsWide 342 inverseBallLitP35N29 +
      (gramNodeWeight 35 30 : ℤ) * pairsWide 342 inverseBallLitP35N30 +
      (gramNodeWeight 35 31 : ℤ) * pairsWide 342 inverseBallLitP35N31 +
      zBias 256 342))

/-- The literal of panel `35` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP35 :
    (inverseBallPanelLitP35 : ℤ) = inverseBallPanelSum 35 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP35N0).1, (inverseBallP35N1).1, (inverseBallP35N2).1,
    (inverseBallP35N3).1, (inverseBallP35N4).1, (inverseBallP35N5).1,
    (inverseBallP35N6).1, (inverseBallP35N7).1, (inverseBallP35N8).1,
    (inverseBallP35N9).1, (inverseBallP35N10).1, (inverseBallP35N11).1,
    (inverseBallP35N12).1, (inverseBallP35N13).1, (inverseBallP35N14).1,
    (inverseBallP35N15).1, (inverseBallP35N16).1, (inverseBallP35N17).1,
    (inverseBallP35N18).1, (inverseBallP35N19).1, (inverseBallP35N20).1,
    (inverseBallP35N21).1, (inverseBallP35N22).1, (inverseBallP35N23).1,
    (inverseBallP35N24).1, (inverseBallP35N25).1, (inverseBallP35N26).1,
    (inverseBallP35N27).1, (inverseBallP35N28).1, (inverseBallP35N29).1,
    (inverseBallP35N30).1, (inverseBallP35N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
