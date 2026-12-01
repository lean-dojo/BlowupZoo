/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P25G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P25G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P25G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P25G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `25`

## Motivation

What do the `32` nodes of panel `25` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP25` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP25` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP25`, `inverseBallPanelP25` (one example): the literal is
  `inverseBallPanelSum 25` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P25G0.lean` and `P25G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `25` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP25 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 25 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP25N0, inverseBallFlagP25N1, inverseBallFlagP25N2,
    inverseBallFlagP25N3, inverseBallFlagP25N4, inverseBallFlagP25N5,
    inverseBallFlagP25N6, inverseBallFlagP25N7, inverseBallFlagP25N8,
    inverseBallFlagP25N9, inverseBallFlagP25N10, inverseBallFlagP25N11,
    inverseBallFlagP25N12, inverseBallFlagP25N13, inverseBallFlagP25N14,
    inverseBallFlagP25N15, inverseBallFlagP25N16, inverseBallFlagP25N17,
    inverseBallFlagP25N18, inverseBallFlagP25N19, inverseBallFlagP25N20,
    inverseBallFlagP25N21, inverseBallFlagP25N22, inverseBallFlagP25N23,
    inverseBallFlagP25N24, inverseBallFlagP25N25, inverseBallFlagP25N26,
    inverseBallFlagP25N27, inverseBallFlagP25N28, inverseBallFlagP25N29,
    inverseBallFlagP25N30, inverseBallFlagP25N31]

/-- At all `32` nodes of panel `25` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP25 : ∀ i < 32, inverseBallAbsOk 25 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP25N0).2, (inverseBallP25N1).2, (inverseBallP25N2).2,
    (inverseBallP25N3).2, (inverseBallP25N4).2, (inverseBallP25N5).2,
    (inverseBallP25N6).2, (inverseBallP25N7).2, (inverseBallP25N8).2,
    (inverseBallP25N9).2, (inverseBallP25N10).2, (inverseBallP25N11).2,
    (inverseBallP25N12).2, (inverseBallP25N13).2, (inverseBallP25N14).2,
    (inverseBallP25N15).2, (inverseBallP25N16).2, (inverseBallP25N17).2,
    (inverseBallP25N18).2, (inverseBallP25N19).2, (inverseBallP25N20).2,
    (inverseBallP25N21).2, (inverseBallP25N22).2, (inverseBallP25N23).2,
    (inverseBallP25N24).2, (inverseBallP25N25).2, (inverseBallP25N26).2,
    (inverseBallP25N27).2, (inverseBallP25N28).2, (inverseBallP25N29).2,
    (inverseBallP25N30).2, (inverseBallP25N31).2]

/-- The pair rows of the `32` nodes of panel `25` with the node weights, plus the bias. -/
def inverseBallPanelLitP25 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 25 0 : ℤ) * pairsWide 342 inverseBallLitP25N0 +
      (gramNodeWeight 25 1 : ℤ) * pairsWide 342 inverseBallLitP25N1 +
      (gramNodeWeight 25 2 : ℤ) * pairsWide 342 inverseBallLitP25N2 +
      (gramNodeWeight 25 3 : ℤ) * pairsWide 342 inverseBallLitP25N3 +
      (gramNodeWeight 25 4 : ℤ) * pairsWide 342 inverseBallLitP25N4 +
      (gramNodeWeight 25 5 : ℤ) * pairsWide 342 inverseBallLitP25N5 +
      (gramNodeWeight 25 6 : ℤ) * pairsWide 342 inverseBallLitP25N6 +
      (gramNodeWeight 25 7 : ℤ) * pairsWide 342 inverseBallLitP25N7 +
      (gramNodeWeight 25 8 : ℤ) * pairsWide 342 inverseBallLitP25N8 +
      (gramNodeWeight 25 9 : ℤ) * pairsWide 342 inverseBallLitP25N9 +
      (gramNodeWeight 25 10 : ℤ) * pairsWide 342 inverseBallLitP25N10 +
      (gramNodeWeight 25 11 : ℤ) * pairsWide 342 inverseBallLitP25N11 +
      (gramNodeWeight 25 12 : ℤ) * pairsWide 342 inverseBallLitP25N12 +
      (gramNodeWeight 25 13 : ℤ) * pairsWide 342 inverseBallLitP25N13 +
      (gramNodeWeight 25 14 : ℤ) * pairsWide 342 inverseBallLitP25N14 +
      (gramNodeWeight 25 15 : ℤ) * pairsWide 342 inverseBallLitP25N15 +
      (gramNodeWeight 25 16 : ℤ) * pairsWide 342 inverseBallLitP25N16 +
      (gramNodeWeight 25 17 : ℤ) * pairsWide 342 inverseBallLitP25N17 +
      (gramNodeWeight 25 18 : ℤ) * pairsWide 342 inverseBallLitP25N18 +
      (gramNodeWeight 25 19 : ℤ) * pairsWide 342 inverseBallLitP25N19 +
      (gramNodeWeight 25 20 : ℤ) * pairsWide 342 inverseBallLitP25N20 +
      (gramNodeWeight 25 21 : ℤ) * pairsWide 342 inverseBallLitP25N21 +
      (gramNodeWeight 25 22 : ℤ) * pairsWide 342 inverseBallLitP25N22 +
      (gramNodeWeight 25 23 : ℤ) * pairsWide 342 inverseBallLitP25N23 +
      (gramNodeWeight 25 24 : ℤ) * pairsWide 342 inverseBallLitP25N24 +
      (gramNodeWeight 25 25 : ℤ) * pairsWide 342 inverseBallLitP25N25 +
      (gramNodeWeight 25 26 : ℤ) * pairsWide 342 inverseBallLitP25N26 +
      (gramNodeWeight 25 27 : ℤ) * pairsWide 342 inverseBallLitP25N27 +
      (gramNodeWeight 25 28 : ℤ) * pairsWide 342 inverseBallLitP25N28 +
      (gramNodeWeight 25 29 : ℤ) * pairsWide 342 inverseBallLitP25N29 +
      (gramNodeWeight 25 30 : ℤ) * pairsWide 342 inverseBallLitP25N30 +
      (gramNodeWeight 25 31 : ℤ) * pairsWide 342 inverseBallLitP25N31 +
      zBias 256 342))

/-- The literal of panel `25` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP25 :
    (inverseBallPanelLitP25 : ℤ) = inverseBallPanelSum 25 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP25N0).1, (inverseBallP25N1).1, (inverseBallP25N2).1,
    (inverseBallP25N3).1, (inverseBallP25N4).1, (inverseBallP25N5).1,
    (inverseBallP25N6).1, (inverseBallP25N7).1, (inverseBallP25N8).1,
    (inverseBallP25N9).1, (inverseBallP25N10).1, (inverseBallP25N11).1,
    (inverseBallP25N12).1, (inverseBallP25N13).1, (inverseBallP25N14).1,
    (inverseBallP25N15).1, (inverseBallP25N16).1, (inverseBallP25N17).1,
    (inverseBallP25N18).1, (inverseBallP25N19).1, (inverseBallP25N20).1,
    (inverseBallP25N21).1, (inverseBallP25N22).1, (inverseBallP25N23).1,
    (inverseBallP25N24).1, (inverseBallP25N25).1, (inverseBallP25N26).1,
    (inverseBallP25N27).1, (inverseBallP25N28).1, (inverseBallP25N29).1,
    (inverseBallP25N30).1, (inverseBallP25N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
