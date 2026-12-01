/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P9G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P9G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P9G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P9G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `9`

## Motivation

What do the `32` nodes of panel `9` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP9` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP9` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP9`, `inverseBallPanelP9` (one example): the literal is
  `inverseBallPanelSum 9` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P9G0.lean` and `P9G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `9` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP9 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 9 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP9N0, inverseBallFlagP9N1, inverseBallFlagP9N2,
    inverseBallFlagP9N3, inverseBallFlagP9N4, inverseBallFlagP9N5,
    inverseBallFlagP9N6, inverseBallFlagP9N7, inverseBallFlagP9N8,
    inverseBallFlagP9N9, inverseBallFlagP9N10, inverseBallFlagP9N11,
    inverseBallFlagP9N12, inverseBallFlagP9N13, inverseBallFlagP9N14,
    inverseBallFlagP9N15, inverseBallFlagP9N16, inverseBallFlagP9N17,
    inverseBallFlagP9N18, inverseBallFlagP9N19, inverseBallFlagP9N20,
    inverseBallFlagP9N21, inverseBallFlagP9N22, inverseBallFlagP9N23,
    inverseBallFlagP9N24, inverseBallFlagP9N25, inverseBallFlagP9N26,
    inverseBallFlagP9N27, inverseBallFlagP9N28, inverseBallFlagP9N29,
    inverseBallFlagP9N30, inverseBallFlagP9N31]

/-- At all `32` nodes of panel `9` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP9 : ∀ i < 32, inverseBallAbsOk 9 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP9N0).2, (inverseBallP9N1).2, (inverseBallP9N2).2,
    (inverseBallP9N3).2, (inverseBallP9N4).2, (inverseBallP9N5).2,
    (inverseBallP9N6).2, (inverseBallP9N7).2, (inverseBallP9N8).2,
    (inverseBallP9N9).2, (inverseBallP9N10).2, (inverseBallP9N11).2,
    (inverseBallP9N12).2, (inverseBallP9N13).2, (inverseBallP9N14).2,
    (inverseBallP9N15).2, (inverseBallP9N16).2, (inverseBallP9N17).2,
    (inverseBallP9N18).2, (inverseBallP9N19).2, (inverseBallP9N20).2,
    (inverseBallP9N21).2, (inverseBallP9N22).2, (inverseBallP9N23).2,
    (inverseBallP9N24).2, (inverseBallP9N25).2, (inverseBallP9N26).2,
    (inverseBallP9N27).2, (inverseBallP9N28).2, (inverseBallP9N29).2,
    (inverseBallP9N30).2, (inverseBallP9N31).2]

/-- The pair rows of the `32` nodes of panel `9` with the node weights, plus the bias. -/
def inverseBallPanelLitP9 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 9 0 : ℤ) * pairsWide 342 inverseBallLitP9N0 +
      (gramNodeWeight 9 1 : ℤ) * pairsWide 342 inverseBallLitP9N1 +
      (gramNodeWeight 9 2 : ℤ) * pairsWide 342 inverseBallLitP9N2 +
      (gramNodeWeight 9 3 : ℤ) * pairsWide 342 inverseBallLitP9N3 +
      (gramNodeWeight 9 4 : ℤ) * pairsWide 342 inverseBallLitP9N4 +
      (gramNodeWeight 9 5 : ℤ) * pairsWide 342 inverseBallLitP9N5 +
      (gramNodeWeight 9 6 : ℤ) * pairsWide 342 inverseBallLitP9N6 +
      (gramNodeWeight 9 7 : ℤ) * pairsWide 342 inverseBallLitP9N7 +
      (gramNodeWeight 9 8 : ℤ) * pairsWide 342 inverseBallLitP9N8 +
      (gramNodeWeight 9 9 : ℤ) * pairsWide 342 inverseBallLitP9N9 +
      (gramNodeWeight 9 10 : ℤ) * pairsWide 342 inverseBallLitP9N10 +
      (gramNodeWeight 9 11 : ℤ) * pairsWide 342 inverseBallLitP9N11 +
      (gramNodeWeight 9 12 : ℤ) * pairsWide 342 inverseBallLitP9N12 +
      (gramNodeWeight 9 13 : ℤ) * pairsWide 342 inverseBallLitP9N13 +
      (gramNodeWeight 9 14 : ℤ) * pairsWide 342 inverseBallLitP9N14 +
      (gramNodeWeight 9 15 : ℤ) * pairsWide 342 inverseBallLitP9N15 +
      (gramNodeWeight 9 16 : ℤ) * pairsWide 342 inverseBallLitP9N16 +
      (gramNodeWeight 9 17 : ℤ) * pairsWide 342 inverseBallLitP9N17 +
      (gramNodeWeight 9 18 : ℤ) * pairsWide 342 inverseBallLitP9N18 +
      (gramNodeWeight 9 19 : ℤ) * pairsWide 342 inverseBallLitP9N19 +
      (gramNodeWeight 9 20 : ℤ) * pairsWide 342 inverseBallLitP9N20 +
      (gramNodeWeight 9 21 : ℤ) * pairsWide 342 inverseBallLitP9N21 +
      (gramNodeWeight 9 22 : ℤ) * pairsWide 342 inverseBallLitP9N22 +
      (gramNodeWeight 9 23 : ℤ) * pairsWide 342 inverseBallLitP9N23 +
      (gramNodeWeight 9 24 : ℤ) * pairsWide 342 inverseBallLitP9N24 +
      (gramNodeWeight 9 25 : ℤ) * pairsWide 342 inverseBallLitP9N25 +
      (gramNodeWeight 9 26 : ℤ) * pairsWide 342 inverseBallLitP9N26 +
      (gramNodeWeight 9 27 : ℤ) * pairsWide 342 inverseBallLitP9N27 +
      (gramNodeWeight 9 28 : ℤ) * pairsWide 342 inverseBallLitP9N28 +
      (gramNodeWeight 9 29 : ℤ) * pairsWide 342 inverseBallLitP9N29 +
      (gramNodeWeight 9 30 : ℤ) * pairsWide 342 inverseBallLitP9N30 +
      (gramNodeWeight 9 31 : ℤ) * pairsWide 342 inverseBallLitP9N31 +
      zBias 256 342))

/-- The literal of panel `9` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP9 :
    (inverseBallPanelLitP9 : ℤ) = inverseBallPanelSum 9 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP9N0).1, (inverseBallP9N1).1, (inverseBallP9N2).1,
    (inverseBallP9N3).1, (inverseBallP9N4).1, (inverseBallP9N5).1,
    (inverseBallP9N6).1, (inverseBallP9N7).1, (inverseBallP9N8).1,
    (inverseBallP9N9).1, (inverseBallP9N10).1, (inverseBallP9N11).1,
    (inverseBallP9N12).1, (inverseBallP9N13).1, (inverseBallP9N14).1,
    (inverseBallP9N15).1, (inverseBallP9N16).1, (inverseBallP9N17).1,
    (inverseBallP9N18).1, (inverseBallP9N19).1, (inverseBallP9N20).1,
    (inverseBallP9N21).1, (inverseBallP9N22).1, (inverseBallP9N23).1,
    (inverseBallP9N24).1, (inverseBallP9N25).1, (inverseBallP9N26).1,
    (inverseBallP9N27).1, (inverseBallP9N28).1, (inverseBallP9N29).1,
    (inverseBallP9N30).1, (inverseBallP9N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
