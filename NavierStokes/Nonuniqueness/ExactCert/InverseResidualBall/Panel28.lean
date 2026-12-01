/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P28G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P28G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P28G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P28G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `28`

## Motivation

What do the `32` nodes of panel `28` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP28` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP28` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP28`, `inverseBallPanelP28` (one example): the literal is
  `inverseBallPanelSum 28` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P28G0.lean` and `P28G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `28` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP28 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 28 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP28N0, inverseBallFlagP28N1, inverseBallFlagP28N2,
    inverseBallFlagP28N3, inverseBallFlagP28N4, inverseBallFlagP28N5,
    inverseBallFlagP28N6, inverseBallFlagP28N7, inverseBallFlagP28N8,
    inverseBallFlagP28N9, inverseBallFlagP28N10, inverseBallFlagP28N11,
    inverseBallFlagP28N12, inverseBallFlagP28N13, inverseBallFlagP28N14,
    inverseBallFlagP28N15, inverseBallFlagP28N16, inverseBallFlagP28N17,
    inverseBallFlagP28N18, inverseBallFlagP28N19, inverseBallFlagP28N20,
    inverseBallFlagP28N21, inverseBallFlagP28N22, inverseBallFlagP28N23,
    inverseBallFlagP28N24, inverseBallFlagP28N25, inverseBallFlagP28N26,
    inverseBallFlagP28N27, inverseBallFlagP28N28, inverseBallFlagP28N29,
    inverseBallFlagP28N30, inverseBallFlagP28N31]

/-- At all `32` nodes of panel `28` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP28 : ∀ i < 32, inverseBallAbsOk 28 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP28N0).2, (inverseBallP28N1).2, (inverseBallP28N2).2,
    (inverseBallP28N3).2, (inverseBallP28N4).2, (inverseBallP28N5).2,
    (inverseBallP28N6).2, (inverseBallP28N7).2, (inverseBallP28N8).2,
    (inverseBallP28N9).2, (inverseBallP28N10).2, (inverseBallP28N11).2,
    (inverseBallP28N12).2, (inverseBallP28N13).2, (inverseBallP28N14).2,
    (inverseBallP28N15).2, (inverseBallP28N16).2, (inverseBallP28N17).2,
    (inverseBallP28N18).2, (inverseBallP28N19).2, (inverseBallP28N20).2,
    (inverseBallP28N21).2, (inverseBallP28N22).2, (inverseBallP28N23).2,
    (inverseBallP28N24).2, (inverseBallP28N25).2, (inverseBallP28N26).2,
    (inverseBallP28N27).2, (inverseBallP28N28).2, (inverseBallP28N29).2,
    (inverseBallP28N30).2, (inverseBallP28N31).2]

/-- The pair rows of the `32` nodes of panel `28` with the node weights, plus the bias. -/
def inverseBallPanelLitP28 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 28 0 : ℤ) * pairsWide 342 inverseBallLitP28N0 +
      (gramNodeWeight 28 1 : ℤ) * pairsWide 342 inverseBallLitP28N1 +
      (gramNodeWeight 28 2 : ℤ) * pairsWide 342 inverseBallLitP28N2 +
      (gramNodeWeight 28 3 : ℤ) * pairsWide 342 inverseBallLitP28N3 +
      (gramNodeWeight 28 4 : ℤ) * pairsWide 342 inverseBallLitP28N4 +
      (gramNodeWeight 28 5 : ℤ) * pairsWide 342 inverseBallLitP28N5 +
      (gramNodeWeight 28 6 : ℤ) * pairsWide 342 inverseBallLitP28N6 +
      (gramNodeWeight 28 7 : ℤ) * pairsWide 342 inverseBallLitP28N7 +
      (gramNodeWeight 28 8 : ℤ) * pairsWide 342 inverseBallLitP28N8 +
      (gramNodeWeight 28 9 : ℤ) * pairsWide 342 inverseBallLitP28N9 +
      (gramNodeWeight 28 10 : ℤ) * pairsWide 342 inverseBallLitP28N10 +
      (gramNodeWeight 28 11 : ℤ) * pairsWide 342 inverseBallLitP28N11 +
      (gramNodeWeight 28 12 : ℤ) * pairsWide 342 inverseBallLitP28N12 +
      (gramNodeWeight 28 13 : ℤ) * pairsWide 342 inverseBallLitP28N13 +
      (gramNodeWeight 28 14 : ℤ) * pairsWide 342 inverseBallLitP28N14 +
      (gramNodeWeight 28 15 : ℤ) * pairsWide 342 inverseBallLitP28N15 +
      (gramNodeWeight 28 16 : ℤ) * pairsWide 342 inverseBallLitP28N16 +
      (gramNodeWeight 28 17 : ℤ) * pairsWide 342 inverseBallLitP28N17 +
      (gramNodeWeight 28 18 : ℤ) * pairsWide 342 inverseBallLitP28N18 +
      (gramNodeWeight 28 19 : ℤ) * pairsWide 342 inverseBallLitP28N19 +
      (gramNodeWeight 28 20 : ℤ) * pairsWide 342 inverseBallLitP28N20 +
      (gramNodeWeight 28 21 : ℤ) * pairsWide 342 inverseBallLitP28N21 +
      (gramNodeWeight 28 22 : ℤ) * pairsWide 342 inverseBallLitP28N22 +
      (gramNodeWeight 28 23 : ℤ) * pairsWide 342 inverseBallLitP28N23 +
      (gramNodeWeight 28 24 : ℤ) * pairsWide 342 inverseBallLitP28N24 +
      (gramNodeWeight 28 25 : ℤ) * pairsWide 342 inverseBallLitP28N25 +
      (gramNodeWeight 28 26 : ℤ) * pairsWide 342 inverseBallLitP28N26 +
      (gramNodeWeight 28 27 : ℤ) * pairsWide 342 inverseBallLitP28N27 +
      (gramNodeWeight 28 28 : ℤ) * pairsWide 342 inverseBallLitP28N28 +
      (gramNodeWeight 28 29 : ℤ) * pairsWide 342 inverseBallLitP28N29 +
      (gramNodeWeight 28 30 : ℤ) * pairsWide 342 inverseBallLitP28N30 +
      (gramNodeWeight 28 31 : ℤ) * pairsWide 342 inverseBallLitP28N31 +
      zBias 256 342))

/-- The literal of panel `28` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP28 :
    (inverseBallPanelLitP28 : ℤ) = inverseBallPanelSum 28 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP28N0).1, (inverseBallP28N1).1, (inverseBallP28N2).1,
    (inverseBallP28N3).1, (inverseBallP28N4).1, (inverseBallP28N5).1,
    (inverseBallP28N6).1, (inverseBallP28N7).1, (inverseBallP28N8).1,
    (inverseBallP28N9).1, (inverseBallP28N10).1, (inverseBallP28N11).1,
    (inverseBallP28N12).1, (inverseBallP28N13).1, (inverseBallP28N14).1,
    (inverseBallP28N15).1, (inverseBallP28N16).1, (inverseBallP28N17).1,
    (inverseBallP28N18).1, (inverseBallP28N19).1, (inverseBallP28N20).1,
    (inverseBallP28N21).1, (inverseBallP28N22).1, (inverseBallP28N23).1,
    (inverseBallP28N24).1, (inverseBallP28N25).1, (inverseBallP28N26).1,
    (inverseBallP28N27).1, (inverseBallP28N28).1, (inverseBallP28N29).1,
    (inverseBallP28N30).1, (inverseBallP28N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
