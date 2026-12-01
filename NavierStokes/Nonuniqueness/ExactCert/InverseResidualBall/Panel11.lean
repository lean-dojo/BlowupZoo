/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P11G0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P11G1
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P11G0
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.P11G1

/-!
# The kernel of the fields `Q ψ̄_a + P_a` of the even sector on panel `11`

## Motivation

What do the `32` nodes of panel `11` of the radial rule add to the Gram matrix on the ball of the
fields `Q ψ̄_a + P_a` of the certificate of (4.77)?

## The idea

Every node has passed its guards and the test of its table rows. The pair rows of the nodes,
widened to slots of `256` bits and multiplied by the integer weights of the nodes, are added by
compiled code, and the kernel checks the sum against the stored outputs of the nodes.

## Main results

* `inverseBallFlagsP11` (one example): the flag of every node of the panel is `1`.
* `inverseBallAbsP11` (one example): the test of the table sums passes at every node.
* `inverseBallPanelLitP11`, `inverseBallPanelP11` (one example): the literal is
  `inverseBallPanelSum 11` plus the bias.

## Relations

`inverseBallPanelSum`, `inverseBallOut`, `inverseBallAbsOk`
(`Exact/InverseResidual/BallPrograms.lean`), level 8's `gramNodeWeight` and `pairsWide`, the
nodes of `P11G0.lean` and `P11G1.lean`. `Total.lean` adds the panels.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `11` the output of `inverseBallOut` has `1` in its flag slot
`342`: the guards of the rows and the caps on the sums of absolute values pass. -/
theorem inverseBallFlagsP11 :
    ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut 11 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [inverseBallFlagP11N0, inverseBallFlagP11N1, inverseBallFlagP11N2,
    inverseBallFlagP11N3, inverseBallFlagP11N4, inverseBallFlagP11N5,
    inverseBallFlagP11N6, inverseBallFlagP11N7, inverseBallFlagP11N8,
    inverseBallFlagP11N9, inverseBallFlagP11N10, inverseBallFlagP11N11,
    inverseBallFlagP11N12, inverseBallFlagP11N13, inverseBallFlagP11N14,
    inverseBallFlagP11N15, inverseBallFlagP11N16, inverseBallFlagP11N17,
    inverseBallFlagP11N18, inverseBallFlagP11N19, inverseBallFlagP11N20,
    inverseBallFlagP11N21, inverseBallFlagP11N22, inverseBallFlagP11N23,
    inverseBallFlagP11N24, inverseBallFlagP11N25, inverseBallFlagP11N26,
    inverseBallFlagP11N27, inverseBallFlagP11N28, inverseBallFlagP11N29,
    inverseBallFlagP11N30, inverseBallFlagP11N31]

/-- At all `32` nodes of panel `11` the sums of the coefficients of the table rows pass their
test `inverseBallAbsOk`. -/
theorem inverseBallAbsP11 : ∀ i < 32, inverseBallAbsOk 11 i = true := by
  intro i hi
  interval_cases i
  exacts [(inverseBallP11N0).2, (inverseBallP11N1).2, (inverseBallP11N2).2,
    (inverseBallP11N3).2, (inverseBallP11N4).2, (inverseBallP11N5).2,
    (inverseBallP11N6).2, (inverseBallP11N7).2, (inverseBallP11N8).2,
    (inverseBallP11N9).2, (inverseBallP11N10).2, (inverseBallP11N11).2,
    (inverseBallP11N12).2, (inverseBallP11N13).2, (inverseBallP11N14).2,
    (inverseBallP11N15).2, (inverseBallP11N16).2, (inverseBallP11N17).2,
    (inverseBallP11N18).2, (inverseBallP11N19).2, (inverseBallP11N20).2,
    (inverseBallP11N21).2, (inverseBallP11N22).2, (inverseBallP11N23).2,
    (inverseBallP11N24).2, (inverseBallP11N25).2, (inverseBallP11N26).2,
    (inverseBallP11N27).2, (inverseBallP11N28).2, (inverseBallP11N29).2,
    (inverseBallP11N30).2, (inverseBallP11N31).2]

/-- The pair rows of the `32` nodes of panel `11` with the node weights, plus the bias. -/
def inverseBallPanelLitP11 : ℕ :=
  computed_nat% (Int.toNat (
      (gramNodeWeight 11 0 : ℤ) * pairsWide 342 inverseBallLitP11N0 +
      (gramNodeWeight 11 1 : ℤ) * pairsWide 342 inverseBallLitP11N1 +
      (gramNodeWeight 11 2 : ℤ) * pairsWide 342 inverseBallLitP11N2 +
      (gramNodeWeight 11 3 : ℤ) * pairsWide 342 inverseBallLitP11N3 +
      (gramNodeWeight 11 4 : ℤ) * pairsWide 342 inverseBallLitP11N4 +
      (gramNodeWeight 11 5 : ℤ) * pairsWide 342 inverseBallLitP11N5 +
      (gramNodeWeight 11 6 : ℤ) * pairsWide 342 inverseBallLitP11N6 +
      (gramNodeWeight 11 7 : ℤ) * pairsWide 342 inverseBallLitP11N7 +
      (gramNodeWeight 11 8 : ℤ) * pairsWide 342 inverseBallLitP11N8 +
      (gramNodeWeight 11 9 : ℤ) * pairsWide 342 inverseBallLitP11N9 +
      (gramNodeWeight 11 10 : ℤ) * pairsWide 342 inverseBallLitP11N10 +
      (gramNodeWeight 11 11 : ℤ) * pairsWide 342 inverseBallLitP11N11 +
      (gramNodeWeight 11 12 : ℤ) * pairsWide 342 inverseBallLitP11N12 +
      (gramNodeWeight 11 13 : ℤ) * pairsWide 342 inverseBallLitP11N13 +
      (gramNodeWeight 11 14 : ℤ) * pairsWide 342 inverseBallLitP11N14 +
      (gramNodeWeight 11 15 : ℤ) * pairsWide 342 inverseBallLitP11N15 +
      (gramNodeWeight 11 16 : ℤ) * pairsWide 342 inverseBallLitP11N16 +
      (gramNodeWeight 11 17 : ℤ) * pairsWide 342 inverseBallLitP11N17 +
      (gramNodeWeight 11 18 : ℤ) * pairsWide 342 inverseBallLitP11N18 +
      (gramNodeWeight 11 19 : ℤ) * pairsWide 342 inverseBallLitP11N19 +
      (gramNodeWeight 11 20 : ℤ) * pairsWide 342 inverseBallLitP11N20 +
      (gramNodeWeight 11 21 : ℤ) * pairsWide 342 inverseBallLitP11N21 +
      (gramNodeWeight 11 22 : ℤ) * pairsWide 342 inverseBallLitP11N22 +
      (gramNodeWeight 11 23 : ℤ) * pairsWide 342 inverseBallLitP11N23 +
      (gramNodeWeight 11 24 : ℤ) * pairsWide 342 inverseBallLitP11N24 +
      (gramNodeWeight 11 25 : ℤ) * pairsWide 342 inverseBallLitP11N25 +
      (gramNodeWeight 11 26 : ℤ) * pairsWide 342 inverseBallLitP11N26 +
      (gramNodeWeight 11 27 : ℤ) * pairsWide 342 inverseBallLitP11N27 +
      (gramNodeWeight 11 28 : ℤ) * pairsWide 342 inverseBallLitP11N28 +
      (gramNodeWeight 11 29 : ℤ) * pairsWide 342 inverseBallLitP11N29 +
      (gramNodeWeight 11 30 : ℤ) * pairsWide 342 inverseBallLitP11N30 +
      (gramNodeWeight 11 31 : ℤ) * pairsWide 342 inverseBallLitP11N31 +
      zBias 256 342))

/-- The literal of panel `11` is the sum of the `32` pair rows of its nodes with the integer
weights `gramNodeWeight` (scale `2 ^ 64`), in slots of `256` bits, plus `zBias 256 342`. -/
theorem inverseBallPanelP11 :
    (inverseBallPanelLitP11 : ℤ) = inverseBallPanelSum 11 + zBias 256 342 := by
  unfold inverseBallPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(inverseBallP11N0).1, (inverseBallP11N1).1, (inverseBallP11N2).1,
    (inverseBallP11N3).1, (inverseBallP11N4).1, (inverseBallP11N5).1,
    (inverseBallP11N6).1, (inverseBallP11N7).1, (inverseBallP11N8).1,
    (inverseBallP11N9).1, (inverseBallP11N10).1, (inverseBallP11N11).1,
    (inverseBallP11N12).1, (inverseBallP11N13).1, (inverseBallP11N14).1,
    (inverseBallP11N15).1, (inverseBallP11N16).1, (inverseBallP11N17).1,
    (inverseBallP11N18).1, (inverseBallP11N19).1, (inverseBallP11N20).1,
    (inverseBallP11N21).1, (inverseBallP11N22).1, (inverseBallP11N23).1,
    (inverseBallP11N24).1, (inverseBallP11N25).1, (inverseBallP11N26).1,
    (inverseBallP11N27).1, (inverseBallP11N28).1, (inverseBallP11N29).1,
    (inverseBallP11N30).1, (inverseBallP11N31).1]
  cega

end NavierStokes.Nonuniqueness.Exact.November
