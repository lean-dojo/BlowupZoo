/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualBall.Total
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.BallEnclosure

/-!
# The Gram matrix on the ball of the fields `Q ψ̄_a + P_a` of the November data

## Motivation

`November.even_residual_le_of_tables` asks, as its hypothesis `hG`, for an enclosure of the Gram
matrix on the ball of radius `32` of the fields `P_a + Q ψ̄_a`, for (4.77) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43). Does the node family of the stored table give it, with a rational
matrix and a rational error?

## The idea

The total of the family is one natural number. The kernel reads two facts from it: the parts
that multiply `π / 2` vanish, and the diagonal entries are at most `2 ^ (-24)`. With the flags
and the table tests of the `1280` nodes, every entry of the Gram matrix is within `3.1 · 10⁻¹⁰` of
the rational entry read from the total (`inverseBall_gram_enclosure`).

## Main results

All for one example, the November data and the stored table.

* `inverseBallTotal_piParts`, `inverseBallTotal_diag`: the two facts about the total.
* `abs_integral_ball_inversePairing_sub_inverseBallGramQ_le`: for all `i`,
  `j` the integral over the ball of `inversePairing i j` is within `3.1 · 10⁻¹⁰` of
  `inverseBallGramQ inverseBallTotalLit i j`.
* `inverseBall_hG`: the same in the form of the hypothesis `hG` of `even_residual_le_of_tables`,
  with `tab = inverseTable`, `G = inverseBallGramQ inverseBallTotalLit` and `η = 3.1 · 10⁻¹⁰`.

## Relations

`inverseBallFlags`, `inverseBallAbs`, `inverseBallTotal` (`Total.lean`);
`inverseBall_gram_enclosure_all`, `inverseBall_hG_of_total`
(`Exact/InverseResidual/BallEnclosure.lean`). The twin for the fields `Q ψ̄_a` is
`ExactCert/EvenQGram/Bound.lean` (`evenQTotal_piParts`, `evenQTotal_diag`,
`abs_integral_inner_qEven_sub_evenQGramQ_le`).

## What stays open

Nothing here: the two checks of the total are kernel checks of this module. The other
hypotheses of `even_residual_le_of_tables` are proved elsewhere: `hout` is `inverseTable_hout`
(`ExactCert/InverseResidualOutside/Bound.lean`), and the operator part with the final inequality
is closed by `November.even_residual_le` (`ExactCert/OperatorRows/EvenResidualBound.lean`).
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics MeasureTheory
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball (pairIdx)
open NavierStokes.Nonuniqueness.FiniteRank (tableField)
open scoped RealInnerProductSpace

/-- The slots of the total that hold the parts multiplying `π / 2` are `0`: every row of a field
`Q ψ̄_a + P_a` has one kind in the polar angle, so no pairing has such a part. -/
theorem inverseBallTotal_piParts :
    ∀ k < 171, signedSlot 256 (2 * k + 1) inverseBallTotalLit = 0 := by
  cega

/-- The diagonal slots of the total are at most `2 ^ 144`: the integrals over the ball of
`|P_a + Q ψ̄_a|²` are at most `2 ^ (-24)`, up to the errors of the rule. -/
theorem inverseBallTotal_diag :
    ∀ a : Fin 18, signedSlot 256 (2 * pairIdx 18 a a) inverseBallTotalLit ≤ 2 ^ 144 := by
  cega

/-- **The Gram matrix on the ball of the fields `P_a + Q ψ̄_a`.** For all `i`, `j` the integral
over the ball of radius `32` of the pairing of the two fields is within `3.1 · 10⁻¹⁰` of the
rational number read from the total of the node family. -/
theorem abs_integral_ball_inversePairing_sub_inverseBallGramQ_le
    (i j : Fin 18) :
    |(∫ y in Metric.ball (0 : ℝ^3) 32, inversePairing i j y) -
        (inverseBallGramQ inverseBallTotalLit i j : ℝ)| ≤ 31 / 10 ^ 11 :=
  inverseBall_gram_enclosure_all inverseBallFlags inverseBallAbs
    inverseBallTotal inverseBallTotal_piParts inverseBallTotal_diag i j

/-- **The hypothesis `hG` of `even_residual_le_of_tables`** for the tables `inverseTable`, the
rational matrix `inverseBallGramQ inverseBallTotalLit` and the error `3.1 · 10⁻¹⁰`. -/
theorem inverseBall_hG (i j : Fin 18) :
    |(∫ y in Metric.ball (0 : ℝ^3) 32,
        ⟪tableField 22 (inverseTable i) y + Q y (psiEven i y),
          tableField 22 (inverseTable j) y + Q y (psiEven j y)⟫) -
        (inverseBallGramQ inverseBallTotalLit i j : ℝ)| ≤ 31 / 10 ^ 11 :=
  inverseBall_hG_of_total inverseBallFlags inverseBallAbs inverseBallTotal
    inverseBallTotal_piParts inverseBallTotal_diag i j

end NavierStokes.Nonuniqueness.Exact.November
