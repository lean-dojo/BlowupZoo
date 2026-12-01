/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.Total
public import NavierStokes.Nonuniqueness.Exact.Forcing.OddQRule
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.Data

/-!
# The Gram matrix `GQ` of the odd fields `q_j^v` of the November data, enclosed

## Motivation

The matrix tests of (4.78), (4.81), (4.82) and `Θ_s^v` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 43-44) run on stored centres of the Gram matrix `GQ` of
the fields `q_j = Q ψ̄_j / λ̄_j` of the `25` retained odd eigenfunctions. The tightest of them
asks that every entry of `GQ` is within `2⁻¹² / 25` of its centre, and (4.87) uses the size of
the entries. Does the node family of the odd sector give that?

## The idea

The total of the family is one natural number. The kernel reads three facts from it: the parts
that multiply `π / 2` vanish, the diagonal entries of the Gram matrix of the fields `Q ψ̄_a` are
at most `96`, and each of the `625` rational entries read from the total is within
`1 / 204800` of the stored centre. With the flags of the `1280` nodes, the entries of `GQ` are
within `2.5 · 10⁻⁷` of the rational entries, and the two distances add up to less than
`1 / 102400 = 2⁻¹² / 25`.

## Main results

All for one example, the November data.

* `oddQTotal_piParts`, `oddQTotal_diag`, `oddQTotal_center`: the three facts about the total,
  kernel checks.
* `abs_gramQOdd_sub_total_le`: every entry of `GQ` is within `2.5 · 10⁻⁷` of the rational
  number `totalGramQ oddK6Lam oddQTotalLit i j`.
* `gramQOdd_enclosure`: every entry of `GQ` is within `1 / 102400` of `centerQ i j / 2 ^ 30`,
  with no hypothesis. It is the hypothesis `hQ` of `amplification_le_of_enclosures`,
  `thetaSBound_of_enclosures`, `residual_le_of_enclosures` and `abs_gramQOdd_le`
  (`ExactCert/OddMatrix/`).

## Relations

`abs_gramQOdd_sub_totalGramQ_le` (`Exact/Forcing/OddQRule.lean`), `totalGramQ`
(`Exact/Forcing/SectorQRule.lean`), `oddK6Lam` (`ExactCert/Capture/Odd/Vectors.lean`),
`oddQFlags`, `oddQTotal`, `oddQTotalLit` (`Total.lean`), `centerQ`
(`ExactCert/OddMatrix/Data.lean`), `gramQOdd` (`Exact/Candidates/OddGram.lean`). The theorems
of `ExactCert/OddMatrix/Enclosures.lean` use `gramQOdd_enclosure` for the matrix `GQ` in all
five bounds of the odd family. The twin for the even sector is
`ExactCert/EvenQGram/Bound.lean`, which tests the matrix read from its total directly and
proves (4.84).

The centres are floating-point values of a quadrature in Python, rounded to the grid `2⁻³⁰`.
They are not trusted: the check `oddQTotal_center` compares them with the matrix that the
kernel computes. The largest difference is `4.7 · 10⁻¹⁰`, half a unit of the grid (interpreter,
before the kernel build).

## What stays open

The five bounds of the odd family need more than `GQ`, which this family does not have. (4.81)
and (4.82) are proved with kernel programs of other families, and `Θ_s^v ≤ 33.6` with the
node family of the matrix `X` (`../OddCross/Bound.lean`, `OddMatrix.thetaSBound`). (4.78)
and (4.87) are `OddMatrix.residual_le` and `OddMatrix.eigenvalue_functional_le`, from three
more families of kernel checks (`../OddMatrix/OddFamilyBounds.lean`); the enclosure of `H` and
the bound of `b` are theorems (`../OddMatrix/MassEnclosure.lean`, `../OddFields/CrossFinal.lean`).
Of (4.87) it gives the bound `|GQ_ij| ≤ 5` of the entries; the residual of the solve of the
trial and the pairings of the residual columns with the eigenfunction are not covered.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics MeasureTheory
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Exact.OddMatrix
open scoped RealInnerProductSpace

/-- The slots of the total that hold the parts multiplying `π / 2` are `0`: every row of a field
`Q ψ̄_a` has one kind in the polar angle, so no pairing has such a part. -/
theorem oddQTotal_piParts : ∀ k < 325, signedSlot 256 (2 * k + 1) oddQTotalLit = 0 := by
  cega

/-- The diagonal slots of the total are at most `96 · 2 ^ 168`: the integrals `∫_Ω |Q ψ̄_a|²`
are at most `96`, up to the errors of the rule. -/
theorem oddQTotal_diag :
    ∀ a : Fin 25, signedSlot 256 (2 * pairIdx 25 a a) oddQTotalLit ≤ 96 * 2 ^ 168 := by
  cega

/-- **The rational entries read from the total are within `1 / 204800` of the stored centres**
of `GQ`, for all `625` entries: a comparison of rational numbers by the kernel. -/
theorem oddQTotal_center : ∀ i j : Fin 25,
    (centerQ i j : ℚ) / 2 ^ 30 - 1 / 204800 ≤ totalGramQ oddK6Lam oddQTotalLit i j ∧
      totalGramQ oddK6Lam oddQTotalLit i j ≤ (centerQ i j : ℚ) / 2 ^ 30 + 1 / 204800 := by
  cega

/-- **The Gram matrix `GQ` of the fields `q_j^v`.** Every entry `∫ ⟨q_i, q_j⟩` is within
`2.5 · 10⁻⁷` of the rational number read from the total of the node family of the odd
sector. -/
theorem abs_gramQOdd_sub_total_le (i j : Fin 25) :
    |gramQOdd i j - (totalGramQ oddK6Lam oddQTotalLit i j : ℝ)| ≤ 25 / 10 ^ 8 :=
  abs_gramQOdd_sub_totalGramQ_le oddQFlags oddQTotal oddQTotal_piParts oddQTotal_diag i j

/-- **The enclosure of `GQ` at the stored centres**, for the November data: every entry of the
Gram matrix of the fields `q_j = Q ψ̄_j / λ̄_j` of the `25` retained odd eigenfunctions is within
`1 / 102400 = 2⁻¹² / 25` of `centerQ i j / 2 ^ 30`. It is the hypothesis on `GQ` of the matrix
tests of (4.78), (4.81), (4.82) and `Θ_s^v`, and it gives the bound `|GQ_ij| ≤ 5` that (4.87)
uses; the trace `tr(GR·GQ)` of (4.87) is not covered. The node family proves it: the kernel of
the forcing rows at the `1280` nodes of the radial rule, summed, and compared with the
centres. -/
theorem gramQOdd_enclosure (i j : Fin 25) :
    |gramQOdd i j - (centerQ i j : ℝ) / 2 ^ 30| ≤ 1 / 102400 := by
  have h1 := abs_gramQOdd_sub_total_le i j
  obtain ⟨h2, h3⟩ := oddQTotal_center i j
  have h2' : (((centerQ i j : ℚ) / 2 ^ 30 - 1 / 204800 : ℚ) : ℝ) ≤
      (totalGramQ oddK6Lam oddQTotalLit i j : ℝ) :=
    Rat.cast_le.mpr h2
  have h3' : (totalGramQ oddK6Lam oddQTotalLit i j : ℝ) ≤
      (((centerQ i j : ℚ) / 2 ^ 30 + 1 / 204800 : ℚ) : ℝ) :=
    Rat.cast_le.mpr h3
  push_cast at h2' h3'
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

end NavierStokes.Nonuniqueness.Exact.November
