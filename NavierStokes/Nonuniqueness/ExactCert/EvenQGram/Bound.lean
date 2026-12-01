/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.Total
public import NavierStokes.Nonuniqueness.Exact.Forcing.EvenQEnclosure
public import Upstream.SymLean.Numerics.LDLProposal
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.Total
public meta import NavierStokes.Nonuniqueness.Exact.Forcing.EvenQBound
public meta import Upstream.SymLean.Numerics.LDLProposal

/-!
# The bound (4.84) of the November data, and the Gram matrix of the fields `q_j^U`

## Motivation

(4.84) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) is `Θ_Q^U ≤ 5.25`: the
sum of the squares of the `18` coefficients of `G^U f` is at most `5.25 ‖f‖²` for every square
integrable `f`. Does the node family of the even sector give it?

## The idea

The total of the family is one natural number. The kernel reads four facts from it: the parts
that multiply `π / 2` vanish, the diagonal entries are at most `28`, and two integer matrices on
the grid `2⁻⁴⁰` made from its rational entries pass the dense `LDLᵀ` check, with factors that
compiled code proposes during elaboration. The first matrix is the centre of `5.25 I` minus the
Gram matrix, checked with the shift `2 / 1000`: with the flags of the `1280` nodes this is
(4.84), since the entries of the Gram matrix are within `1.3 · 10⁻⁷` of the rational entries.
The second is the upper matrix of the Gram matrix, checked with the shift `1 / 100`: it is the
matrix `U` of the spectral bounds of Remark 8, and the check shows that it is onto.

## Main results

All for one example, the November data.

* `evenQTotal_piParts`, `evenQTotal_diag`: the two facts about the total.
* `evenQCenter_ldlt`, `evenQUpper_ldlt`: the two dense checks.
* `abs_integral_inner_qEven_sub_evenQGramQ_le`: every entry `∫ ⟨q_a, q_b⟩`, `a ≤ b`, of the Gram
  matrix is within `1.3 · 10⁻⁷` of the rational number `evenQGramQ evenQTotalLit a b`.
* `even_coefficients_le : EvenCoefficientsLe`: the bound (4.84).

## Relations

`even_coefficients_le_of_total`, `evenQ_gram_enclosure` (`Exact/Forcing/EvenQEnclosure.lean`),
`evenQFlags`, `evenQTotal` (`Total.lean`), `evenQCenter`, `evenQUpper`
(`Exact/Forcing/EvenQBound.lean`), `CAS.Numerics.ldltProposal` (staged,
`Upstream/SymLean/Numerics/LDLProposal.lean`). The enclosure and `evenQUpper_ldlt` are the
hypotheses `henc`, `hU` of `even_amplification_le_of_ldltCheck`,
`even_grad_amplification_le_of_ldltCheck`, `even_forcing_le_of_ldltCheck`
(`Exact/Forcing/EvenQBound.lean`).

## What stays open

The bounds (4.77), (4.79), (4.80), (4.83) need the Gram matrices of the fields `φⱼ^U`, `∇φⱼ^U`,
`Fⱼ^U` and of the residuals, which this family does not have. (4.79) and (4.80) are proved
with the families of `../TrialGram/` (`November.even_amplification_le`,
`November.even_grad_amplification_le`).
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics MeasureTheory
open NavierStokes.Nonuniqueness.Ball
open scoped RealInnerProductSpace

/-- The slots of the total that hold the parts multiplying `π / 2` are `0`: every row of a field
`Q ψ̄_a` has one kind in the polar angle, so no pairing has such a part. -/
theorem evenQTotal_piParts : ∀ k < 171, signedSlot 256 (2 * k + 1) evenQTotalLit = 0 := by
  cega

/-- The diagonal slots of the total are at most `28 · 2 ^ 168`: the integrals
`∫_Ω |Q ψ̄_a|²` are at most `28`, up to the errors of the rule. -/
theorem evenQTotal_diag :
    ∀ a : Fin 18, signedSlot 256 (2 * pairIdx 18 a a) evenQTotalLit ≤ 28 * 2 ^ 168 := by
  cega

/-- A proposal of an `LDLᵀ` factor of the centre of `5.25 I` minus the Gram matrix, shifted by
`3 / 1000`, computed during elaboration. -/
def evenQCenterFactor : ℕ :=
  computed_nat% (ldltProposal 128 18 40 (evenQCenterN evenQTotalLit) (3 * 2 ^ 40 / 1000))

/-- **The centre of `5.25 I` minus the Gram matrix of the fields `q_j^U` is at least
`2 / 1000`**: the dense check passes with the proposed factor. -/
theorem evenQCenter_ldlt : ldltCheck (evenQCenter evenQTotalLit)
    (ldltFactor 128 evenQCenterFactor) (ldltDiagonal 128 evenQCenterFactor) 40 (2 / 1000) =
      true := by
  cega

/-- A proposal of an `LDLᵀ` factor of the upper matrix of the Gram matrix, shifted by `1 / 50`,
computed during elaboration. -/
def evenQUpperFactor : ℕ :=
  computed_nat% (ldltProposal 128 18 40 (evenQUpperN evenQTotalLit) (2 ^ 40 / 50))

/-- **The upper matrix of the Gram matrix of the fields `q_j^U` is at least `1 / 100`**: the
dense check passes with the proposed factor. So the upper matrix is onto. -/
theorem evenQUpper_ldlt : ldltCheck (evenQUpper evenQTotalLit)
    (ldltFactor 128 evenQUpperFactor) (ldltDiagonal 128 evenQUpperFactor) 40 (1 / 100) =
      true := by
  cega

/-- **The Gram matrix of the fields `q_j^U`.** For `a ≤ b` the entry `∫ ⟨q_a, q_b⟩` is within
`1.3 · 10⁻⁷` of the rational number read from the total of the node family. -/
theorem abs_integral_inner_qEven_sub_evenQGramQ_le {a b : Fin 18} (hab : a ≤ b) :
    |(∫ x, ⟪qEven a x, qEven b x⟫) - (evenQGramQ evenQTotalLit a b : ℝ)| ≤ 13 / 10 ^ 8 :=
  evenQ_gram_enclosure evenQFlags evenQTotal evenQTotal_piParts evenQTotal_diag hab

/-- **(4.84)**, p. 43 of arXiv:2509.25116v3: `Θ_Q^U ≤ 5.25`. For every square integrable `f`,
the sum of the squares of the coefficients `(λ̄_j)⁻¹ ⟨f, Q ψ̄_j⟩_Ω` of `G^U f` is at most
`5.25 ‖f‖²`. It is the largest eigenvalue of the Gram matrix of the fields `q_j^U`, bounded by
a dense `LDLᵀ` check of `5.25 I` minus the matrix that the node family of the even sector
computes, as the authors' code does with its own matrix. -/
theorem even_coefficients_le : EvenCoefficientsLe :=
  even_coefficients_le_of_total evenQFlags evenQTotal evenQTotal_piParts evenQTotal_diag
      evenQCenter_ldlt

end NavierStokes.Nonuniqueness.Exact.November
