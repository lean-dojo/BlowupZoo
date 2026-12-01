/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Trial.GradRowPrograms
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.WideRows
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaRows
public import NavierStokes.Nonuniqueness.Profile.TrigTableLiterals

/-!
# The programs of the gradient Gram matrix of the even inverse fields of the November data

## Motivation

The bound (4.80) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs, through
Remark 8 (p. 33), a matrix above the Gram matrix `∑ᵢ ∫ ⟨∂ᵢφⱼ, ∂ᵢφₖ⟩` of the gradients of the 18
even inverse fields over `ℝ³`. Which program does the kernel run for these fields, and which
numbers are stored?

## The idea

The fields are exact binary64 data: their rows are numerators on the grid `2⁻¹⁰³` in slots of 186
bits. The six first stages of the gradient factors are run in slots of 186 bits and rounded by
`2⁵⁹` into slots of 127 bits. The angular rows at the 613 nodes of the rule in `θ` are level 8's
stored rows `EvenInteraction.thetaRow`; their eleven Gram matrices with the integer sine weights
are stored columns. For a `β` row `1 ≤ a ≤ 302` the kernel checks that the weighted row Gram
matrix of the 18 fields is within `2³²⁰` of `2³²⁰` times stored integers (`trialGradCheckOf`).
The stored columns and the stored integers are computed by compiled code when their modules are
elaborated (`trialGradChunkOf`, `trialGradSumsOf`).

This module has definitions only, so that a change in a proof does not make the kernel repeat a
row. The columns are generated literals, so the programs here take the column function as an
argument.

## Main results

Definitions only (one example, the 18 even inverse fields of the November data).

* `trialGradRow j s a`: the rounded first stage `s` of field `j` at the `β` row `a`.
* `trialGradColumnOf m l'`: the column `l'` of the matrix `m`, as the kernel can compute it.
* `trialGradChunkOf m c cnt`: `cnt` columns of the matrix `m` from the column `8c`, for compiled
  code.
* `trialGradCheckOf G a S`: the check of the `β` row `a` against the `324` signed slots of width
  `128` of `S`, for the columns `G`.
* `trialGradSumsOf G a`: the stored value of the `β` row `a`, for compiled code.

## Relations

The rows are `Exact.Interaction.rad`, `pol`, `sw` (`ExactCert/Interaction/WideRows.lean`), which
`Exact.Interaction.fieldRows` identifies with the fields `November.rawInverseEven`. The words of
the rules 606 and 612 are level 8's `trigTableLiteral606` and `trigTableLiteral612`. The general
programs are in `Exact/Trial/GradRowPrograms.lean`. The twin for the mass is
`Exact/Trial/MassPrograms.lean`. The generated modules are `ExactCert/TrialGram/GradCols*.lean`,
`GradColumns.lean`, `GradRows*.lean` and `GradSums.lean`
(`Computation/Exact/generate-trial-grad.py`).

## What stays open

Nothing here: a definition proves nothing. That the stored columns are `trialGradColumnOf` is
not proved and not needed: `trialGradColumnsSound` (`ExactCert/TrialGram/GradColumnChecks.lean`)
puts every stored slot within half a unit of its scaled Gram entry. The bound of the gradient
form from the checks of the rows is in `Exact/Trial/GradFinal.lean`, and (4.80) is
`even_grad_amplification_le` (`ExactCert/TrialGram/GradBound.lean`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.SpectralProfile (trigTableLiteral606 trigTableLiteral612)

/-- The rounded first stage `s` of the gradient factors of field `j` at the `β` row `a`, for the
18 even inverse fields of the November data: the first stage in slots of 186 bits, rounded by
`2⁵⁹` into slots of 127 bits. -/
def trialGradRow : ℕ → ℕ → ℕ → ℕ :=
  gradRowStage 186 59 trigTableLiteral606 Interaction.rad Interaction.pol Interaction.sw

/-- The column `l'` of the stored matrix `m`: the Gram matrix of level 8's angular rows of the
two kinds of `m` at the 613 nodes of the rule in `θ`, with the integer weights of `m`, divided
by `2⁹⁴` (by `2²¹⁸` for `m = 9`) and rounded. -/
def trialGradColumnOf (m l' : ℕ) : ℕ :=
  angularGramColumn 233 613 (gradAngularWeight 612 trigTableLiteral612 m) (gradMatrixShift m)
    (EvenInteraction.thetaRow (gradMatrixRowKind m))
    (EvenInteraction.thetaRow (gradMatrixColKind m)) l'

/-- The columns `8c, …, 8c + cnt - 1` of the stored matrix `m` in one number. Compiled code
computes it once; it proves nothing. -/
def trialGradChunkOf (m c cnt : ℕ) : ℕ :=
  angularGramChunk 233 613 (gradAngularWeight 612 trigTableLiteral612 m) (gradMatrixShift m)
    (EvenInteraction.thetaRow (gradMatrixRowKind m))
    (EvenInteraction.thetaRow (gradMatrixColKind m)) c cnt

/-- **The check of the `β` row `a`** for the columns `G`. The weighted row Gram matrix of the
gradients of the 18 fields is within `2³²⁰` of `2³²⁰` times the signed slots of width `128` of
`S`, slot `18 i + j` for the fields `i`, `j`. -/
def trialGradCheckOf (G : ℕ → ℕ → ℕ) (a S : ℕ) : Bool :=
  rowPartialCheckOf 18 320 (fun m ↦ signedSlot 128 m S)
    (gradPartialOf trigTableLiteral606 trialGradRow G a)

/-- The stored value of the `β` row `a` for the columns `G`: the weighted row Gram matrix
divided by `2³²⁰` and rounded, in `324` signed slots of width `128`. Compiled code computes it
once; it proves nothing, and the kernel tests it with `trialGradCheckOf`. -/
def trialGradSumsOf (G : ℕ → ℕ → ℕ) (a : ℕ) : ℕ :=
  gradRowSums 18 320 186 59 606 trigTableLiteral606 (2 * a) Interaction.rad Interaction.pol
    Interaction.sw G (gradRowWeight trigTableLiteral606 a)

end NavierStokes.Nonuniqueness.Exact.November
