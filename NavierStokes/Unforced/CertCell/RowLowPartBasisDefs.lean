/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.RowProfileDefs

/-!
# Polynomials on a cell and the two expansion statements

The row identity of a cell expands polynomial test fields in the bases of the cell, and the modules
of its proof share the definitions given here.
`Breakdown.CertCell.CellCalculus.IsBivariatePoly M N h` says that
`h(r, z) = ∑ i < M, k < N, a i k rⁱ zᵏ` with complex coefficients, and
`Breakdown.CertCell.CellCalculus.IsUnivariatePoly` is the same in one variable.
`Breakdown.CertCell.CellCalculus.SegmentTestExpansionStatement` and
`Breakdown.CertCell.CellCalculus.CellBasisExpansionStatement` state the expansions on a face segment
and on a cell. `NavierStokes.Unforced.CertCell.RowLowPartBasis` proves both.

## Motivation

The proof that a row moment is linear in the data of a cell expands polynomial test fields
in the bases of the cell. Several modules of that proof need a common notion of a polynomial
of bounded degree and the statements of the two expansions. This module defines them. It
serves the row expansion of the cell layer (question `unforced`).

## The idea

A bivariate polynomial of type `(M, N)` is a complex function on the plane of the form
`∑ i < M, k < N, a i k rⁱ zᵏ`; a univariate polynomial of type `N` is
`∑ i < N, a i uⁱ`. The first statement says that a univariate polynomial of type `N` equals
its expansion in the first `N` test polynomials of a face segment, when these are
orthonormal on the segment and have nonzero leading coefficients. The second says that a
bivariate polynomial of type `(N, N)` equals its expansion in the product basis of a cell
with the coefficients computed with the line weight. Nothing is proved here.

## Main results

The module has only definitions.

* **definition** `Breakdown.CertCell.CellCalculus.IsBivariatePoly`: `h` is a polynomial of
  degree below `M` in `r` and below `N` in `z`, with complex coefficients.
* **definition** `Breakdown.CertCell.CellCalculus.IsUnivariatePoly`: `f` is a polynomial of
  degree below `N` with complex coefficients.
* **definition** `Breakdown.CertCell.CellCalculus.SegmentTestExpansionStatement`: for a face
  segment `S` with `S.testCoef d d ≠ 0` for all `d` and `∫ test d · test d' = δ` on
  `[S.lo, S.hi]` for `d, d' < N`, every univariate polynomial `f` of type `N` satisfies
  `f(u) = ∑ d < N, (∫ f · test d) · test d (u)`.
* **definition** `Breakdown.CertCell.CellCalculus.CellBasisExpansionStatement`: for a cell
  box `K` with valid bases `B`, every bivariate polynomial `h` of type `(N, N)` is the sum
  over `j, l < N` of `c j l · basisValue B j l`, where `c j l` is the integral over the
  rectangle of `lineWeight · h · basisValue B j l`.

## Relations

The module imports `NavierStokes.Unforced.CertCell.RowProfileDefs`. The two statements are
proved in `NavierStokes.Unforced.CertCell.RowLowPartBasis` and used as hypotheses in
`NavierStokes.Unforced.CertCell.RowLowPartCore`,
`NavierStokes.Unforced.CertCell.RowLowPartBoundary`,
`NavierStokes.Unforced.CertCell.RowLowPartPressure`,
`NavierStokes.Unforced.CertCell.RowLowPartSegment`,
`NavierStokes.Unforced.CertCell.RowLowPartStrip` and
`NavierStokes.Unforced.CertCell.RowLowPartVolume`.
`Breakdown.CertCell.CellCalculus.IsBivariatePoly` is used in eight modules.

## What stays open

The module only states propositions. `NavierStokes.Unforced.CertCell.RowLowPartBasis` proves
both.
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown

namespace CertCell

namespace CellCalculus

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula

/-- `h` is a polynomial of degree below `M` in `r` and below `N` in `z`, with complex coefficients.
-/
def IsBivariatePoly (M N : ℕ) (h : ℝ × ℝ → ℂ) : Prop :=
  ∃ a : ℕ → ℕ → ℂ, ∀ p : ℝ × ℝ,
    h p = ∑ i ∈ Finset.range M, ∑ k ∈ Finset.range N, a i k * (p.1 : ℂ) ^ i * (p.2 : ℂ) ^ k

/-- `f` is a polynomial of degree below `N` with complex coefficients. -/
def IsUnivariatePoly (N : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ a : ℕ → ℂ, ∀ u : ℝ, f u = ∑ i ∈ Finset.range N, a i * (u : ℂ) ^ i

/-- The proposition that a polynomial of degree below `N` equals its expansion in the first `N` test
polynomials of a face segment. For a face segment `S` with `S.testCoef d d ≠ 0` for all `d` and `∫ u
in Set.Icc S.lo S.hi, S.test d u * S.test d' u = if d = d' then 1 else 0` for `d, d' < N`, every `f`
with `IsUnivariatePoly N f` satisfies `f u = ∑ d ∈ Finset.range N, (∫ w in Set.Icc S.lo S.hi, f w *
S.test d w) * S.test d u`. -/
def SegmentTestExpansionStatement : Prop :=
  ∀ (S : FaceSegment) (N : ℕ), (∀ d, S.testCoef d d ≠ 0) →
    (∀ d d', d < N → d' < N →
      ∫ u in Set.Icc S.lo S.hi, S.test d u * S.test d' u = if d = d' then 1 else 0) →
    ∀ f : ℝ → ℂ, IsUnivariatePoly N f →
      ∀ u : ℝ, f u = ∑ d ∈ Finset.range N, (∫ w in Set.Icc S.lo S.hi, f w * (S.test d w : ℂ)) * (S.test d u : ℂ)

/-- The proposition that a bivariate polynomial equals its expansion in the product basis of a cell,
with coefficients computed with the line weight. For a valid cell box `K` with valid bases `B` and
`h` with `IsBivariatePoly N N h`, `h p = ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, (∫ x in K.rect,
K.lineWeight x.1 * h x * basisValue B j l x) * basisValue B j l p` for every `p`. -/
def CellBasisExpansionStatement : Prop :=
  ∀ (K : CellBox) (B : CellBases), IsCellBox K → IsCellBases K B →
    ∀ (N : ℕ) (h : ℝ × ℝ → ℂ), IsBivariatePoly N N h →
      ∀ p : ℝ × ℝ, h p = ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
        (∫ x in K.rect, (K.lineWeight x.1 : ℂ) * h x * basisValue B j l x) * basisValue B j l p

end CellCalculus

end CertCell

end Breakdown
