/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.LocalFieldDefs2

/-!
# The orthonormal basis of a cell: expansion of pairings and the norm of a projection

The cell data hold the coefficients of the gradient modes in a polynomial basis of the cell that is
orthonormal for the weight `lineWeight`.
`Breakdown.CertCell.LocalField.Internal.AngularValue.coef_modeSum` shows that the coefficient is
linear in the mode: `B.coef K (modeSum C' X) j l = ∑ a, ∑ b, C' a b * B.coef K (X a b) j l` if each
`lineWeight · X a b` is integrable on the rectangle.
`NavierStokes.Unforced.CertCell.LocalComponentAngular` uses it to read the coefficients of a
combination of modes off the cell data.

## Motivation

The cell data contain the coefficients of the gradient modes in a basis of polynomials on
the cell that is orthonormal for the weight `lineWeight`. To express the angular energy by
the data, pairings with monomials and the norm of a projection must be written with these
coefficients. The module proves the needed identities. It serves the angular energy of a
cell in the cell calculus of the cell layer (question `unforced`).

## The idea

The basis functions `basisFn B j l` are products of a polynomial in `r` of degree `j` and a
polynomial in `z` of degree `l`, orthonormal on the rectangle with the weight `lineWeight`.
The leading coefficients are not zero, so the monomials `r^i z^k` with `i, k ≤ Q` are in the
span of the basis functions with `j, l ≤ Q`. For a function `ψ` of this span, the weighted
pairing of `g` with `ψ` is the sum of the coefficients of `ψ` times the coefficients of `g`.
For a cell that does not touch the axis the weight is one, the projection of `F` is the sum
of its coefficients times the basis functions, and its squared norm is the sum of the
squares of the coefficients.

## Main results

* **general lemma** `Breakdown.CertCell.LocalField.Internal.AngularValue.coef_modeSum`: the
  coefficient of a combination `modeSum C' X` is the combination of the coefficients.

There are 4 further lemmas: continuity of the basis functions, spans of powers, the
description of the polynomial space, and the basis functions as combinations of monomials.

## Relations

The module imports `NavierStokes.Unforced.CertCell.LocalFieldDefs2`; the bases
`CellBases` and their coefficients are defined in the library for fractional dissipation.
The lemmas are used in `NavierStokes.Unforced.CertCell.LocalComponentAngular`.

The module uses the shared lemmas `Breakdown.CellCert.CellEnergy.expand` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`, and
`Breakdown.CellCert.CellEnergy.orth2` and `Breakdown.CellCert.CellEnergy.mono_span` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.Core`.

The module uses the shared lemmas `Breakdown.CellCert.CellAnalysis.proj_norm` of
`NavierStokes.Unforced.FracCell.CellDataDefsLemmas`.

## What stays open

Nothing: the lemmas hold for every valid cell box with valid bases.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ComplexOrder

noncomputable section

namespace Breakdown.CertCell.LocalField.Internal.AngularValue

open SteadyCert CellCert CellCert.Assembly CellCert.CellAnalysis CellCert.CellFormula CellCert.CellEnergy

/-- The coefficient of a combination `modeSum C' X` is the combination of the coefficients. That is,
`B.coef K (modeSum C' X) j l = ∑ a, ∑ b, C' a b * B.coef K (X a b) j l`, if
`K.lineWeight p.1 * X a b p` is integrable on `K.rect` for all `a`, `b`. -/
theorem coef_modeSum (K : CellBox) (B : CellBases) (C' : Fin 3 → Fin 3 → ℂ) (X : Fin 3 → Fin 3 → ℝ × ℝ → ℂ)
    (hint : ∀ a b, IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * X a b p) K.rect) (j l : ℕ) :
    B.coef K (modeSum C' X) j l = ∑ a, ∑ b, C' a b * B.coef K (X a b) j l := by
  have hI : ∀ a b, IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * X a b p *
      ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)) K.rect := fun a b =>
    (hint a b).mul_continuousOn (Complex.continuous_ofReal.comp (CellCert.CellEnergy.basis_continuous B j l)).continuousOn (CellCert.CellAnalysis.rect_compact K)
  unfold CellBases.coef modeSum
  have hpt : ∀ p : ℝ × ℝ, (K.lineWeight p.1 : ℂ) * (∑ a, ∑ b, C' a b * X a b p) *
      ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ) = ∑ a, ∑ b, C' a b * ((K.lineWeight p.1 : ℂ) *
        X a b p * ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)) := by
    intro p
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => (hI a b).const_mul _))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [integral_finsetSum _ (fun b _ => (hI a b).const_mul _)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [integral_const_mul]


end Breakdown.CertCell.LocalField.Internal.AngularValue
