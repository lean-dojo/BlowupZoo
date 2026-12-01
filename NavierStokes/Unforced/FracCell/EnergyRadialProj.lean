/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.EnergyRadialPairing
public import NavierStokes.Unforced.FracCell.EnergyHeightProj

/-!
# Continuity and derivatives of the basis of a cell, and the low rows

## Motivation

The radial part of the energy of a cell needs small facts about the orthonormal polynomial
basis: continuity of the weight and of the basis, the derivative in `r` of a basis function
and of a combination, and the meaning of the low rows of the data vector. This module
collects them. It serves the analogue with fractional dissipation, in the bound of one cell;
the cell layer of the unforced equations also reaches it (question `unforced`).

## The idea

A basis function is a product `ρ_j(r) η_l(z)` of two polynomials, so its derivative in `r`
is `ρ_j'(r) η_l(z)`, and the derivative of a finite combination is the combination of the
derivatives. The low row of an array `C` applied to a vector that represents a field is the
combination, with the entries of `C`, of the basis coefficients of the gradient modes. By
linearity of the integral this is the basis coefficient of the strain field of `C`, if the
gradient modes are integrable on the rectangle.

## Main results

* **general lemma** `Breakdown.CellCert.CellEnergy.RadialProjInternal.row_value`: if `u` represents
  the field and the gradient modes of the mode `n` are integrable on the rectangle, then the
  low row of `C` with index `(j, l)` applied to `u` is the basis coefficient `(j, l)` of the
  strain field of `C`.
* **general lemma** `Breakdown.CellCert.CellEnergy.RadialProjInternal.deriv_basis_sum`: the radial
  derivative of a combination of basis functions is the combination of their radial slopes.
* **general lemma** `Breakdown.CellCert.CellEnergy.RadialProjInternal.slope_eq`,
  `Breakdown.CellCert.CellEnergy.RadialProjInternal.slope_cont`: the radial slope of a basis
  function is `ρ_j'(r) η_l(z)`, and it is continuous.

## Relations

The module imports `NavierStokes.Unforced.FracCell.EnergyRadialPairing` and
`NavierStokes.Unforced.FracCell.EnergyHeightProj`. The lemmas are used by
`NavierStokes.Unforced.FracCell.EnergyRadialParts`,
`NavierStokes.Unforced.CertCell.LocalComponentRadial` and
`NavierStokes.Unforced.CertCell.LocalRadialPieces`.

The module uses the shared lemmas `Breakdown.CellCert.CellAnalysis.lineWeight_cont`,
`Breakdown.CellCert.CellAnalysis.rpoly_cd` and
`Breakdown.CellCert.CellAnalysis.heightPoly_continuous` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`.

## What stays open

Nothing: the lemmas are proved as stated.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown.CellCert.CellEnergy.RadialProjInternal

open CellAnalysis CellFormula SteadyCert Assembly RadialForm

theorem slope_eq (B : CellBases) (j l : ℕ) (p : ℝ × ℝ) :
    radialSlope (basisFn B j l) p = deriv (B.radialPoly j) p.1 * B.heightPoly l p.2 := by
  show deriv (fun r => B.radialPoly j r * B.heightPoly l p.2) p.1 = _
  exact deriv_mul_const ((CellAnalysis.rpoly_cd B j).differentiable (by norm_num) p.1) _

theorem slope_cont (B : CellBases) (j l : ℕ) : Continuous (radialSlope (basisFn B j l)) := by
  have : radialSlope (basisFn B j l) = fun p => deriv (B.radialPoly j) p.1 * B.heightPoly l p.2 :=
    funext (slope_eq B j l)
  rw [this]
  exact (((CellAnalysis.rpoly_cd B j).continuous_deriv le_rfl).comp continuous_fst).mul
    ((CellAnalysis.heightPoly_continuous B l).comp continuous_snd)

/-- The radial derivative of a combination of basis functions is the combination of their radial
slopes. -/
theorem deriv_basis_sum (B : CellBases) (Q : ℕ) (c : Fin (Q + 1) → Fin (Q + 1) → ℂ) (p : ℝ × ℝ) :
    CellBox.radialDeriv (fun p => ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1), c j l * ((basisFn B j l p : ℝ) : ℂ)) p =
      ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1), c j l * ((radialSlope (basisFn B j l) p : ℝ) : ℂ) := by
  unfold CellBox.radialDeriv
  have h : ∀ j l : Fin (Q + 1), HasDerivAt (fun r : ℝ => c j l * ((basisFn B j l (r, p.2) : ℝ) : ℂ))
      (c j l * ((radialSlope (basisFn B j l) p : ℝ) : ℂ)) p.1 := by
    intro j l
    rw [slope_eq]
    have h1 : HasDerivAt (fun r => B.radialPoly j r * B.heightPoly l p.2)
        (deriv (B.radialPoly j) p.1 * B.heightPoly l p.2) p.1 :=
      (((CellAnalysis.rpoly_cd B j).differentiable (by norm_num) p.1).hasDerivAt).mul_const _
    exact (h1.ofReal_comp).const_mul (c j l)
  exact (HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun l _ => h j l).deriv

theorem row_value {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ}
    (K : CellBox) (B : CellBases) (I : LowIndex D modes Q q) (m : ℕ) (v : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (u : D → ℂ)
    (hR : Represents K B I m v G H u) (n : modes) (C : Fin 3 → Fin 3 → ℂ)
    (hint : ∀ a b, IntegrableOn (gradMode m n G a b) K.rect) (j l : Fin (Q + 1)) :
    CellFormula.linForm (lowRow I n C j l) u = B.coef K (strainField m n G C) j l := by
  have hcomp : IsCompact K.rect := isCompact_Icc.prod isCompact_Icc
  have h1 : CellFormula.linForm (lowRow I n C j l) u = ∑ a : Fin 3, ∑ b : Fin 3, C a b * u (I.strainSlot n a b j l) := by
    unfold CellFormula.linForm lowRow
    calc ∑ d, (∑ a : Fin 3, ∑ b : Fin 3, C a b * (if d = I.strainSlot n a b j l then 1 else 0)) * u d
        = ∑ d, ∑ a : Fin 3, ∑ b : Fin 3, C a b * ((if d = I.strainSlot n a b j l then 1 else 0) * u d) := by
          simp only [Finset.sum_mul, mul_assoc]
      _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ d, C a b * ((if d = I.strainSlot n a b j l then 1 else 0) * u d) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ a : Fin 3, ∑ b : Fin 3, C a b * u (I.strainSlot n a b j l) := by
          simp [ite_mul, Finset.sum_ite_eq']
  rw [h1]
  simp only [hR.strain]
  unfold CellBases.coef strainField
  simp only [Finset.mul_sum, Finset.sum_mul]
  have hi : ∀ a b : Fin 3, IntegrableOn (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * (C a b * gradMode m n G a b p) *
      ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)) K.rect := by
    intro a b
    have hc : ContinuousOn (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * C a b *
        ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)) K.rect := by
      apply Continuous.continuousOn
      exact ((Complex.continuous_ofReal.comp ((CellAnalysis.lineWeight_cont K).comp continuous_fst)).mul continuous_const).mul
        (Complex.continuous_ofReal.comp ((((CellAnalysis.rpoly_cd B j).continuous).comp continuous_fst).mul
          ((CellAnalysis.heightPoly_continuous B l).comp continuous_snd)))
    refine ((hint a b).continuousOn_mul hc hcomp).congr_fun (fun p _ => ?_) (measurableSet_Icc.prod measurableSet_Icc)
    ring
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hi a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext p
  ring

end Breakdown.CellCert.CellEnergy.RadialProjInternal
