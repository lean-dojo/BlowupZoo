/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StEnergyProof

/-!
# Values of matrices built from rows, and a supremum as the inverse form

The energy matrices of a cell have the shape `R* Γ R`, where the rows of `R` are linear functionals
on the data vector, and the value of a matrix `Φ` at `u` is `Re(u* Φ u)`.
`Breakdown.CellCert.CellEnergy.RadialForm.value_formOfRows` computes this value for
`formOfRows rows Γ`: it is `Re(x* Γ x)`, where `x i` is the row `i` applied to `u`. The lemma holds
for every matrix `Γ`, and `Breakdown.CellCert.CellEnergy.RadialForm.formOfRows_eq` is the identity
`formOfRows rows Γ = R* Γ R` behind it. `NavierStokes.Unforced.FracCell.EnergyHeightParts` and four
other modules use the first lemma.

## Motivation

The energy matrices of a cell have the shape `R* Γ R` or `R* Γ⁻¹ R`, where the rows of `R`
are linear functionals on the data vector. The first shape gives a weighted norm, the second
a supremum over test functions. Which algebra turns the value of such a matrix into these
quantities? This module proves it for general Hermitian matrices. It serves the analogue with
fractional dissipation, in the bound of one cell; the cell layer of the unforced equations
also reaches it (question `unforced`).

## The idea

The value of a matrix `Φ` at a vector `u` is `Re(u* Φ u)`. For `Φ = R* Γ R` it is
`Re(x* Γ x)` with `x = R u`, the vector of the rows applied to `u`. Let `Γ` be Hermitian and
positive definite. The inequality of Cauchy and Schwarz for the form of `Γ` gives
`|c* Γ x|² / (c* Γ c) ≤ x* Γ x`, with equality at `c = x`. With `x = Γ⁻¹ b` this reads
`sup_c |c* b|² / (c* Γ c) = b* Γ⁻¹ b`.

## Main results

* **general lemma** `Breakdown.CellCert.CellEnergy.RadialForm.value_formOfRows`: the value of
  `formOfRows rows Γ` at `u` is `Re(x* Γ x)`, where `xᵢ` is the row `i` applied to `u`.
* **general lemma** `Breakdown.CellCert.CellEnergy.RadialForm.formOfRows_eq`: `formOfRows rows Γ` is
  the product `R* Γ R` with `R` the matrix of the rows.
* **general lemma** `Breakdown.CellCert.CellFormula.value_add` (in
  `NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellFormula`),
  `Breakdown.CellCert.CellEnergy.RadialForm.value_zero`: the value is additive in the matrix and
  vanishes for the zero matrix.

## Relations

`Breakdown.CellCert.CellEnergy.formOfRows` and `Breakdown.CellCert.CellFormula.quadFormValue`
are defined in `NavierStokes.Unforced.FracCell.StatementDefs`. The module is imported by
`NavierStokes.Unforced.FracCell.EnergyRadialPairing`. Its lemmas are used by
`NavierStokes.Unforced.FracCell.EnergyHeightParts`, `NavierStokes.Unforced.FracCell.EnergyHeight`,
`NavierStokes.Unforced.FracCell.EnergyRadial`, `NavierStokes.Unforced.FracCell.EnergyRadialParts`
and by `NavierStokes.Unforced.CertCell.LocalRadialPieces` and
`NavierStokes.Unforced.CertCell.LowSlotFormValue`.

The module uses the shared lemmas `PDE.Analysis.sSup_norm_sq_dotProduct_div_eq_inv`,
`PDE.Analysis.norm_sq_star_dotProduct_mulVec_div_le` and `PDE.Analysis.star_dotProduct_mulVec_conj_symm` of
`PDE.Analysis.LinearAlgebra.Matrix`, and `PDE.Analysis.ofReal_re_star_dotProduct_mulVec_self` of
`PDE.Analysis.LinearAlgebra.Matrix`.

## What stays open

Nothing: the lemmas are statements of linear algebra, proved in full generality as stated.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown.CellCert.CellEnergy.RadialForm

open CellAnalysis CellFormula

variable {D : Type} [Fintype D] [DecidableEq D]

theorem value_zero (u : D → ℂ) : quadFormValue (0 : Matrix D D ℂ) u = 0 := by
  unfold quadFormValue
  simp

/-- `formOfRows rows G` is the product `Rᴴ * G * R`, where `R = Matrix.of rows` is the matrix of the
rows. -/
theorem formOfRows_eq {ι : Type} [Fintype ι] (rows : ι → D → ℂ) (G : Matrix ι ι ℂ) :
    formOfRows rows G = (Matrix.of rows)ᴴ * G * Matrix.of rows := by
  ext d d'
  simp only [formOfRows, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

/-- The value `quadFormValue (formOfRows rows G) u` is `Re(x* G x)`, where
`x i = linForm (rows i) u` is the row `i` applied to `u`. -/
theorem value_formOfRows {ι : Type} [Fintype ι] (rows : ι → D → ℂ) (G : Matrix ι ι ℂ) (u : D → ℂ) :
    quadFormValue (formOfRows rows G) u =
      (star (fun i => CellFormula.linForm (rows i) u) ⬝ᵥ (G *ᵥ fun i => CellFormula.linForm (rows i) u)).re := by
  have hR : (fun i => CellFormula.linForm (rows i) u) = Matrix.of rows *ᵥ u := by
    ext i
    simp [CellFormula.linForm, Matrix.mulVec, dotProduct]
  rw [hR, formOfRows_eq]
  unfold quadFormValue
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

end Breakdown.CellCert.CellEnergy.RadialForm
