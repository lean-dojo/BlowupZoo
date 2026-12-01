/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StFormulaProof

/-!
# The polarization of a real quadratic form gives back the form

## Motivation

The exact formula of a cell is defined as a matrix by polarization: its entries are
`(f(eᵢ + eⱼ) - f(eᵢ) - f(eⱼ))/2` for a function `f` of the coordinates. When does this
matrix have `f` as its quadratic form? This module proves it for every `f` that is a
quadratic form of some matrix. It serves the analogue with fractional dissipation, in the
cell calculus (question `unforced`).

## The idea

If `f(w) = wᵀ M w` for a real matrix `M`, not necessarily symmetric, then
`f(eᵢ + eⱼ) - f(eᵢ) - f(eⱼ) = M(i, j) + M(j, i)`. So the polarized matrix is `(M + Mᵀ)/2`,
and `wᵀ Mᵀ w = wᵀ M w`.

## Main results

* **general lemma** `Breakdown.CellCert.CellFormula.polarization`: the proposition
  `PolarizationStatement`: for a finite index set and a function `f` with
  `f(w) = wᵀ M w` for some matrix `M`, the quadratic form of `polarized f` at `w` is `f(w)`.
* **general lemma** `Breakdown.CellCert.CellFormula.FormulaPolar.polarized_eq`: under the same
  hypothesis, `polarized f = (1/2)(M + Mᵀ)`.
* **general lemma** `Breakdown.CellCert.CellFormula.FormulaPolar.quad_transpose`:
  `wᵀ Mᵀ w = wᵀ M w`.

## Relations

`Breakdown.CellCert.CellFormula.polarized`, `Breakdown.CellCert.CellFormula.IsRealQuadratic`
and the proposition are defined in `NavierStokes.Unforced.FracCell.StFormulaProof`. The
result is used by `NavierStokes.Unforced.FracCell.CellAnalysisAssembly`, as a hypothesis of
`Breakdown.CellCert.CellFormula.exactFormula_represents_of`.

## What stays open

Nothing: the lemma is a statement of linear algebra, proved in full generality as stated.
-/

@[expose] public section

open Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellFormula

namespace FormulaPolar

theorem quad_transpose {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) (w : ι → ℝ) :
    w ⬝ᵥ (Mᵀ *ᵥ w) = w ⬝ᵥ (M *ᵥ w) := by
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

theorem polarized_eq {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ) (M : Matrix ι ι ℝ)
    (hM : ∀ w, f w = w ⬝ᵥ (M *ᵥ w)) : polarized f = (1 / 2 : ℝ) • (M + Mᵀ) := by
  ext e e'
  simp only [polarized, hM, mulVec_add, dotProduct_add, add_dotProduct, mulVec_single,
    single_dotProduct, Matrix.smul_apply, Matrix.add_apply, transpose_apply, smul_eq_mul,
    Pi.smul_apply, col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one, one_mul]
  ring

end FormulaPolar

open FormulaPolar

theorem polarization : PolarizationStatement := by
  intro ι _ _ f hf w
  obtain ⟨M, hM⟩ := hf
  rw [polarized_eq f M hM, hM]
  simp only [Finite.quadValue, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add,
    quad_transpose, smul_eq_mul]
  ring

end CellFormula

end CellCert

end Breakdown
