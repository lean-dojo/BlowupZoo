/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.VelocityTailSt
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis

/-!
# The projection on a rectangle is the composition of the projections in `r` and in `z`

## Motivation

The polynomial projection of a function on the rectangle of a cell can be computed in two
steps: first in `r` on each horizontal line, then in `z`. The bound of the velocity tail of a
cell uses this to reduce estimates on the rectangle to estimates in one variable. This module
holds the proof, and three lemmas on the weight of a cell. It serves the analogue with
fractional dissipation, in the analysis of one cell (question `unforced`). The module is also
in the import closure of the cell layer of the unforced equations.

## The idea

Let `F` be measurable on the rectangle `[r₁, r₂] × [z₁, z₂]` of a cell box with `w |F|²`
integrable, where `w` is the weight of the cell: `w(r) = r` if `r₁ = 0` and `w = 1` otherwise.
Write `P_r` for the projection of degree `d` in `r` with the weight `w`, applied on each line
`z = const`, and `P_z` for the projection of degree `d` in `z` with the weight `1`, applied on
each line `r = const`. The statement is `P_z (P_r F) = K.proj d d F` at every point `(r, z)`,
where `K.proj d d F` is the projection of `F` onto the polynomials of degree at most `d` in
each variable. The function `P_r F(·, z)` has the coefficients `G⁻¹ b(z)`, where `G` is the
Gram matrix of the monomials `1, r, ..., r^d` in `L²(w)` and `b(z)` is the vector of the
moments of `F(·, z)`. The Gram matrix is invertible, because a polynomial whose weighted square
has integral zero vanishes. Projecting in `z` gives the polynomial with the coefficient matrix
`G⁻¹ B (H⁻¹)ᵀ`, where `H` is the Gram matrix in `z` and `B` is the matrix of the moments of `F`
against `r^t z^k`. This matrix solves the normal equations `G C H = B` of the projection on the
rectangle, and the solution of these equations is unique. So the two polynomials are equal.

## Main results

* **general lemma** `Breakdown.CellCert.CellAnalysis.ProjCompose.Internal.cross_int`: if `F` is
  measurable on the rectangle of `K` with `K.lineWeight |F|²` integrable there and `T` is
  continuous, then `K.lineWeight · F · conj T` is integrable on the rectangle.

The module has 30 public declarations. Apart from the three lemmas above they are the
composition theorem described in the previous section and the steps of its proof.

## Relations

The composition statement and the two projections in one variable are defined in
`NavierStokes.Unforced.FracCell.VelocityTailSt`; the projection on the rectangle is
`Breakdown.CellCert.CellAnalysis.CellBox.proj`. `NavierStokes.Unforced.FracCell.ProjCoef` uses
the three lemmas on the weight. `NavierStokes.Unforced.FracCell.CellAnalysisAssembly` imports
the module for the bound of the velocity tail of a cell.

The module uses the shared lemma `Breakdown.CellCert.CellAnalysis.lineWeight_cont` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`.

The module uses the shared lemmas `Breakdown.CellCert.CellAnalysis.lineWeight_nonneg_of_mem` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`.

## What stays open

Nothing: the lemmas are proved as stated. The composition is proved for every cell box
(`IsCellBox K`), every degree `d` and every measurable `F` with `K.lineWeight |F|²` integrable
on the rectangle. The projections are defined by a choice with the default `0`; the proof
shows that the coefficients exist.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

namespace ProjCompose.Internal

/-- For a continuous `T`, the product `K.lineWeight · F · conj T` is integrable on the rectangle of
a cell box `K`. Here `F` is almost everywhere strongly measurable on the rectangle and
`K.lineWeight p.1 * ‖F p‖ ^ 2` is integrable there. -/
theorem cross_int (K : CellBox) {F : ℝ × ℝ → ℂ}
    (hFm : AEStronglyMeasurable F (volume.restrict K.rect))
    (hFi : IntegrableOn (fun p => K.lineWeight p.1 * ‖F p‖ ^ 2) K.rect)
    {T : ℝ × ℝ → ℂ} (hT : Continuous T) :
    IntegrableOn (fun p => (K.lineWeight p.1 : ℂ) * F p * (starRingEnd ℂ) (T p)) K.rect := by
  have hw := lineWeight_cont K
  have hTi : IntegrableOn (fun p : ℝ × ℝ => K.lineWeight p.1 * ‖T p‖ ^ 2) K.rect :=
    ((hw.comp continuous_fst).mul (hT.norm.pow 2)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  refine Integrable.mono' (hFi.add hTi) ?_ ?_
  · exact (((Complex.continuous_ofReal.comp (hw.comp continuous_fst)).aestronglyMeasurable).mul hFm).mul
      (Complex.continuous_conj.comp hT).aestronglyMeasurable
  · refine (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).2 (ae_of_all _ (fun p hp => ?_))
    have h0 : 0 ≤ K.lineWeight p.1 := lineWeight_nonneg_of_mem K hp.1
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, Complex.norm_conj, Pi.add_apply]
    nlinarith [sq_nonneg (‖F p‖ - ‖T p‖), norm_nonneg (F p), norm_nonneg (T p),
      mul_nonneg h0 (sq_nonneg (‖F p‖ - ‖T p‖))]

end ProjCompose.Internal

end CellAnalysis

end CellCert

end Breakdown
