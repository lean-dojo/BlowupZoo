/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.ExteriorDefs

/-!
# Statements: the density outside the cells is nonnegative, by an inequality on rays

## Motivation

The quadratic form of a cell certificate is split into the cells and the exterior of the cell
region. No matrix covers the exterior; there the integral of the local density has to be
nonnegative. The proof uses a pointwise lower bound of the density and an inequality of Hardy
type on the exterior of a star shaped region. This module states the steps. It serves the
analogue with fractional dissipation, in the clause `exterior_bound` of a cell split (question
`unforced`); the cell layer of the unforced equations uses it too.

## The idea

Outside the cell region the exterior data bound the strain and the gradient of the curl of the
centre profile. With these bounds, the local density at a point `y` is at least
`a(y) |G|² - b(y) |v|² - c(y) |v| |G|`, where `a(y)` is bounded from below, and `|y|² b(y)` and
`|y| c(y)` from above, by constants of the exterior data. The exterior is, up to a null set,
the region `rayRegion R = {y : R(y) < |y|}` for a radius function `R` that is constant on rays
and bounded between two positive numbers. On each ray, `∫ g² ≤ 4 ∫ r² (g')²` over `r > a` for
`g` of class `C¹` with compact support; integration over the directions gives
`∫ |v|²/|y|² ≤ 4 ∫ |∇v|²` over the region, first for smooth fields and then for fields with a
weak gradient. With the clause `exterior_test` of the exterior data the negative terms are
absorbed.

## Main results

The module has only definitions.

* **definition** `Breakdown.CellCert.Exterior.rayRegion`: the set of the points `y` with
  `R(y) < |y|`.
* **definition** `Breakdown.CellCert.Exterior.RayLineStatement`: for `a > 0` and `g` of class
  `C¹` with compact support, `∫ g² ≤ 4 ∫ r² (g')²` over `r > a`.
* **definition** `Breakdown.CellCert.Exterior.RaySmoothStatement`,
  `Breakdown.CellCert.Exterior.RayWeakStatement`: for measurable `R` with `R₀ ≤ R ≤ R₁`,
  `R₀ > 0` and `R(t y) = R(y)` for `t > 0`, `∫ |u|²/|y|² ≤ 4 ∫ |∇u|²` over `rayRegion R`; for
  smooth `u` with compact support, and for `v` in `L⁶` with a square integrable weak gradient,
  where the left integrand is also integrable.
* **definition** `Breakdown.CellCert.Exterior.ExteriorPointwiseStatement`: for `1 < α < 5/4`,
  form data, exterior data, an admissible field and a point `y` outside the cell region, the
  lower bound of the local density with the coefficients of the exterior data.
* **definition** `Breakdown.CellCert.Exterior.ExteriorNonnegStatement`,
  `Breakdown.CellCert.Exterior.ExteriorPartNonnegStatement`: under the same hypotheses the
  integral of the local density over the complement of the cell region is nonnegative; and
  `0 ≤ S.exteriorPart c α x` for a cell split whose cells have the cell region as their union.

## Relations

The conditions `IsExteriorData` on exterior data are defined in
`NavierStokes.Unforced.FracCell.ExteriorDefs`. The statements are proved in
`NavierStokes.Unforced.FracCell.RayLine`, `NavierStokes.Unforced.FracCell.RaySmooth`,
`NavierStokes.Unforced.FracCell.RayWeak`, `NavierStokes.Unforced.FracCell.ExteriorPointwise`,
`NavierStokes.Unforced.FracCell.ExteriorNonneg` and
`NavierStokes.Unforced.FracCell.ExteriorPart`, some of them from others of the list.
`NavierStokes.Unforced.CertCell.TailStatements` imports this module.

## What stays open

The module states the propositions and proves none. The bounds of the exterior data are
hypotheses on the centre profile outside the cells, which a cell system supplies.
-/

@[expose] public section

open MeasureTheory

open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CellCert

namespace Exterior

open SteadyCert Assembly

def rayRegion (R : Space → ℝ) : Set Space := {y | R y < ‖y‖}

/-- The proposition that for `a > 0` and `g` of class `C¹` with compact support,
`∫ g² ≤ 4 ∫ r² (g')²` over `r > a`. -/
def RayLineStatement : Prop :=
  ∀ (a : ℝ) (g : ℝ → ℝ), 0 < a → ContDiff ℝ 1 g → HasCompactSupport g →
    (∫ r in Set.Ioi a, g r ^ 2) ≤ 4 * ∫ r in Set.Ioi a, r ^ 2 * deriv g r ^ 2

def RaySmoothStatement : Prop :=
  ∀ (R : Space → ℝ) (R₀ R₁ : ℝ), Measurable R → 0 < R₀ → (∀ y, R₀ ≤ R y ∧ R y ≤ R₁) →
    (∀ (t : ℝ) (y : Space), 0 < t → R (t • y) = R y) →
    ∀ u : Space → Space, ContDiff ℝ ∞ u → HasCompactSupport u →
      (∫ y in rayRegion R, ‖u y‖ ^ 2 / ‖y‖ ^ 2) ≤ 4 * ∫ y in rayRegion R, entrySq (fderiv ℝ u y)

def RayWeakStatement : Prop :=
  ∀ (R : Space → ℝ) (R₀ R₁ : ℝ), Measurable R → 0 < R₀ → (∀ y, R₀ ≤ R y ∧ R y ≤ R₁) →
    (∀ (t : ℝ) (y : Space), 0 < t → R (t • y) = R y) →
    ∀ (v : Space → Space) (G : Space → (Space →L[ℝ] Space)), AEStronglyMeasurable v volume →
      MemLp v 6 volume → AEStronglyMeasurable G volume → Integrable (fun y => entrySq (G y)) →
      IsWeakGradientOf v G →
      IntegrableOn (fun y => ‖v y‖ ^ 2 / ‖y‖ ^ 2) (rayRegion R) ∧
        (∫ y in rayRegion R, ‖v y‖ ^ 2 / ‖y‖ ^ 2) ≤ 4 * ∫ y in rayRegion R, entrySq (G y)

def ExteriorPointwiseStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (e : ExteriorData), IsExteriorData α c e → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ y ∉ c.cellRegion,
        ExteriorData.gradientCoef c e α y * entrySq (x.2.1 y)
            - (traceFreeConst / 2) * e.waveCurlGradBound y / e.splitLength y * ‖x.1 y‖ ^ 2
            - traceFreeConst * e.meanCurlGradBound y * ‖x.1 y‖ * Real.sqrt (entrySq (x.2.1 y))
          ≤ CellSplit.localDensity c α x y

def ExteriorNonnegStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (e : ExteriorData), IsExteriorData α c e → ∀ x : FieldTuple k, IsAdmissible c x →
      0 ≤ ∫ y in c.cellRegionᶜ, CellSplit.localDensity c α x y

def ExteriorPartNonnegStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (e : ExteriorData), IsExteriorData α c e → ∀ (S : CellSplit k N),
      (⋃ K, S.cell K) = c.cellRegion →
      ∀ x : FieldTuple k, IsAdmissible c x → 0 ≤ S.exteriorPart c α x

end Exterior

end CellCert

end Breakdown
