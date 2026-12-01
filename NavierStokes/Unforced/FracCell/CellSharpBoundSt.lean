/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.CellFormBoundSharpSt

/-!
# The two parts of the sharp bound of a cell, as statements

Two propositions of different kinds give the sharp bound of a cell: the square integrability of the
functions whose coefficients enter the sharp form, and a core inequality. They are
`Breakdown.CellCert.CellAnalysis.SharpTargetSquareStatement` and
`Breakdown.CellCert.CellAnalysis.SharpCoreStatement`, the sharp bound with a single summability
condition. Square integrability is `Breakdown.CellCert.CellAnalysis.IsWeightedSquareOn`: `F` is
measurable on `K.rect` up to a null set and `w |F|²` is integrable there, `w` the line weight.
Nothing is proved here; `NavierStokes.Unforced.FracCell.CellSharpBound` derives the sharp bound from
the two.

## Motivation

The sharp bound of a cell is proved from two parts of different kinds: the square
integrability of the functions whose coefficients enter the sharp form, and a core inequality.
This module states the two parts. It serves the analogue with fractional dissipation, and the
cell layer of the unforced chain reaches it too (question `unforced`).

## The idea

A function `F` on the rectangle of a cell is weighted square integrable if it is measurable
and `w |F|²` is integrable there, with the line weight `w`. The first statement says that the
four families of functions that enter the targets of the sharp form have this property: the
folded strain field `yFolded`, the velocity field `yVelocity`, and the two row couplings. The
second statement is the sharp bound with only one summability condition, on the weighted
squares of the arrays `σ`, `τ` over the far indices.

## Main results

The module has definitions only.

* **definition** `Breakdown.CellCert.CellAnalysis.IsWeightedSquareOn`: `F` is almost everywhere
  strongly measurable on `K.rect` and `p ↦ K.lineWeight p.1 · ‖F p‖²` is integrable on `K.rect`.
* **definition** `Breakdown.CellCert.CellAnalysis.SharpTargetSquareStatement`: for
  `1 < α < 5/4`, form data, cell data with an axisymmetric weight, an admissible `x` and every
  `ζ`: the entries of `yFolded` for the modes of `R.yModes`, of `yVelocity` for the resolved
  modes, of `rowCouplingFolded` for the rows of the cell and the modes of the resolved set and
  the band, and of `rowCouplingVelocity` for the rows and the resolved modes, are weighted
  square integrable on `K`.
* **definition** `Breakdown.CellCert.CellAnalysis.SharpCoreStatement`: for the same data and
  every `μ` that vanishes outside `R.rowSet`, there are arrays `σ`, `τ` such that the series
  over the far indices of `symWeight · symSq σ + antiWeight · antiSq σ` (summed over
  `R.yModes`) plus `velWeight · vecSq τ` (summed over the resolved modes) is summable, and the
  inequality of `CellSharpBoundStatement` holds.

## Relations

The module imports `NavierStokes.Unforced.FracCell.CellFormBoundSharpSt` and is imported by
`NavierStokes.Unforced.FracCell.CellSharpBound`, `NavierStokes.Unforced.FracCell.SharpCoreSt`
and `NavierStokes.Unforced.FracCell.SharpTargetSquare`. `IsWeightedSquareOn` is used in six
other modules.

## What stays open

Nothing is proved here; the module only states the two propositions.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

/-- The condition that `F` is almost everywhere strongly measurable on the rectangle of the cell box
`K` and `p ↦ K.lineWeight p.1 · ‖F p‖²` is integrable there. -/
def IsWeightedSquareOn (K : CellBox) (F : ℝ × ℝ → ℂ) : Prop :=
  AEStronglyMeasurable F (volume.restrict K.rect) ∧ IntegrableOn (fun p => K.lineWeight p.1 * ‖F p‖ ^ 2) K.rect

def SharpTargetSquareStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) {slots : ℕ}
      (R : CellRows N slots k), IsCellData α c K S B Cl R → IsAxisymmetricWeight c K →
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ ζ : Fin k → ℝ,
      (∀ n ∈ R.yModes, ∀ a b : Fin 3,
          IsWeightedSquareOn K (fun p => CellScalars.yFolded c K S x.2.2.2.1 ζ x.1 x.2.1 n p a b)) ∧
      (∀ n ∈ S.resolved, ∀ a : Fin 3,
          IsWeightedSquareOn K (fun p => CellScalars.yVelocity c K S x.1 x.2.1 n p a)) ∧
      (∀ r ∈ R.rowSet, ∀ n ∈ S.resolved ∪ S.band, ∀ a b : Fin 3,
          IsWeightedSquareOn K (fun p => CellScalars.rowCouplingFolded c K S R r n p a b)) ∧
      (∀ r ∈ R.rowSet, ∀ n ∈ S.resolved, ∀ a : Fin 3,
          IsWeightedSquareOn K (fun p => CellScalars.rowCouplingVelocity c K R r n p a))

def SharpCoreStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) {slots : ℕ}
      (R : CellRows N slots k), IsCellData α c K S B Cl R → IsAxisymmetricWeight c K →
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ ζ : Fin k → ℝ, ∀ μ : Fin N → ℝ, (∀ a ∉ R.rowSet, μ a = 0) →
      ∃ (σ : ℤ → ℕ → ℕ → Fin 3 → Fin 3 → ℂ) (τ : ℤ → ℕ → ℕ → Fin 3 → ℂ),
        Summable (fun jl : ℕ × ℕ => if S.degNear < max jl.1 jl.2 then
            (∑ n ∈ R.yModes, (S.symWeight n jl.1 jl.2 * symSq (σ n jl.1 jl.2)
              + S.antiWeight n jl.1 jl.2 * antiSq (σ n jl.1 jl.2)))
            + ∑ n ∈ S.resolved, S.velWeight n jl.1 jl.2 * vecSq (τ n jl.1 jl.2)
          else 0) ∧
        CellScalars.localCellForm c K S Cl x.2.2.2.1 ζ x.1 x.2.1 x.2.2.1
            + CellScalars.sharpForm c K S R B μ x.2.2.2.1 ζ x.1 x.2.1 σ τ
            - ∑ a ∈ R.rowSet, R.classRowWeight a * μ a ^ 2
          ≤ (∫ p in K.rect, p.1 * ((∑' n : ℤ, modeLocalDensity c α x n p) + modeCoupling c x p
                + ∑ i, x.2.2.2.1 i * modeFieldPair c x.2.1 (c.modelActuatorGrad i) p))
            + (∑ i, 2 * ζ i * ∫ p in K.rect, p.1 * modeFieldPair c x.2.1 (c.modelPinField i) p)
            + 2 / (4 * Real.pi) *
                ∑ a ∈ R.rowSet, μ a * l2Pair (CellScalars.highCouplingField c K S x.1 x.2.1) (c.row a)

end CellAnalysis

end CellCert

end Breakdown
