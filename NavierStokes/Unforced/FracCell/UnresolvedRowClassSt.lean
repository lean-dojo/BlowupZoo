/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SharpBoundCore

/-!
# Statements for the cross term of the rows with the unresolved modes

## Motivation

The bound for the cross term between the rows of a cell and the unresolved angular modes is
proved in four steps: a pointwise inequality, the integrability of the density of each pair,
a bound for the squares of the rows of a class, and a bound for partial sums of the charge.
This module defines the pointwise densities and states the four steps as propositions. It
proves nothing. It serves the analogue with fractional dissipation, in the bound for one
cell (question `unforced`).

## The idea

All densities are functions of a point `p = (r, z)` of the rectangle of a cell. For a row
`a` and a mode `n`, `unresolvedPairAt` is the line weight times the pairing of the gradient
mode `G_n` and of the velocity mode `v_n` of the perturbation with the two couplings of the
row. The charge density `unresolvedChargePoint` weighs `curlSq G_n` and `vecSq v_n` with the
squares of the deviations of the classes of the cell and with the class weights.
`classRowSq` is the sum over the row modes of the squared norm of the combination
`∑ μ_a rowMode a` over the rows of one class. The four statements say how these densities
compare at a point and what bounds their integrals have.

## Main results

The module has definitions only.

* **definition** `Breakdown.CellCert.CellAnalysis.CellScalars.unresolvedPairAt`,
  `Breakdown.CellCert.CellAnalysis.CellScalars.unresolvedPairPoint`: the complex density
  `lineWeight r` times the sum of `entryPairing G_n (rowCouplingStrain a n)` and
  `vecPair v_n (rowCouplingVelocity a n)`; and its real part for `n` outside
  `S.resolved ∪ S.band`, zero for the other `n`.
* **definition** `Breakdown.CellCert.CellAnalysis.CellScalars.unresolvedChargePoint`: for
  `n` outside `S.resolved ∪ S.band` the sum over the classes `i` of
  `2 · rowWeight i · (velocityDev i p ² · curlSq G_n + curlDev i p ² · vecSq v_n)`, and zero
  for the other `n`.
* **definition** `Breakdown.CellCert.CellAnalysis.CellScalars.classRowSq`: for a class `i`,
  the sum over `m ∈ R.rowModes` of `vecSq (∑_a μ_a · rowMode c a m p)`, with `a` in the rows
  of the cell whose mode `rowModeOf a` lies in `Cl.resolvedPart i`.
* **definition** `Breakdown.CellCert.CellAnalysis.UnresolvedRowPointStatement`: for
  `1 < α < 5/4`, data with `IsFormData α c`, `IsCellData α c K S B Cl R` and
  `IsAxisymmetricWeight c K`, an admissible tuple `x`, `μ` that vanishes outside the rows of
  the cell, a point `p` of the open rectangle with `r ≠ 0` and a finite set `F` of integers,
  `-(2 ∑_a μ_a ∑_{n ∈ F} unresolvedPairPoint a n p)` is at most
  `r ∑_{n ∈ F} unresolvedChargePoint n p + ∑ᵢ r · classRowSq i p / rowWeight i`.
* **definition** `Breakdown.CellCert.CellAnalysis.UnresolvedPairIntegrableStatement`: for
  such data, a row `a` of the cell and `n` outside `S.resolved ∪ S.band`, `unresolvedPairAt`
  is integrable on the rectangle.
* **definition** `Breakdown.CellCert.CellAnalysis.ClassRowSqStatement`: for such data, every
  `μ` and every class `i`, `r · classRowSq i` is integrable on the rectangle and its integral
  is at most the sum of `μ_a²/(4π)` over the rows of the class.
* **definition** `Breakdown.CellCert.CellAnalysis.UnresolvedChargeFiniteStatement`: for such
  data, an admissible `x` and a finite set `F`, `r · ∑_{n ∈ F} unresolvedChargePoint n` is
  integrable on the rectangle and its integral is at most `unresolvedRowCharge c K S Cl x`.

## Relations

The module imports `NavierStokes.Unforced.FracCell.SharpBoundCore`, which defines the goal
`Breakdown.CellCert.CellAnalysis.UnresolvedRowClassStatement` and the integrated quantities
`Breakdown.CellCert.CellAnalysis.CellScalars.unresolvedRowPair` and
`Breakdown.CellCert.CellAnalysis.CellScalars.unresolvedRowCharge`. The statements are proved
in `NavierStokes.Unforced.FracCell.UnresolvedRowPoint`,
`NavierStokes.Unforced.FracCell.UnresolvedPairIntegrable`,
`NavierStokes.Unforced.FracCell.ClassRowSq` and
`NavierStokes.Unforced.FracCell.UnresolvedChargeFinite`.
`NavierStokes.Unforced.FracCell.UnresolvedRowClass` derives the goal from them.

## What stays open

Nothing is proved here. The four statements are proved in the modules named above.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

namespace CellScalars

def unresolvedPairAt {k N : ℕ} (c : FracCellData k N) (K : CellBox) {slots : ℕ}
    (R : CellRows N slots k) (x : FieldTuple k) (a : Fin N) (n : ℤ) (p : ℝ × ℝ) : ℂ :=
  ((K.lineWeight p.1 : ℝ) : ℂ) *
    (entryPairing (fun i q => gradMode c.order n x.2.1 i q p) (rowCouplingStrain c K R a n p)
      + CellFormula.pairC (modeVec c.order n x.1 p.1 p.2) (rowCouplingVelocity c K R a n p))

def unresolvedPairPoint {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) {slots : ℕ}
    (R : CellRows N slots k) (x : FieldTuple k) (a : Fin N) (n : ℤ) (p : ℝ × ℝ) : ℝ :=
  if n ∈ S.resolved ∪ S.band then 0 else (unresolvedPairAt c K R x a n p).re

def unresolvedChargePoint {k N : ℕ} (c : FracCellData k N) (S : CellScalars) (Cl : CellClasses)
    (x : FieldTuple k) (n : ℤ) (p : ℝ × ℝ) : ℝ :=
  if n ∈ S.resolved ∪ S.band then 0 else
    ∑ i, 2 * Cl.rowWeight i * (Cl.velocityDev i p ^ 2 * curlSq (fun a b => gradMode c.order n x.2.1 a b p)
      + Cl.curlDev i p ^ 2 * vecSq (modeVec c.order n x.1 p.1 p.2))

def classRowSq {k N : ℕ} (c : FracCellData k N) {slots : ℕ} (R : CellRows N slots k) (Cl : CellClasses)
    (μ : Fin N → ℝ) (i : Fin Cl.count) (p : ℝ × ℝ) : ℝ :=
  ∑ m ∈ R.rowModes, vecSq (fun b => ∑ a ∈ R.rowSet.filter (fun a => R.rowModeOf a ∈ Cl.resolvedPart i),
    ((μ a : ℝ) : ℂ) * rowMode c a m p b)

end CellScalars

def UnresolvedRowPointStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) {slots : ℕ}
      (R : CellRows N slots k), IsCellData α c K S B Cl R → IsAxisymmetricWeight c K →
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ μ : Fin N → ℝ, (∀ a ∉ R.rowSet, μ a = 0) →
    ∀ p ∈ Set.Ioo K.r₁ K.r₂ ×ˢ Set.Ioo K.z₁ K.z₂, p.1 ≠ 0 → ∀ F : Finset ℤ,
      -(2 * ∑ a ∈ R.rowSet, μ a * ∑ n ∈ F, CellScalars.unresolvedPairPoint c K S R x a n p)
        ≤ p.1 * ∑ n ∈ F, CellScalars.unresolvedChargePoint c S Cl x n p
          + ∑ i, p.1 * CellScalars.classRowSq c R Cl μ i p / Cl.rowWeight i

def UnresolvedPairIntegrableStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) {slots : ℕ}
      (R : CellRows N slots k), IsCellData α c K S B Cl R → IsAxisymmetricWeight c K →
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ a ∈ R.rowSet, ∀ n : ℤ, n ∉ S.resolved ∪ S.band →
      IntegrableOn (CellScalars.unresolvedPairAt c K R x a n) K.rect

def ClassRowSqStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) {slots : ℕ}
      (R : CellRows N slots k), IsCellData α c K S B Cl R → IsAxisymmetricWeight c K →
    ∀ μ : Fin N → ℝ, ∀ i : Fin Cl.count,
      IntegrableOn (fun p => p.1 * CellScalars.classRowSq c R Cl μ i p) K.rect ∧
      ∫ p in K.rect, p.1 * CellScalars.classRowSq c R Cl μ i p
        ≤ ∑ a ∈ R.rowSet.filter (fun a => R.rowModeOf a ∈ Cl.resolvedPart i), μ a ^ 2 / (4 * Real.pi)

def UnresolvedChargeFiniteStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) {slots : ℕ}
      (R : CellRows N slots k), IsCellData α c K S B Cl R → IsAxisymmetricWeight c K →
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ F : Finset ℤ,
      IntegrableOn (fun p => p.1 * ∑ n ∈ F, CellScalars.unresolvedChargePoint c S Cl x n p) K.rect ∧
      ∫ p in K.rect, p.1 * ∑ n ∈ F, CellScalars.unresolvedChargePoint c S Cl x n p
        ≤ CellScalars.unresolvedRowCharge c K S Cl x

end CellAnalysis

end CellCert

end Breakdown
