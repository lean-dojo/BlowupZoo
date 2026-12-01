/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SharpCoreSt

/-!
# The sharp bound of a cell from the row identity, the unresolved rows and the charge bound

## Motivation

The bound for one cell has two sides that share one number `Q`: an inequality for the form of
the cell in the coefficients of a field, and an inequality for every choice of row
multipliers. This module names the three statements from which this pair follows, takes for
`Q` the unresolved row charge, and proves the implication. It serves the analogue with
fractional dissipation (the bound for one cell of the fractional cell system), and the cell
layer of the unforced chain reaches it too (question `unforced`).

## The idea

The pairing of a row field with the convection term of the unresolved part of a field equals
a form in the coefficients, `sharpRowForm`, plus twice a sum over the angular modes that the
cell neither resolves nor keeps in its band (`SharpRowIdentityStatement`). A second statement
bounds that sum: minus twice the sum is at most a weighted sum of squares of the multipliers
plus the unresolved row charge, an integral of weighted squares of the unresolved modes
(`UnresolvedRowClassStatement`). Adding the two gives the row side with `Q` equal to the
charge. The form side with the same `Q` is `SharpYChargeStatement`.

## Main results

* **definition** `Breakdown.CellCert.CellAnalysis.CellScalars.unresolvedRowPair`: for a mode
  `n` outside the resolved and band sets, the real part of the integral over the rectangle of
  the line weight times the pairings of the gradient mode and the velocity mode with the row
  couplings; zero for the other modes.
* **definition** `Breakdown.CellCert.CellAnalysis.CellScalars.unresolvedRowCharge`: the
  integral over the rectangle of `r` times the sum over the same modes of
  `2 rowWeight (velocityDev² |curl G_n|² + curlDev² |v_n|²)`, summed over the classes.
* **definition** `Breakdown.CellCert.CellAnalysis.SharpRowIdentityStatement`,
  `Breakdown.CellCert.CellAnalysis.UnresolvedRowClassStatement`,
  `Breakdown.CellCert.CellAnalysis.SharpYChargeStatement`,
  `Breakdown.CellCert.CellAnalysis.SharpRowPartStatement`: the row identity, the bound of the
  unresolved rows, the form inequality with the charge, and the row inequality with the
  charge. Each is for `1 < α < 5/4`, form data, cell data with an axisymmetric weight and an
  admissible tuple.
* **all** `Breakdown.CellCert.CellAnalysis.sharpRowPart_of`: `SharpRowIdentityStatement` and
  `UnresolvedRowClassStatement` imply `SharpRowPartStatement`.
* **all** `Breakdown.CellCert.CellAnalysis.sharpBound_of_parts`: `SharpRowPartStatement` and
  `SharpYChargeStatement` imply `SharpBoundStatement`, with `Q` the unresolved row charge.
* **all** `Breakdown.CellCert.CellAnalysis.sharpBound_of`: the three statements imply
  `SharpBoundStatement`.

## Relations

The conclusion `Breakdown.CellCert.CellAnalysis.SharpBoundStatement` and the forms are defined
in `NavierStokes.Unforced.FracCell.SharpCoreSt`. The three statements are derived from further
statements in `NavierStokes.Unforced.FracCell.SharpRowIdentity`,
`NavierStokes.Unforced.FracCell.UnresolvedRowClass` and
`NavierStokes.Unforced.FracCell.SharpYCharge`, and
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` closes them and uses `sharpBound_of`.
`unresolvedRowPair` is also used by `NavierStokes.Unforced.FracCell.RowModeUnfolded`.

## What stays open

The three statements are hypotheses here; this module proves only the implication.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

namespace CellScalars

def unresolvedRowPair {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) {slots : ℕ}
    (R : CellRows N slots k) (x : FieldTuple k) (a : Fin N) (n : ℤ) : ℝ :=
  if n ∈ S.resolved ∪ S.band then 0 else
    (∫ p in K.rect, ((K.lineWeight p.1 : ℝ) : ℂ) *
      (entryPairing (fun i q => gradMode c.order n x.2.1 i q p) (rowCouplingStrain c K R a n p)
        + CellFormula.pairC (modeVec c.order n x.1 p.1 p.2) (rowCouplingVelocity c K R a n p))).re

def unresolvedRowCharge {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (Cl : CellClasses)
    (x : FieldTuple k) : ℝ :=
  ∫ p in K.rect, p.1 * ∑' n : ℤ, (if n ∈ S.resolved ∪ S.band then 0 else
    ∑ i, 2 * Cl.rowWeight i * (Cl.velocityDev i p ^ 2 * curlSq (fun a b => gradMode c.order n x.2.1 a b p)
      + Cl.curlDev i p ^ 2 * vecSq (modeVec c.order n x.1 p.1 p.2)))

end CellScalars

def SharpRowIdentityStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) {slots : ℕ}
      (R : CellRows N slots k), IsCellData α c K S B Cl R → IsAxisymmetricWeight c K →
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ μ : Fin N → ℝ, (∀ a ∉ R.rowSet, μ a = 0) →
      2 / (4 * Real.pi) * ∑ a ∈ R.rowSet, μ a * l2Pair (CellScalars.highCouplingField c K S x.1 x.2.1) (c.row a)
        = CellScalars.sharpRowForm c K S R B μ (sharpStrainCoef c K B x) (sharpVelocityCoef c K B x)
          + 2 * ∑ a ∈ R.rowSet, μ a * ∑' n : ℤ, CellScalars.unresolvedRowPair c K S R x a n

def UnresolvedRowClassStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) {slots : ℕ}
      (R : CellRows N slots k), IsCellData α c K S B Cl R → IsAxisymmetricWeight c K →
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ μ : Fin N → ℝ, (∀ a ∉ R.rowSet, μ a = 0) →
      -(2 * ∑ a ∈ R.rowSet, μ a * ∑' n : ℤ, CellScalars.unresolvedRowPair c K S R x a n)
        ≤ ∑ a ∈ R.rowSet, R.classRowWeight a * μ a ^ 2 + CellScalars.unresolvedRowCharge c K S Cl x

def SharpYChargeStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) {slots : ℕ}
      (R : CellRows N slots k), IsCellData α c K S B Cl R → IsAxisymmetricWeight c K →
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ ζ : Fin k → ℝ,
      CellScalars.localCellForm c K S Cl x.2.2.2.1 ζ x.1 x.2.1 x.2.2.1
          + CellScalars.sharpForm c K S R B (fun _ => 0) x.2.2.2.1 ζ x.1 x.2.1
              (sharpStrainCoef c K B x) (sharpVelocityCoef c K B x)
          + CellScalars.unresolvedRowCharge c K S Cl x
        ≤ (∫ p in K.rect, p.1 * ((∑' n : ℤ, modeLocalDensity c α x n p) + modeCoupling c x p
              + ∑ i, x.2.2.2.1 i * modeFieldPair c x.2.1 (c.modelActuatorGrad i) p))
          + (∑ i, 2 * ζ i * ∫ p in K.rect, p.1 * modeFieldPair c x.2.1 (c.modelPinField i) p)

def SharpRowPartStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) {slots : ℕ}
      (R : CellRows N slots k), IsCellData α c K S B Cl R → IsAxisymmetricWeight c K →
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ μ : Fin N → ℝ, (∀ a ∉ R.rowSet, μ a = 0) →
      CellScalars.sharpRowForm c K S R B μ (sharpStrainCoef c K B x) (sharpVelocityCoef c K B x)
          - ∑ a ∈ R.rowSet, R.classRowWeight a * μ a ^ 2
        ≤ CellScalars.unresolvedRowCharge c K S Cl x + 2 / (4 * Real.pi) *
            ∑ a ∈ R.rowSet, μ a * l2Pair (CellScalars.highCouplingField c K S x.1 x.2.1) (c.row a)

theorem sharpRowPart_of (hI : SharpRowIdentityStatement) (hC : UnresolvedRowClassStatement) :
    SharpRowPartStatement := by
  intro α h1 h2 k N c hc K S B Cl slots R hd hw x hx μ hμ
  have e := hI α h1 h2 c hc K S B Cl R hd hw x hx μ hμ
  have b := hC α h1 h2 c hc K S B Cl R hd hw x hx μ hμ
  linarith

theorem sharpBound_of_parts (hR : SharpRowPartStatement) (hY : SharpYChargeStatement) :
    SharpBoundStatement := by
  intro α h1 h2 k N c hc K S B Cl slots R hd hw x hx ζ
  exact ⟨CellScalars.unresolvedRowCharge c K S Cl x, hY α h1 h2 c hc K S B Cl R hd hw x hx ζ,
    fun μ hμ => hR α h1 h2 c hc K S B Cl R hd hw x hx μ hμ⟩

theorem sharpBound_of (hI : SharpRowIdentityStatement) (hC : UnresolvedRowClassStatement)
    (hY : SharpYChargeStatement) : SharpBoundStatement :=
  sharpBound_of_parts (sharpRowPart_of hI hC) hY

end CellAnalysis

end CellCert

end Breakdown
