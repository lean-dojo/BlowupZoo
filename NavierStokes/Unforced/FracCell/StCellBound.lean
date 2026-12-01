/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.CellDataDefs

/-!
# Statements for the bound of one cell: mode densities and the comparison with the cell form

## Motivation

The bound of one cell compares a finite matrix with the integral of the local density of a
perturbation over the solid of the cell. The comparison goes through the half plane `(r, z)`:
the integral over the solid is written with the angular modes on the rectangle of the cell.
This module defines the densities of the modes and states the two propositions of this step.
It serves the analogue with fractional dissipation, in the bound of one cell (question
`unforced`); the cell layer of the unforced equations uses the definitions too.

## The idea

At a point `p = (r, z)` of the rectangle, `modeLocalDensity c α x n p` is the density of the
mode `n`: the weighted squares of the mode of the second derivative and of its curl part, plus
the density form of the gradient mode. `modeCoupling c x p` is the real part of the double sum
over the modes of the wave forms, with the modes of the model strain and of the model curl
gradient; it is the coupling of the perturbation with the model on the circle through `p`.
`modeFieldPair c G E p` is the real part of the sum over the modes of the pairings of the
gradient modes of `G` with the modes of `E`. The identity of Parseval on each circle and the
change to cylinder coordinates give the integral of the local density over the solid as `4π`
times the integral over the rectangle of `r` times the sum of these quantities; the factor
`4π` counts the angle and the mirror image `z ↦ -z`.

## Main results

The module has only definitions.

* **definition** `Breakdown.CellCert.CellAnalysis.IsAxisymmetricWeight`: on the circle through
  each point `p` of the rectangle of `K`, the weight of `c` is constant, equal to
  `sampleWeight c p`.
* **definition** `Breakdown.CellCert.CellAnalysis.IsModelMirror`: on the solid of `K`, away
  from `z = 0`, the model velocity, curl, strain, curl gradient, actuator gradients and pin
  fields are compatible with the mirror `z ↦ -z`; the curl and the curl gradient change sign.
* **definition** `Breakdown.CellCert.CellAnalysis.modeLocalDensity`,
  `Breakdown.CellCert.CellAnalysis.modeCoupling`,
  `Breakdown.CellCert.CellAnalysis.modeFieldPair`: the three quantities above.
* **definition** `Breakdown.CellCert.CellAnalysis.CellDensityModesStatement`: for
  `1 < α < 5/4`, form data, a cell box with an axisymmetric weight, a mirror compatible model
  and solid inside the cell region, and an admissible field: the integral of the local density
  over the solid is `4π ∫ r (∑ₙ modeLocalDensity n + modeCoupling + ∑ᵢ κᵢ modeFieldPair)` over
  the rectangle, with the model actuator gradients in the last term; and the integral of the
  pairing of `G` with each model pin field is `4π ∫ r · modeFieldPair`.
* **definition** `Breakdown.CellCert.CellAnalysis.CellFormBoundStatement`: for `1 < α < 5/4`,
  form data, cell data of a cell `K` with an axisymmetric weight, and a cell `K₂` of a cell
  split whose set is almost everywhere the solid of `K` and whose rows are the rows of the
  cell data, `4π · cellForm ≤ Sp.cellPart c α K₂ x ζ` for every admissible `x` and every `ζ`.

## Relations

The module builds on the cell data and the cell form of
`NavierStokes.Unforced.FracCell.CellDataDefs`.
`NavierStokes.Unforced.FracCell.CellDensityModes` derives the first proposition from the same
identity on almost every circle through a point of the rectangle;
`NavierStokes.Unforced.FracCell.CellFormBound` and
`NavierStokes.Unforced.FracCell.CellFormBoundSharp` derive the second from the first and a
bound for the modes of the cell. `NavierStokes.Unforced.FracCell.CellAnalysisAssembly` uses
both. `IsAxisymmetricWeight` is a hypothesis in some fifty further modules.

## What stays open

The module states the two propositions and does not prove them. The two symmetry conditions
are hypotheses on the data of a cell.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

variable {k N : ℕ}

def IsAxisymmetricWeight (c : FracCellData k N) (K : CellBox) : Prop :=
  ∀ p ∈ K.rect, ∀ θ : ℝ, c.weight (cylPoint p.1 θ p.2) = CellScalars.sampleWeight c p

def IsModelMirror (c : FracCellData k N) (K : CellBox) : Prop :=
  ∀ y ∈ K.solid, cylHeight y ≠ 0 → c.modelVelocity (mirror y) = mirror (c.modelVelocity y) ∧
    c.modelCurl (mirror y) = -mirror (c.modelCurl y) ∧
    (∀ u, c.modelStrain (mirror y) u = mirror (c.modelStrain y (mirror u))) ∧
    (∀ u, c.modelCurlGrad (mirror y) u = -mirror (c.modelCurlGrad y (mirror u))) ∧
    ∀ i, (∀ u, c.modelActuatorGrad i (mirror y) u = mirror (c.modelActuatorGrad i y (mirror u))) ∧
      (∀ u, c.modelPinField i (mirror y) u = mirror (c.modelPinField i y (mirror u)))

def modeLocalDensity (c : FracCellData k N) (α : ℝ) (x : FieldTuple k) (n : ℤ) (p : ℝ × ℝ) : ℝ :=
  (c.innerWeight - c.coercivity) * secondModeSq c.order n x.2.2.1 p
    + (c.splitVisc - c.innerWeight) * curlGradModeSq c.order n x.2.2.1 p
    + CellScalars.densityForm c α p (fun a b => gradMode c.order n x.2.1 a b p)

def modeCoupling (c : FracCellData k N) (x : FieldTuple k) (p : ℝ × ℝ) : ℝ :=
  (∑' n : ℤ, ∑' n' : ℤ,
    waveForm (CellScalars.strainMode c (n - n') p) (CellScalars.curlGradMode c (n - n') p)
      (CellScalars.curlGradMode c (n' - n) p)
      (fun a b => gradMode c.order n x.2.1 a b p) (modeVec c.order n x.1 p.1 p.2)
      (fun a b => gradMode c.order n' x.2.1 a b p) (modeVec c.order n' x.1 p.1 p.2)).re

def modeFieldPair (c : FracCellData k N) (G E : Space → (Space →L[ℝ] Space)) (p : ℝ × ℝ) : ℝ :=
  (∑' n : ℤ, entryPairing (fun a b => gradMode c.order n G a b p) (fun a b => modeMat c.order n E p.1 p.2 a b)).re

def CellDensityModesStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox), IsCellBox K → IsAxisymmetricWeight c K → IsModelMirror c K → K.solid ⊆ c.cellRegion →
    ∀ x : FieldTuple k, IsAdmissible c x →
      (∫ y in K.solid, CellSplit.localDensity c α x y) =
          4 * Real.pi * ∫ p in K.rect, p.1 * ((∑' n : ℤ, modeLocalDensity c α x n p) + modeCoupling c x p
            + ∑ i, x.2.2.2.1 i * modeFieldPair c x.2.1 (c.modelActuatorGrad i) p) ∧
        ∀ i, (∫ y in K.solid, entryInner (x.2.1 y) (c.modelPinField i y)) =
          4 * Real.pi * ∫ p in K.rect, p.1 * modeFieldPair c x.2.1 (c.modelPinField i) p

def CellFormBoundStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) (Sp : CellSplit k N)
      (R : CellRows N Sp.slots k), IsCellData α c K S B Cl R → IsAxisymmetricWeight c K →
    ∀ (K₂ : Fin Sp.cellCount), Sp.cell K₂ =ᵐ[volume] K.solid → (∀ a, Sp.rowCell a = K₂ ↔ a ∈ R.rowSet) →
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ ζ : Fin k → ℝ,
      4 * Real.pi * CellScalars.cellForm c K S R α B Cl x ζ ≤ Sp.cellPart c α K₂ x ζ

end CellAnalysis

end CellCert

end Breakdown
