/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.CellCalculusStatements
public import NavierStokes.Unforced.CertCell.BridgeCreditStatements
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# Statements on the evaluation of the credit forms

The initial state of the tree contains, for each credit patch, twice the credit form at a vector
`Breakdown.CertCell.CreditEval.creditData` read off the cell states. The proposition
`Breakdown.CertCell.CreditEval.CreditEvalMatchesHolds` says that this vector is the plane data of
the patch. `Breakdown.CertCell.CreditEval.CreditLeavesBoundHolds` says that twice the sum over the
patches of these credit forms is at most the sum over the cells of `creditShare`. Both assume
`CreditEvalConditions` (the second also a valid mesh and a mode class), and
`NavierStokes.Unforced.CertCell.CreditEvalLinks` and
`NavierStokes.Unforced.CertCell.CreditLeavesBound` derive them from other statements of the cell
layer.

## Motivation

The initial state of the tree contains, for each credit patch, twice the credit form at a
vector read off the cell states. Two statements make this term harmless: the vector is the
plane data of the patch, and the sum of the credit forms is paid by the credit shares of the
cells. This module states both. It serves the initial state bound of the cell layer
(question `unforced`).

## The idea

`creditData D R j` picks, for each datum `d` of the patch `j`, the coordinate `R.creditCoord j d`
of the state of the cell `R.creditOwner j d`. The first proposition says that this vector is
the vector `data` of the patch, the moments of the velocity mode on the plane `z = 0`. The
second says that twice the sum over the patches of the credit forms at these vectors is at
most the sum over the cells of `creditShare`, the charged integrals of the velocity modes
with the two labels of the patch over the part of the patch in the cell.

## Main results

The module has only definitions.

* **definition** `Breakdown.CertCell.CreditEval.creditData`: the vector described above, for a
  perturbation `(v, G, H)`, a pressure field `Pg`, numbers `κ`, `ζ` and port values `η`.
* **definition** `Breakdown.CertCell.CreditEval.CreditEvalMatchesHolds`: under
  `CreditEvalConditions D R`, for every parameter and every perturbation,
  `creditData D R j v G H Pg κ ζ η = (R.creditPatch j).data v G`.
* **definition** `Breakdown.CertCell.CreditEval.CreditLeavesBoundHolds`: for a valid mesh, a
  mode class and `CreditEvalConditions D R`, for every parameter and every perturbation,
  `2 Σⱼ quadForm (R.creditPatch j).credit (creditData D R j …) ≤ Σ_K creditShare D R K v`.

## Relations

`Breakdown.CertCell.CellCalculus.cellState` and `Breakdown.CertCell.CellCalculus.creditShare`
are defined in `NavierStokes.Unforced.CertCell.CellCalculusStatements`, and the data of a patch
in `NavierStokes.Unforced.CertCell.BridgeCreditStatements`.
`NavierStokes.Unforced.CertCell.CreditEvalLinks` proves the first proposition and
`NavierStokes.Unforced.CertCell.CreditLeavesBound` the second.
`NavierStokes.Unforced.CertCell.TopStatements` uses `creditData` in the initial state value and
`CreditLeavesBoundHolds` in `Breakdown.CertCell.creditLeavesBound_of_hypothesis`.

## What stays open

Nothing is proved here. `CreditEvalConditions D R` is a condition on the data of a cell
system.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder

noncomputable section

namespace Breakdown

namespace CertCell

namespace CreditEval

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus

variable {k : ℕ} {C : Type} {nE nM : ℕ}

/-- The vector that the cell states give for the credit patch `j`. For each datum `d` of the patch
it picks the coordinate `R.creditCoord j d` of the state of the cell `R.creditOwner j d`. The cell
state is `cellState` for a perturbation `(v, G, H)`, a pressure field `Pg`, numbers `κ`, `ζ` and
port values `η`. -/
def creditData (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (j : Fin R.creditCount)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) (κ ζ : Fin k → ℝ)
    (η : ℕ → ℂ) : Fin (R.creditPatch j).dataCount → ℂ :=
  fun d => cellState D.mesh (R.creditOwner j d) (R.layouts (R.creditOwner j d)) v G H Pg κ ζ
    (fun i => η (R.portKey (R.creditOwner j d) i)) (Sum.inl (Sum.inl (R.creditCoord j d)))

/-- The proposition that the vector read off the cell states is the plane data of the credit patch.
That is, under `CreditEvalConditions D R`, for every parameter and every perturbation, `creditData D
R j v G H Pg κ ζ η = (R.creditPatch j).data v G`. -/
def CreditEvalMatchesHolds : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D), CreditEvalConditions D R →
    ∀ q ∈ D.cert.params, ∀ v G H g, IsPerturbation D.cert.symmetries (D.cert.period q) v G H g →
      ∀ (Pg : ℝ → Space → Space) (κ ζ : Fin k → ℝ) (η : ℕ → ℂ) (j : Fin R.creditCount),
        creditData D R j v G H Pg κ ζ η = (R.creditPatch j).data v G

/-- The proposition that twice the sum over the patches of the credit forms at `creditData` is at
most the sum over the cells of `creditShare`. That is, for a valid mesh, a mode class and
`CreditEvalConditions D R`, for every parameter and every perturbation, `2 Σⱼ quadForm
(R.creditPatch j).credit (creditData D R j …) ≤ Σ_K creditShare D R K v`. -/
def CreditLeavesBoundHolds : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D), IsCellMesh D.mesh →
    Bridge.IsModeClass D.cert.symmetries D.azimuthOrder → CreditEvalConditions D R →
    ∀ q ∈ D.cert.params, ∀ v G H g, IsPerturbation D.cert.symmetries (D.cert.period q) v G H g →
      ∀ (Pg : ℝ → Space → Space) (κ ζ : Fin k → ℝ) (η : ℕ → ℂ),
        2 * ∑ j, Coupling.quadForm (R.creditPatch j).credit (creditData D R j v G H Pg κ ζ η)
          ≤ ∑ K, creditShare D R K v

end CreditEval

end CertCell

end Breakdown
