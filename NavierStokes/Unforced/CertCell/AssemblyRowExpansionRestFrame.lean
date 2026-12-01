/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrame

/-!
# Statement: a polynomial field in the rotating frame is a trigonometric polynomial

The bound of the error piece needs the model field on the orbit of a point of the half plane,
written with the labels of the cell. `Breakdown.CertCell.Assembly.Internal.VecFieldFrameStatement`
says that, for a valid mesh and a field `F` closed under conjugation, the component `a` in the
rotating frame at almost every point `p` of a cell is `∑_α labelPhase α τ φ · planeValue α a p`.
Nothing is proved here: `NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestFrameFacts` proves
the proposition and `NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestError` takes it as a
hypothesis.

## Motivation

The model of the given profile is a field built from polynomials on the cells, one for each
label. The bound of the error piece needs its values on the orbit of a point of the half
plane, written with the labels. This module states that fact as a proposition. It serves the
cell calculus of the chain from a cell system (question `unforced`): the row moment
expansion.

## The idea

For a field `F` of the type `CellVecField` on a mesh, `F.field` is the field on space-time
defined by `F` in the frame that rotates with the angle, and `F.planeValue K α a p` is the
value of the label `α` in the cell `K` at the point `p` of the half plane. The statement says
that, for a valid mesh and a field that is closed under conjugation, at almost every point
`p` of a cell and for all `τ`, `φ`, the component `a` of the field at the rotated point, read
in the rotating frame (`fibVel`), equals `∑_α labelPhase α τ φ · planeValue α a p` over the
labels of the cell.

## Main results

* **definition** `Breakdown.CertCell.Assembly.Internal.VecFieldFrameStatement`: the
  proposition above, for all meshes, all fields of the type `CellVecField`, all orders `m`
  and all cells.

The module has only this definition.

## Relations

The module imports `NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrame`.
`Breakdown.CertCell.Assembly.Internal.vecFieldFrame` of
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestFrameFacts` proves the proposition,
and `Breakdown.CertCell.Assembly.errorPieceBound_of` of
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestError` takes it as a hypothesis.

## What stays open

The module states a proposition and proves nothing; the proof is in the next module.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal

open CellCert.CellAnalysis Bridge.Internal.MeanStretch Coercive.Internal.ModeRotation Coercive.StretchInternal

/-- The proposition that a polynomial vector field in the rotating frame is a trigonometric
polynomial in time and angle. That is, for a valid mesh and a field of the type `CellVecField` that
is closed under conjugation, at almost every point `p` of a cell and all `τ`, `φ`, the frame
components of the field are `∑ α, labelPhase m α τ φ * planeValue α a p`, the sum over the labels of
the field on the cell. -/
def VecFieldFrameStatement : Prop :=
  ∀ (M : CellMesh) (F : CellVecField M.count) (m : ℕ) (K : Fin M.count), IsCellMesh M →
    F.IsConjugateClosed M.box →
    ∀ᵐ p ∂(volume.restrict (M.box K).rect), ∀ τ φ : ℝ, ∀ a : Fin 3,
      ((fibVel (F.field M.box m) (planePoint p) τ φ a : ℝ) : ℂ)
        = ∑ α ∈ F.labels K, labelPhase m α τ φ * F.planeValue M.box K α a p

end Internal

end Assembly

end CertCell

end Breakdown
