/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPotentialModelTorusMean

/-!
# Statements: a field at a time and an angle, in the rotating frame

On a circle about the axis, at all times of a period, the model stage evaluates the given field and
its model in the frame of cylindrical coordinates. We state the eight facts it needs as propositions
and collect them in the structure `Breakdown.CertCell.Assembly.Internal.FrameFacts`, for example
that the frame matrix of `A` is bounded as an operator by `‖A‖`.
`Breakdown.CertCell.Assembly.Internal.frameFacts` proves the structure, which is a hypothesis of
`Breakdown.CertCell.Assembly.Internal.ModelPart.modelStage_of_point`.

## Motivation

The model stage evaluates the given field and its model at the points of one circle about
the axis, at all times of a period, and writes the matrices in the frame of cylindrical
coordinates. It needs eight facts about this operation. This module states them as
propositions and collects them in one structure. It serves the cell layer (question
`unforced`), in the model stage of the potential stage.

## The idea

For a matrix field `F`, a point `y`, a time `τ` and an angle `φ`, the frame matrix has the
entries of `F(τ, ρ_φ y)` in the basis rotated by `φ`, where `ρ_φ` is the rotation about the
axis. The eight propositions are: the frame matrix of the model field at a point of a cell
is the finite sum of its plane values times phases; the frame matrix of the symmetric part
is the symmetric part of the frame matrix; the frame matrix of the vorticity gradient of a
symmetric second derivative is the vorticity gradient of the frame array; the frame matrix
of `A` is bounded as an operator by `‖A‖`; the circle through a point of the rectangle of a
box lies in the solid of the box; the frame entries of a measurable field are measurable in
time and angle at almost every point of a cell, and the modes are measurable on the cell,
for gradients and for second derivatives; and the frame gradient and second derivative of a
field with finitely many harmonics are the finite sums of the modes times phases.

## Main results

* **definition** `Breakdown.CertCell.Assembly.Internal.FrameFacts`: the structure with the
  eight propositions as fields.
* **definition** `Breakdown.CertCell.Assembly.Internal.ModelFieldFrameStatement`: for a valid
  mesh and a matrix field of cell polynomials that is closed under conjugation, at almost
  every point of a cell and all `τ`, `φ`, the frame entries of the field are
  `∑ α, labelPhase m α τ φ * planeValue α`.
* **definition** `Breakdown.CertCell.Assembly.Internal.StrainFrameStatement`,
  `Breakdown.CertCell.Assembly.Internal.VorticityGradFrameStatement`: the two statements on
  the symmetric part and on the vorticity gradient.
* **definition** `Breakdown.CertCell.Assembly.Internal.RotatedBoundStatement`,
  `Breakdown.CertCell.Assembly.Internal.OrbitSolidStatement`: the operator bound and the
  statement on the circle through a point.
* **definition** `Breakdown.CertCell.Assembly.Internal.GradSectionStatement`,
  `Breakdown.CertCell.Assembly.Internal.SecondDerivSectionStatement`: the two measurability
  statements.
* **definition** `Breakdown.CertCell.Assembly.Internal.GivenExpansionStatement`: for a field
  with a harmonic expansion over a finite set `S` and a weak second derivative, the frame
  gradient equals `∑ β ∈ S, phase β * modeGrad β` at every point, and the frame second
  derivative equals the corresponding sum at almost every point of a cell.

The module has only these definitions.

## Relations

The module imports the torus definitions of
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelTorusMean`. The eight propositions are
proved in `NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFactsAlgebra`,
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFactsModel`,
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFactsSection` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFactsGiven`, and collected in
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFacts`. The structure is a
hypothesis of the model stage and of the sharp stage; the row expansion uses it through
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestFrame`.

## What stays open

The module states propositions and proves nothing.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal

open CellCert.CellAnalysis Bridge.Internal.MeanStretch Coercive.Internal.ModeRotation
  Coercive.StretchInternal

/-- The proposition that the frame matrix of a model field at a point of a cell is the finite sum of
its plane values times phases. That is, for a valid mesh and a matrix field of cell polynomials that
is closed under conjugation, at almost every point of a cell and all `τ`, `φ`, the frame entries of
the field are `∑ α, labelPhase m α τ φ * planeValue α`, the sum over the labels of the field on the
cell. -/
def ModelFieldFrameStatement : Prop :=
  ∀ (M : CellMesh) (F : CellMatField M.count) (m : ℕ) (K : Fin M.count), IsCellMesh M →
    F.IsConjugateClosed M.box →
    ∀ᵐ p ∂(volume.restrict (M.box K).rect), ∀ τ φ : ℝ, ∀ a b : Fin 3,
      ((fibGrad (F.field M.box m) (planePoint p) τ φ a b : ℝ) : ℂ)
        = ∑ α ∈ F.labels K, labelPhase m α τ φ * F.planeValue M.box K α a b p

def StrainFrameStatement : Prop :=
  ∀ (A : Space →L[ℝ] Space) (φ : ℝ) (a b : Fin 3),
    axialRot (-φ) (((1 / 2 : ℝ) • (A + ContinuousLinearMap.adjoint A)) (axialRot φ (unitVector b))) a
      = (axialRot (-φ) (A (axialRot φ (unitVector b))) a + axialRot (-φ) (A (axialRot φ (unitVector a))) b) / 2

def VorticityGradFrameStatement : Prop :=
  ∀ (B : Space →L[ℝ] Space →L[ℝ] Space), (∀ u w, B u w = B w u) → ∀ (φ : ℝ) (j l : Fin 3),
    axialRot (-φ) (CoerciveWeak.vortGradMap B (axialRot φ (unitVector l))) j
      = curlGradReal (fun i j' l' => axialRot (-φ) (B (axialRot φ (unitVector j')) (axialRot φ (unitVector l'))) i) j l

def RotatedBoundStatement : Prop :=
  ∀ (A : Space →L[ℝ] Space) (φ : ℝ) (u : Fin 3 → ℂ),
    cnormSq (fun a => ∑ b : Fin 3, ((axialRot (-φ) (A (axialRot φ (unitVector b))) a : ℝ) : ℂ) * u b)
      ≤ ‖A‖ ^ 2 * cnormSq u

def OrbitSolidStatement : Prop :=
  ∀ (K : CellBox) (p : ℝ × ℝ) (φ : ℝ), IsCellBox K → p ∈ K.rect → axialRot φ (planePoint p) ∈ K.solid

def GradSectionStatement : Prop :=
  ∀ (F : ℝ → Space → (Space →L[ℝ] Space)), AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume →
    ∀ K : CellBox, IsCellBox K →
      (∀ᵐ p ∂(volume.restrict K.rect), ∀ a b : Fin 3,
        AEStronglyMeasurable (fun z : ℝ × ℝ => fibGrad F (planePoint p) z.1 z.2 a b) boxMeasure) ∧
      ∀ (m : ℕ) (ι : ℤ × ℤ) (ab : Fin 3 × Fin 3),
        AEStronglyMeasurable (fun p => labelGrad m ι F p ab) (volume.restrict K.rect)

def SecondDerivSectionStatement : Prop :=
  ∀ (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)), AEStronglyMeasurable (fun z : ℝ × Space => H z.1 z.2) volume →
    ∀ K : CellBox, IsCellBox K →
      (∀ᵐ p ∂(volume.restrict K.rect), ∀ a b c : Fin 3,
        AEStronglyMeasurable (fun z : ℝ × ℝ => frameSecondDeriv H (planePoint p) z.1 z.2 a b c) boxMeasure) ∧
      ∀ (m : ℕ) (ι : ℤ × ℤ) (abc : Fin 3 × Fin 3 × Fin 3),
        AEStronglyMeasurable (fun p => labelHess m ι H p abc) (volume.restrict K.rect)

/-- The proposition that the frame gradient and the frame second derivative of a field with finitely
many harmonics are the finite sums of the modes times phases. That is, for `W` with a harmonic
expansion over a finite set `S` and a weak second derivative `HW`, the frame gradient equals
`∑ β ∈ S, phase β τ φ * modeGrad β` at every point, time and angle. On every valid box the frame
second derivative equals `∑ β ∈ S, phase β τ φ * modeSecondDeriv β` at almost every point of the
rectangle. -/
def GivenExpansionStatement : Prop :=
  ∀ (S : Finset (ℤ × ℤ)) (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (B : ℝ),
    Bridge.IsHarmonicExpansion S W HW → CoerciveWeak.IsWeakSecondDerivState W HW B → ∀ K : CellBox, IsCellBox K →
      (∀ (y : Space) (τ φ : ℝ) (a b : Fin 3),
        ((fibGrad (gradField W) y τ φ a b : ℝ) : ℂ) = ∑ β ∈ S, phase β τ φ * modeGrad β (gradField W) 0 y (a, b)) ∧
      ∀ᵐ p ∂(volume.restrict K.rect), ∀ (τ φ : ℝ) (a b c : Fin 3),
        ((frameSecondDeriv HW (planePoint p) τ φ a b c : ℝ) : ℂ)
          = ∑ β ∈ S, phase β τ φ * modeSecondDeriv β HW 0 (planePoint p) (a, b, c)

/-- Eight propositions on a field in the frame of cylindrical coordinates, collected as the fields
of one structure. They concern the frame matrix of the model field, of a symmetric part and of a
vorticity gradient, the operator bound of a frame matrix, the circle through a point of a box, the
measurability of frame entries and modes for gradients and second derivatives, and the expansion of
a field with finitely many harmonics. Each field is a statement, and
`Breakdown.CertCell.Assembly.Internal.frameFacts` proves the structure. -/
structure FrameFacts : Prop where
  model_field : ModelFieldFrameStatement
  strain : StrainFrameStatement
  vorticity_grad : VorticityGradFrameStatement
  rotated_bound : RotatedBoundStatement
  orbit_solid : OrbitSolidStatement
  grad_section : GradSectionStatement
  secondDeriv_section : SecondDerivSectionStatement
  given_expansion : GivenExpansionStatement

end Internal

end Assembly

end CertCell

end Breakdown
