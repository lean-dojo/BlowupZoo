/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# The model polynomials vanish at the labels outside the set of model labels

Sums over the harmonics of the model of the given field on a cell are cut down to the finite set
`Breakdown.CertCell.Assembly.modelLabels`. The one theorem,
`Breakdown.CertCell.Assembly.modelPlaneValues_eq_zero_of_not_mem`, allows it: if each of the four
model fields vanishes off its own label set, then at `α ∉ modelLabels D K` all four plane values
vanish on the cell. `NavierStokes.Unforced.CertCell.AssemblyPotentialGroups` and
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionDeactSplit` use it.

## Motivation

The model of the given field on a cell is a family of polynomials indexed by labels of
harmonics. The set `modelLabels` keeps the labels at which one of them is not zero somewhere
on the cell. Sums over harmonics in the potential stage and in the row expansion are cut down
to this set. This module proves the fact that allows it. It serves the cell layer (question
`unforced`), in the assembly of the cell forms.

## The idea

The model has four fields: velocity, vorticity, strain and vorticity gradient, each with its
own finite set of labels. By definition `modelLabels D K` is the union of the four sets,
filtered by the condition that one of the four plane values is nonzero at some point of the
rectangle of the cell. Assume that each field vanishes on the rectangle at the labels outside
its own set. If a label `α` is not in `modelLabels D K`, then either it is in none of the
four sets, or the filter fails; in both cases all four plane values at `α` vanish on the
rectangle.

## Main results

* **all** `Breakdown.CertCell.Assembly.modelPlaneValues_eq_zero_of_not_mem`: for cell layer
  data `D`, a cell `K` and a label `α`, if each of the four model fields vanishes on the
  rectangle of `K` at the labels outside its label set and `α ∉ modelLabels D K`, then the
  plane values of the model velocity, vorticity, strain and vorticity gradient at `α` are
  zero at every point of the rectangle.

The module has only this theorem.

## Relations

`Breakdown.CertCell.Assembly.modelLabels` is defined in
`NavierStokes.Unforced.CertCell.StatementDefs`. The theorem is used by
`NavierStokes.Unforced.CertCell.AssemblyPotentialGroups` and
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionDeactSplit`. Its four hypotheses have the
form of four fields of `Breakdown.CertCell.Assembly.PotentialConditions`.

## What stays open

Nothing: the theorem is proved as stated. That each field vanishes outside its label set is a
hypothesis, a condition on the model polynomials.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus

variable {k : ℕ} {C : Type} {nE nM : ℕ}

/-- If `α ∉ modelLabels D K`, the plane values of the model velocity, vorticity, strain and
vorticity gradient at `α` are zero on the rectangle of the cell `K`. Here `α` is a label, and each
of the four model fields of the cell layer data `D` is assumed to vanish on the rectangle at the
labels outside its own label set. -/
theorem modelPlaneValues_eq_zero_of_not_mem (D : CellLayerData k C nE nM) (K : Fin D.mesh.count)
    (α : ℤ × ℤ)
    (hv : α ∉ D.model.velocity.labels K → ∀ p ∈ (D.mesh.box K).rect, ∀ a,
      D.model.velocity.planeValue D.mesh.box K α a p = 0)
    (hw : α ∉ D.model.vorticity.labels K → ∀ p ∈ (D.mesh.box K).rect, ∀ a,
      D.model.vorticity.planeValue D.mesh.box K α a p = 0)
    (hs : α ∉ D.model.strain.labels K → ∀ p ∈ (D.mesh.box K).rect, ∀ a b,
      D.model.strain.planeValue D.mesh.box K α a b p = 0)
    (hg : α ∉ D.model.vorticityGrad.labels K → ∀ p ∈ (D.mesh.box K).rect, ∀ a b,
      D.model.vorticityGrad.planeValue D.mesh.box K α a b p = 0)
    (hm : α ∉ modelLabels D K) (p : ℝ × ℝ) (hp : p ∈ (D.mesh.box K).rect) :
    (∀ a, D.model.velocity.planeValue D.mesh.box K α a p = 0) ∧
      (∀ a, D.model.vorticity.planeValue D.mesh.box K α a p = 0) ∧
      (∀ a b, D.model.strain.planeValue D.mesh.box K α a b p = 0) ∧
      (∀ a b, D.model.vorticityGrad.planeValue D.mesh.box K α a b p = 0) := by
  classical
  by_cases hu : α ∈ D.model.velocity.labels K ∪ D.model.vorticity.labels K ∪ D.model.strain.labels K
      ∪ D.model.vorticityGrad.labels K
  · have h : ¬ ∃ q ∈ (D.mesh.box K).rect,
        (∃ a, D.model.velocity.planeValue D.mesh.box K α a q ≠ 0) ∨
        (∃ a, D.model.vorticity.planeValue D.mesh.box K α a q ≠ 0) ∨
        (∃ a b, D.model.strain.planeValue D.mesh.box K α a b q ≠ 0) ∨
        (∃ a b, D.model.vorticityGrad.planeValue D.mesh.box K α a b q ≠ 0) := fun h =>
      hm (by unfold modelLabels; exact Finset.mem_filter.2 ⟨hu, h⟩)
    push Not at h
    exact h p hp
  · simp only [Finset.mem_union, not_or] at hu
    exact ⟨hv hu.1.1.1 p hp, hw hu.1.1.2 p hp, hs hu.1.2 p hp, hg hu.2 p hp⟩

end Assembly

end CertCell

end Breakdown
