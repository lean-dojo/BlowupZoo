/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeStatements
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# Statement of the credit bound of one patch

A credit patch is a rectangle of the half plane with a charge function, test functions and a complex
matrix `credit`. `Breakdown.CertCell.Bridge.CreditPatchBoundHolds` states that the form `credit` of
the plane data of a perturbation is at most the integral over the patch of `charge(p) |v_ξ(p)|² r`,
where `v_ξ` is a velocity mode. This is for patches with `IsCreditPatch` and perturbations whose
symmetries contain the flip `y ↦ (y₀, -y₁, -y₂)` without a time shift, with `ξ` the flipped patch
label. `NavierStokes.Unforced.CertCell.CreditPatchBound` proves it from four hypotheses, and
`NavierStokes.Unforced.CertCell.CreditLeavesBound` uses it.

## Motivation

A credit patch is a rectangle `[ρ₁, ρ₂] × [0, h]` of the half plane on the plane `z = 0`, with a
charge function, test functions and a complex matrix `credit`. The tree certificate may
count the quadratic form `credit` of the plane data of a perturbation as a gain, if this form
is paid by a charged integral of a velocity mode over the patch. This module states that
bound. It serves the cell calculus of the cell layer (question `unforced`).

## The idea

For a patch `R` and a perturbation `(v, G)`, the data are the moments of the trace on `z = 0`
of the axial component of the velocity mode with the label of the patch, against the test
functions of the segments of the patch. The proposition says: for every valid patch and every
perturbation whose symmetry set contains the reflection `z ↦ −z` without a time shift,
`credit(data) ≤ ∫_patch charge(p) |v_ξ(p)|² r dr dz`, where `v_ξ` is the mode of `v` with the
reflected label `ξ`, at the point `p = (r, z)` of the half plane.

## Main results

The module has only definitions.

* **definition** `Breakdown.CertCell.Bridge.CreditPatch.data`: the vector of the plane data of
  `(v, G)` on the patch `R`; the entry `d` is `velocityData` of the segment and of the test
  function that `R.dataOf d` names, for the label `R.label` and the axial component.
* **definition** `Breakdown.CertCell.Bridge.CreditPatchBoundHolds`: for every `R` with
  `IsCreditPatch R` and every perturbation with the reflection symmetry,
  `quadForm R.credit (R.data v G)` is at most the integral over `R.region` of
  `R.charge p · |modeVel (flipLabel R.label) v 0 (planePoint p)|² · r`.

## Relations

`Breakdown.CertCell.Bridge.CreditPatch` and `Breakdown.CertCell.Bridge.IsCreditPatch` are
defined in `NavierStokes.Unforced.CertCell.StatementDefs`, and
`Breakdown.CertCell.Bridge.PlaneSegment.velocityData` in
`NavierStokes.Unforced.CertCell.BridgeStatements`. `Breakdown.CertCell.Bridge.creditPatchBound`
(`NavierStokes.Unforced.CertCell.CreditPatchBound`) proves the proposition.
`NavierStokes.Unforced.CertCell.CreditLeavesBound` and
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` use it.

## What stays open

Nothing is proved here: the module states one proposition. That a patch satisfies
`IsCreditPatch` is a condition on the data of a cell system.
-/

@[expose] public section

open scoped ContDiff ENNReal ComplexOrder
open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

namespace CreditPatch

variable (R : CreditPatch)

/-- The vector of the plane data of `(v, G)` on the patch `R`. The entry `d` is `velocityData` of
the segment and of the test function that `R.dataOf d` names, for the label `R.label` and the axial
component. -/
def data (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) : Fin R.dataCount → ℂ :=
  fun d => (R.segment (R.dataOf d).1).velocityData R.label v G 2 (R.dataOf d).2

end CreditPatch

/-- The proposition that the credit form of the plane data of a perturbation on a patch is paid by a
charged integral of a velocity mode over the patch. That is, for every `R` with `IsCreditPatch R`
and every perturbation whose symmetry set contains the flip `flipPoint` with time shift zero,
`quadForm R.credit (R.data v G)` is at most the integral over `R.region` of `R.charge p · |modeVel
(flipLabel R.label) v 0 (planePoint p)|² · p.1`. -/
def CreditPatchBoundHolds : Prop :=
  ∀ (R : CreditPatch), IsCreditPatch R →
    ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
      (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
      IsPerturbation Γ P v G H g → (∃ γ ∈ Γ, (∀ y, γ.1 y = flipPoint y) ∧ γ.2 = 0) →
      Coupling.quadForm R.credit (R.data v G)
        ≤ ∫ p in R.region, R.charge p * cnormSq (modeVel (flipLabel R.label) v 0 (planePoint p)) * p.1

end Bridge

end CertCell

end Breakdown
