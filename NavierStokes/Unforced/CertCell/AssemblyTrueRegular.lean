/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyStatements
public import NavierStokes.Unforced.CertCell.AssemblyTrueRegularParts

/-!
# The integrals of the cell layer are well defined for every perturbation

The assembly of the cell layer integrates quantities of an arbitrary perturbation over the cells of
the half plane, so these must be measurable and the mode profiles square integrable.
`Breakdown.CertCell.Assembly.trueFieldRegular_of_fieldRegular` shows that `FieldRegular D` implies
`TrueFieldRegular D`, the proposition that collects these facts. Each of its five parts is one lemma
of `NavierStokes.Unforced.CertCell.AssemblyTrueRegularParts`.
`Breakdown.CertCell.cellLayerParts_of_cell` and `Breakdown.CertCell.cellResidualFromConditions_of`
use the form `Breakdown.CertCell.Assembly.trueFieldRegularHolds` for all data.

## Motivation

The assembly of the cell layer integrates quantities of an arbitrary perturbation over the
cells of the half plane: the profile of each mode, the density of each mode, the stretch term.
Are these functions measurable, and are the profiles square integrable? This module proves the
proposition that collects the answers. It serves the cell layer, which derives the coercive
estimate of an extended certificate from a cell system (question `unforced`).

## The idea

`TrueFieldRegular D` has five parts. For each cell and each label `ι`, the profile of a
perturbation (the nine components of the gradient mode and the three of the velocity mode, at
the points `(r, z)` of the cell) is measurable, `r |profile|²` is integrable over the cell, and
these integrals are summable over `ι`. The density of each label and the mean of the stretch
form are measurable on each cell and on the exterior of the mesh. The stretch form is
measurable as a function of the point of the cell, the time and the angle. The modes of the
given field, of its gradient, of its second derivative and of its vorticity are measurable on
each cell. The hypothesis `FieldRegular D` asks for a valid mesh, an azimuthal order `≥ 1`, a
given field with a weak second derivative, admissible weights and measurable bounds. Each part
is one lemma of `NavierStokes.Unforced.CertCell.AssemblyTrueRegularParts`.

## Main results

* **all** `Breakdown.CertCell.Assembly.trueFieldRegular_of_fieldRegular`: for all cell layer
  data `D`, `FieldRegular D` implies `TrueFieldRegular D`.
* **all** `Breakdown.CertCell.Assembly.trueFieldRegularHolds`: the proposition
  `TrueFieldRegularHolds`, which is the same implication stated for all data.

## Relations

`Breakdown.CertCell.Assembly.FieldRegular` is defined in
`NavierStokes.Unforced.CertCell.StatementDefs`, and
`Breakdown.CertCell.Assembly.TrueFieldRegular` in
`NavierStokes.Unforced.CertCell.AssemblyStatements`. The proof calls
`Breakdown.CertCell.Assembly.Internal.TrueRegular.profile_regular`,
`Breakdown.CertCell.Assembly.Internal.TrueRegular.density_measurable_on`,
`Breakdown.CertCell.Assembly.Internal.TrueRegular.aesm_stretch_integrand` and
`Breakdown.CertCell.Assembly.Internal.TrueRegular.given_modes_measurable`.
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` and
`NavierStokes.Unforced.CertCell.CellLayerResidualClosed` use `trueFieldRegularHolds`.

## What stays open

Nothing in the statement: it is about measurability and integrability only. `FieldRegular D`
is a hypothesis here; `Breakdown.CertCell.cellJunctions_of_parts` derives it from the cell
hypothesis.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open Internal.TrueRegular in
/-- For all cell layer data `D`, `FieldRegular D` implies `TrueFieldRegular D`. So the profiles of
every cell tuple are measurable and square integrable with the weight `r`, summably over the labels,
and the densities, the stretch integrand and the modes of the given field are measurable. The proof
gives each of the five parts by one lemma: `Internal.TrueRegular.profile_regular`,
`density_measurable_on` on a cell and on the exterior, `aesm_stretch_integrand` and
`given_modes_measurable`. -/
theorem trueFieldRegular_of_fieldRegular {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (hF : FieldRegular D) : TrueFieldRegular D := by
  obtain ⟨B, hW⟩ := hF.model_state
  obtain ⟨e₁, e₂, e₃, hadm⟩ := hF.admissible
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K q v G H g κ F Pg ht
    exact profile_regular hF.azimuth_pos ht.perturbation (hF.mesh_valid.box_valid K)
  · intro q hq v G H g hv K
    exact density_measurable_on D (hadm q hq) (hF.bounds_measurable q hq) hW hv
      (rect_ae_le_halfPlane (hF.mesh_valid.box_valid K))
  · intro q hq v G H g hv K
    exact aesm_stretch_integrand hW hv.measurable_velocity hv.measurable_gradient
      (rect_ae_le_halfPlane (hF.mesh_valid.box_valid K))
  · intro K α
    exact given_modes_measurable hW D.azimuthOrder (rect_ae_le_halfPlane (hF.mesh_valid.box_valid K)) α
  · intro q hq v G H g hv
    exact density_measurable_on D (hadm q hq) (hF.bounds_measurable q hq) hW hv (inter_halfPlane_ae_le _)

/-- For all data, `FieldRegular D` implies `TrueFieldRegular D`: this is the proposition
`TrueFieldRegularHolds`. The proof is `trueFieldRegular_of_fieldRegular` applied to `D`. -/
theorem trueFieldRegularHolds : TrueFieldRegularHolds :=
  fun D hF => trueFieldRegular_of_fieldRegular D hF

end Assembly

end CertCell

end Breakdown
