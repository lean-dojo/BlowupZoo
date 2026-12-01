/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeJetEntry

/-!
# Symmetry of the second derivative of the given field: statement and transfer to a cell layer

The assembly of the cell layer asks that the second derivative of the model be symmetric in its two
directions. `Breakdown.CertCell.GivenShape.FieldSecondSymmetric` is the proposition that
`shapeHess P D σ y u w = shapeHess P D σ y w u` for valid shape parameters and field data.
`Breakdown.CertCell.GivenShape.givenSecondSymmetric_of_jets` transfers it to cell layer data `D`
that come from a jet entry: under `JetParts` and the proposition,
`D.givenHess σ y u w = D.givenHess σ y w u`.
`NavierStokes.Unforced.CertCell.ShapeSecondSymmetricProof` proves the proposition from
`TypeOneKeySmooth` and `TypeTwoKeySmooth`, and `NavierStokes.Unforced.CertCell.CellLayerJunctions`
uses the transfer.

## Motivation

The assembly of the cell layer asks that the second derivative of the model be symmetric in
its two directions (field `hessian_symmetric` of `Assembly.FieldRegular`). For a model given
by shape data this is a statement about the tensor `shapeHess`. This module states it and
transfers it to the second derivative `D.givenHess` of cell layer data. It serves the coercive
clause of the extended certificate in the cell layer (question `unforced`).

## The idea

`FieldSecondSymmetric` says that for valid shape parameters and valid field data,
`shapeHess P D σ y u w = shapeHess P D σ y w u` for all directions `u`, `w`. If the data of a
cell layer come from a shape entry, `D.givenHess` is `shapeHess` of the entry, so it is
symmetric. A jet entry gives a shape entry, so the same holds for data that come from jets.

## Main results

* **definition** `Breakdown.CertCell.GivenShape.FieldSecondSymmetric`: the proposition above.
* **all** `Breakdown.CertCell.GivenShape.givenSecondSymmetric_of_entry`: assume
  `FieldSecondSymmetric`. For cell layer data `D`, instance data `X` and a shape entry `F` with
  `IsGivenShapeEntry D X F`: `D.givenHess σ y u w = D.givenHess σ y w u` for all `σ`, `y`,
  `u`, `w`.
* **all** `Breakdown.CertCell.GivenShape.givenSecondSymmetric_of_jets`: the same conclusion
  from `JetParts`, `FieldSecondSymmetric` and a jet entry `IsGivenJetEntry D X F J`.

## Relations

The entries are defined in `NavierStokes.Unforced.CertCell.ShapeStatements` and
`NavierStokes.Unforced.CertCell.ShapeJetEntry`. The proposition is proved in
`NavierStokes.Unforced.CertCell.ShapeSecondSymmetricProof`. The theorem
`givenSecondSymmetric_of_jets` is used by `Breakdown.CertCell.cellJunctions_of_parts` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`, for the data with the second derivative
before it is set to zero on the knots.

## What stays open

`FieldSecondSymmetric` is a hypothesis here; the library proves it. That the data of a cell
layer come from an entry is a hypothesis, which a cell system supplies.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

/-- The proposition that `shapeHess` is symmetric in its two directions. For `P` with
`IsShapeParams P` and `D` with `IsTimeFieldData D`, `shapeHess P D σ y u w = shapeHess P D σ y w u`
for all `σ`, `y`, `u`, `w`. -/
def FieldSecondSymmetric : Prop :=
  ∀ (P : ShapeParams) (D : TimeFieldData), IsShapeParams P → IsTimeFieldData D → ∀ σ y u w,
    shapeHess P D σ y u w = shapeHess P D σ y w u

/-- If `FieldSecondSymmetric` holds and `IsGivenShapeEntry D X F`, then
`D.givenHess σ y u w = D.givenHess σ y w u` for all `σ`, `y`, `u`, `w`. Here `D` is cell layer data,
`X` instance data and `F` a shape entry, and `FieldSecondSymmetric` says that `shapeHess` of valid
shape data is symmetric in its two directions. -/
theorem givenSecondSymmetric_of_entry (hs : FieldSecondSymmetric) {k : ℕ} {C : Type} {nE nM : ℕ}
    (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM) (F : GivenShapeEntry k)
    (hF : IsGivenShapeEntry D X F) : ∀ σ y u w, D.givenHess σ y u w = D.givenHess σ y w u := by
  rw [hF.givenHess_eq]
  exact hs F.params F.model hF.params_valid hF.model_valid

/-- If `JetParts` and `FieldSecondSymmetric` hold and `IsGivenJetEntry D X F J`, then
`D.givenHess σ y u w = D.givenHess σ y w u` for all `σ`, `y`, `u`, `w`. Here `D` is cell layer data,
`X` instance data, `F` a shape entry and `J` jet data. -/
theorem givenSecondSymmetric_of_jets (hJ : JetParts) (hs : FieldSecondSymmetric) {k : ℕ} {C : Type} {nE nM : ℕ}
    (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM) (F : GivenShapeEntry k)
    (J : GivenJetData) (hJR : IsGivenJetEntry D X F J) : ∀ σ y u w, D.givenHess σ y u w = D.givenHess σ y w u :=
  givenSecondSymmetric_of_entry hs D X F (givenShapeEntry_of_jets hJ D X F J hJR)

end GivenShape

end CertCell

end Breakdown
