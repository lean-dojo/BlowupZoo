/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeStatements
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# Shape data given by jets: the entry conditions and the facts they give

The splines of the given field are given through jets: values and derivatives at the mesh points and
coefficients of bubble functions. `Breakdown.CertCell.GivenShape.givenShapeEntry_of_jets` shows that
such data form a shape entry: `JetParts` and `IsGivenJetEntry D X F J` give
`IsGivenShapeEntry D X F`. The model is the closure of the jet data under conjugation and flip, and
`Breakdown.CertCell.GivenShape.layerShapeFacts_of_jets` adds `LayerShapeFacts D X`.
`NavierStokes.Unforced.CertCell.ShapeJetScaled` applies the second theorem, and
`NavierStokes.Unforced.CertCell.ShapeSecondSymmetric` and
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownCompose` the first.

## Motivation

A cell system gives the splines of the given field through jets: values and derivatives
at the mesh points and coefficients of bubble functions. This module states the entry
condition for such data and shows that it yields the entry condition for shape data, and
so the facts about the given field and the actuators that the cell layer uses. It serves
the given field of the cell layer (question `unforced`).

## The idea

`IsGivenJetData J` asks conditions on the jets of one key per orbit: depths of the jet
axes that give the join classes, symmetric meshes, and parity, reality and start
conditions on the coefficients. `GivenJetDataValid` says that these imply
`IsGivenKeyData` for the splines made from the jets. The closure of given key data under
conjugation and flip is valid time field data. So a jet entry, in which the model is the
closure of the jet data and the given field, its second derivative and the actuators are
the fields defined from the shape entry, is a shape entry. The facts `LayerShapeFacts`
then follow from the parts collected in `ShapeParts`.

## Main results

* **definition** `Breakdown.CertCell.GivenShape.GivenJetDataValid`: for every `J` with
  `IsGivenJetData J`, the amplitudes `(J.data κ).toAmp` on `J.keys` satisfy
  `IsGivenKeyData`.
* **definition** `Breakdown.CertCell.GivenShape.JetParts`: the pair of `ShapeParts` and
  `GivenJetDataValid`.
* **definition** `Breakdown.CertCell.GivenShape.IsGivenJetEntry`: for cell layer data `D`,
  instance data `X`, a shape entry `F` and jet data `J`: `J` is valid, `F.model = J.model`,
  the parameters are valid, the actuator data are compact, the azimuthal orders agree with
  that of `D`, `D.given` and `D.givenHess` are `shapeInfoField` and `shapeHess` of the
  model, the labels of `D` cover the harmonics of the model and are symmetric, and the
  actuators of the certificate and their modes are those of the shape entry.
* **all** `Breakdown.CertCell.GivenShape.givenShapeEntry_of_jets`: `JetParts` and
  `IsGivenJetEntry D X F J` give `IsGivenShapeEntry D X F`.
* **all** `Breakdown.CertCell.GivenShape.layerShapeFacts_of_jets`: under the same
  hypotheses, `LayerShapeFacts D X`.

## Relations

`Breakdown.CertCell.GivenShape.ShapeParts`,
`Breakdown.CertCell.GivenShape.IsGivenShapeEntry` and
`Breakdown.CertCell.GivenShape.layerShapeFacts_of_entry` are in
`NavierStokes.Unforced.CertCell.ShapeStatements`. `GivenJetDataValid` is proved in
`NavierStokes.Unforced.CertCell.ShapeJetValid`. The module is imported by
`NavierStokes.Unforced.CertCell.ShapeJetScaled`,
`NavierStokes.Unforced.CertCell.ShapeSecondSymmetric`,
`NavierStokes.Unforced.CertCell.TopStatements` and
`NavierStokes.Unforced.CellReduction.PotentialShape`; `givenShapeEntry_of_jets` is used by
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownCompose`.

## What stays open

`JetParts` is a hypothesis of the two theorems; it is closed in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`. That the data of a cell system form a
jet entry is derived from the condition `given_shape` of the cell system.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

/-- The proposition that for every `J` with `IsGivenJetData J`, the amplitudes `(J.data κ).toAmp` on
`J.keys` satisfy `IsGivenKeyData`. -/
def GivenJetDataValid : Prop :=
  ∀ J : GivenJetData, IsGivenJetData J → IsGivenKeyData J.keys fun κ => (J.data κ).toAmp

/-- The pair of `ShapeParts` and `GivenJetDataValid`. -/
structure JetParts : Prop where
  shapeInfo : ShapeParts
  jet_valid : GivenJetDataValid

/-- The conditions that tie cell layer data `D`, instance data `X` and a shape entry `F` to jet data
`J`. They say that `J` is valid (`IsGivenJetData J`), `F.model = J.model`, the parameters are valid,
the actuator data are compact, the azimuthal orders agree with that of `D`, and `D.given` and
`D.givenHess` are `shapeInfoField` and `shapeHess` of the model. The labels of `D` cover the
harmonics of the model and are symmetric, and the actuators of the certificate and their modes are
those of the shape entry. -/
structure IsGivenJetEntry {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM) (F : GivenShapeEntry k) (J : GivenJetData) : Prop where
  jets : IsGivenJetData J
  model_eq : F.model = J.model
  params_valid : IsShapeParams F.params
  actuatorParams_valid : ∀ i, IsShapeParams (F.actuatorParams i)
  actuators_valid : ∀ i, IsCompactTimeFieldData (F.actuatorEdge i) (F.actuators i)
  azimuth_eq : F.params.azimuthOrder = D.azimuthOrder
  actuatorAzimuth_eq : ∀ i, (F.actuatorParams i).azimuthOrder = D.azimuthOrder
  given_eq : D.given = shapeInfoField F.params F.model
  givenHess_eq : D.givenHess = shapeHess F.params F.model
  labels_cover : harmonicsOf D.azimuthOrder F.model ⊆ D.givenLabels
  labels_symm : ∀ β ∈ D.givenLabels, -β ∈ D.givenLabels
  actuator_eq : ∀ i, D.cert.actuator i = shapeInfoField (F.actuatorParams i) (F.actuators i)
  actuatorModes_eq : ∀ i, X.actuatorModes i = labelsOf (F.actuators i)

/-- If `JetParts` holds, `IsGivenJetEntry D X F J` gives `IsGivenShapeEntry D X F`: data given by
jets form a shape entry. The shape entry has the same conditions, with `IsTimeFieldData F.model` in
place of `IsGivenJetData J` and `F.model = J.model`. -/
theorem givenShapeEntry_of_jets (h : JetParts) {k : ℕ} {C : Type} {nE nM : ℕ}
    (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM) (F : GivenShapeEntry k)
    (J : GivenJetData) (hJ : IsGivenJetEntry D X F J) : IsGivenShapeEntry D X F where
  params_valid := hJ.params_valid
  model_valid := hJ.model_eq ▸ h.shapeInfo.closure_valid _ _ (h.jet_valid J hJ.jets)
  actuatorParams_valid := hJ.actuatorParams_valid
  actuators_valid := hJ.actuators_valid
  azimuth_eq := hJ.azimuth_eq
  actuatorAzimuth_eq := hJ.actuatorAzimuth_eq
  given_eq := hJ.given_eq
  givenHess_eq := hJ.givenHess_eq
  labels_cover := hJ.labels_cover
  labels_symm := hJ.labels_symm
  actuator_eq := hJ.actuator_eq
  actuatorModes_eq := hJ.actuatorModes_eq

/-- If `JetParts` holds, `IsGivenJetEntry D X F J` gives `LayerShapeFacts D X`. These are the facts
on the given field `D.given`, its second derivative `D.givenHess` and the actuators that the cell
layer uses: `ActuatorShapeFacts` for each actuator, flip invariance of the model,
`IsWeakSecondDerivState` with some bound, and the expansion in the harmonics of `D.givenLabels`. -/
theorem layerShapeFacts_of_jets (h : JetParts) {k : ℕ} {C : Type} {nE nM : ℕ}
    (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM) (F : GivenShapeEntry k)
    (J : GivenJetData) (hJ : IsGivenJetEntry D X F J) : LayerShapeFacts D X :=
  layerShapeFacts_of_entry h.shapeInfo D X F (givenShapeEntry_of_jets h D X F J hJ)

end GivenShape

end CertCell

end Breakdown
