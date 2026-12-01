/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeStatements
public import NavierStokes.Unforced.CertCell.InstanceClauseSplit
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# Admissibility clauses that come from the given field and the constant weight

Some clauses of admissibility do not involve the weights of the modes: they concern the period, the
weight function of the energy and the harmonics of the bounds.
`Breakdown.CertCell.GivenShape.shapeAdmissible_of_layer` derives them, as
`InstanceSplit.ShapeAdmissibleClauses`, for every parameter of the certificate, if
`LayerShapeFacts D X` and `ShapeValuesFacts D` hold. They include that the given field is the sum of
the real parts of its modes over the harmonics of the bounds, and
`Breakdown.CertCell.GivenShape.shapeFlip_of_values` gives the two flip clauses
`InstanceSplit.ShapeFlipClauses`. `Breakdown.CertCell.layerJunctionFacts_of_hypothesis` of
`NavierStokes.Unforced.CertCell.TopStatements` uses both.

## Motivation

The coercive theorem asks that the weights of a certificate be admissible for the model
profile. Some clauses of admissibility do not involve the weights of the modes: they concern
the period, the weight function of the energy, the set of harmonics of the bounds, and the
expansion of the model in these harmonics. This module derives those clauses from the facts
about the given shape and from the value conditions of a cell system. It serves the coercive
clause of the extended certificate in the cell layer (question `unforced`).

## The idea

`ShapeValuesFacts D` says: the periods are positive, the weight function is a positive
constant, the set of harmonics of the bounds contains `(0, 0)`, is closed under negation and
under the flip of labels, and contains the labels of the given field. A constant function is
measurable, invariant under rotations about the axis and invariant under the flip. By
`LayerShapeFacts D X` the given field is the sum of the real parts of its modes over every
finite set of harmonics that is closed under negation and contains its labels; the set of
harmonics of the bounds is such a set. The clauses follow one by one.

## Main results

* **all** `Breakdown.CertCell.GivenShape.shapeAdmissible_of_layer`: for cell layer data `D` and
  instance data `X` with `LayerShapeFacts D X` and `ShapeValuesFacts D`, every parameter `q` in
  `D.cert.params` satisfies `InstanceSplit.ShapeAdmissibleClauses` for the period
  `D.cert.period q`, the bounds `D.bounds q`, the weight function `D.cert.weightFn`, the given
  field `D.given` and the number `D.cert.weight`.
* **all** `Breakdown.CertCell.GivenShape.shapeFlip_of_values`: under `ShapeValuesFacts D`,
  every parameter `q` in `D.cert.params` satisfies `InstanceSplit.ShapeFlipClauses`: the weight
  function is invariant under `flipPoint` and the harmonics of `D.bounds q` are closed under
  `flipLabel`.

## Relations

`Breakdown.CertCell.GivenShape.LayerShapeFacts` is defined in
`NavierStokes.Unforced.CertCell.ShapeStatements`, the two clause structures in
`NavierStokes.Unforced.CertCell.InstanceClauseSplit`, and
`Breakdown.CertCell.GivenShape.ShapeValuesFacts` in
`NavierStokes.Unforced.CertCell.StatementDefs`. Both theorems are used by
`Breakdown.CertCell.layerJunctionFacts_of_hypothesis` in
`NavierStokes.Unforced.CertCell.TopStatements`, which builds `LayerJunctionFacts`.

## What stays open

`ShapeValuesFacts D` is a hypothesis; it is condition `shape_valueSets` of a cell system.
`LayerShapeFacts D X` is proved elsewhere from the shape data
(`Breakdown.CertCell.GivenShape.layerShapeFacts_of_scaled`).
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

/-- The shape clauses of admissibility hold at every parameter of cell layer data `D` with
`LayerShapeFacts D X` and `ShapeValuesFacts D`. That is, `InstanceSplit.ShapeAdmissibleClauses
(D.cert.period q) (D.bounds q) D.cert.weightFn D.given D.cert.weight` for every `q ∈ D.cert.params`.
These are the clauses on the period, on the weight function with its lower bound, and on the set of
harmonics of the bounds with the expansion of the given field `D.given`. -/
theorem shapeAdmissible_of_layer {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM) (hL : LayerShapeFacts D X) (hT : ShapeValuesFacts D) :
    ∀ q ∈ D.cert.params, InstanceSplit.ShapeAdmissibleClauses (D.cert.period q) (D.bounds q) D.cert.weightFn
      D.given D.cert.weight := by
  intro q hq
  have hw : D.cert.weightFn = fun _ => D.cert.weight := funext hT.weight_const
  refine ⟨hT.period_pos q hq, hT.weight_pos, fun y => (hT.weight_const y).ge, ?_, ?_, hT.harmonics_neg q hq,
    hT.harmonics_zero q hq, hL.harmonics_span _ (hT.labels_in q hq) (hT.harmonics_neg q hq)⟩
  · rw [hw]
    exact measurable_const
  · intro φ y
    rw [hT.weight_const, hT.weight_const]

/-- The shape clauses on the flip hold at every parameter of cell layer data `D` with
`ShapeValuesFacts D`. That is, `InstanceSplit.ShapeFlipClauses (D.bounds q) D.cert.weightFn` for
every `q ∈ D.cert.params`: the weight function is invariant under `flipPoint`, and the harmonics of
`D.bounds q` are closed under `flipLabel`. -/
theorem shapeFlip_of_values {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (hT : ShapeValuesFacts D) :
    ∀ q ∈ D.cert.params, InstanceSplit.ShapeFlipClauses (D.bounds q) D.cert.weightFn := by
  intro q hq
  exact ⟨fun y => by rw [hT.weight_const, hT.weight_const], hT.harmonics_flip q hq⟩

end GivenShape

end CertCell

end Breakdown
