/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.InstanceStatements
public import NavierStokes.Unforced.CertCell.CellLayerClosed

/-!
# The profile defined by shape data is periodic in time and divergence free

In a cell system the profile is the affine combination `centre + Σ qᵢ tangentᵢ` of shape fields.
`Breakdown.CellReduction.Instantiation.affineFieldStructure_holds` proves, for all valid shape data,
that this combination has period one in time and zero divergence at every point, and that its second
derivative field is almost everywhere strongly measurable on `ℝ × ℝ³` with period one in time. These
are structural clauses of an extended certificate, and
`Breakdown.CellReduction.Instantiation.instantiation_holds_of_open` uses the result.

## Motivation

The structural clauses of an extended certificate ask that the profile is periodic in time
and divergence free, and that its second derivative field is measurable and periodic. In a
cell system the profile is the affine combination `centre + Σ qᵢ tangentᵢ` of shape fields.
This module proves the four properties for such combinations. It serves the cell chain, in
the step from a cell system to an extended certificate (question `unforced`).

## The idea

Each shape field with valid parameters is jointly `C¹`, has period one in time and zero
divergence, and its second derivative field is measurable and periodic; these are closed
parts of the shape calculus. Periodicity and measurability pass to finite combinations. The
divergence of a differentiable field is the trace of its derivative, the derivative of the
combination is the combination of the derivatives, and the trace is linear, so the divergence
of the combination is zero.

## Main results

* **all** `Breakdown.CellReduction.Instantiation.affineFieldStructure_holds`:
  `AffineFieldStructureHolds`. For valid shape parameters, origin profiles and field data and
  every `q`, the affine field has period one in time and zero divergence at every point, and
  the affine second derivative field is measurable on `ℝ × ℝ³` and has period one in time.
* **definition** `Breakdown.CellReduction.Instantiation.Internal.traceOp`: the trace as a
  continuous linear functional on the linear maps of `ℝ³`.
* **general lemma** `Breakdown.CellReduction.Instantiation.Internal.traceOp_apply`,
  `Breakdown.CellReduction.Instantiation.Internal.divergenceAt_eq_traceOp`: the formula for the
  trace, and the divergence of a field as the trace of its derivative.
* **general lemma** `Breakdown.CellReduction.Instantiation.Internal.affineField_hasFDerivAt`,
  `Breakdown.CellReduction.Instantiation.Internal.slice_hasFDerivAt`: the derivative in space
  of the affine field is the combination of the derivatives of the shape fields; a time slice
  of a jointly `C¹` field is differentiable.

## Relations

`Breakdown.CellReduction.Instantiation.AffineFieldStructureHolds` is defined in
`NavierStokes.Unforced.CellReduction.InstanceStatements`, and the affine field in
`NavierStokes.Unforced.CertCell.StatementDefs`. The properties of a single shape field come
from `Breakdown.CertCell.GivenShape.shapeParts_closed`.
`Breakdown.CellReduction.Instantiation.instantiation_holds_of_open` uses the result, and
`NavierStokes.Unforced.CellReduction.InstProfilePieces` imports the module.

The module uses the shared lemmas `Breakdown.CellReduction.Instantiation.withOrigin_valid` of
`NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`.

## What stays open

Nothing: the proposition is proved for all valid data.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown
namespace CellReduction
namespace Instantiation

open CertCell CertCell.GivenShape

namespace Internal

/-- The trace as a continuous linear functional on the linear maps of `ℝ³`. -/
def traceOp : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  ∑ j : Fin 3, (EuclideanSpace.proj j).comp (ContinuousLinearMap.apply ℝ Space (unitVector j))

theorem traceOp_apply (A : Space →L[ℝ] Space) :
    traceOp A = ∑ j : Fin 3, (A (unitVector j)) j := by
  simp [traceOp]

theorem divergenceAt_eq_traceOp {v : Space → Space} {A : Space →L[ℝ] Space} {y : Space}
    (h : HasFDerivAt v A y) : divergenceAt v y = traceOp A := by
  rw [traceOp_apply, divergenceAt, h.fderiv]

theorem slice_hasFDerivAt {F : ℝ → Space → Space}
    (hF : ContDiff ℝ 1 (fun z : ℝ × Space => F z.1 z.2)) (σ : ℝ) (y : Space) :
    HasFDerivAt (F σ) (fderiv ℝ (F σ) y) y := by
  have h : ContDiff ℝ 1 (fun x : Space => F σ x) :=
    hF.comp (contDiff_const.prodMk contDiff_id)
  exact (h.differentiable one_ne_zero y).hasFDerivAt

theorem affineField_hasFDerivAt {k : ℕ} (P : ShapeParams) (g : OriginProfile) (centre : TimeFieldData)
    (gt : Fin k → OriginProfile) (tangent : Fin k → TimeFieldData) (q : Fin k → ℝ)
    (h0 : ContDiff ℝ 1 (fun z : ℝ × Space => shapeInfoField (withOrigin P g) centre z.1 z.2))
    (hi : ∀ i, ContDiff ℝ 1 (fun z : ℝ × Space => shapeInfoField (withOrigin P (gt i)) (tangent i) z.1 z.2))
    (σ : ℝ) (y : Space) :
    HasFDerivAt (affineField P g centre gt tangent q σ)
      (fderiv ℝ (shapeInfoField (withOrigin P g) centre σ) y +
        ∑ i, q i • fderiv ℝ (shapeInfoField (withOrigin P (gt i)) (tangent i) σ) y) y := by
  have hs := (slice_hasFDerivAt h0 σ y).add
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (slice_hasFDerivAt (hi i) σ y).const_smul (q i))
  exact hs

end Internal

open _root_.Breakdown.CellReduction.Instantiation.Internal

/-- For valid shape parameters, origin profiles and field data and every `q`, the affine field has
period one in time and zero divergence at every point. The affine second derivative field is
measurable on `ℝ × ℝ³` and has period one in time. The fields are
`affineField P g centre gt tangent q` and `affineSecondDeriv P g centre gt tangent q`, and the
statement is the proposition `AffineFieldStructureHolds`. -/
theorem affineFieldStructure_holds : AffineFieldStructureHolds := by
  intro k P g centre gt tangent q hP hg hgt hc ht
  have hP0 : IsShapeParams (withOrigin P g) := withOrigin_valid hP hg
  have hPi : ∀ i, IsShapeParams (withOrigin P (gt i)) := fun i => withOrigin_valid hP (hgt i)
  have s0 := shapeParts_closed.field_smooth _ _ hP0 hc
  have si := fun i => shapeParts_closed.field_smooth _ _ (hPi i) (ht i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ y
    simp only [affineField, s0.2.1 σ y, fun i => (si i).2.1 σ y]
  · intro σ y
    rw [divergenceAt_eq_traceOp (affineField_hasFDerivAt P g centre gt tangent q s0.1 (fun i => (si i).1) σ y),
      map_add, map_sum]
    have e0 : traceOp (fderiv ℝ (shapeInfoField (withOrigin P g) centre σ) y) = 0 := by
      rw [← divergenceAt_eq_traceOp (slice_hasFDerivAt s0.1 σ y)]
      exact shapeParts_closed.field_divergence _ _ hP0 hc σ y
    have ei : ∀ i, traceOp (q i • fderiv ℝ (shapeInfoField (withOrigin P (gt i)) (tangent i) σ) y) = 0 := by
      intro i
      rw [map_smul, ← divergenceAt_eq_traceOp (slice_hasFDerivAt (si i).1 σ y),
        shapeParts_closed.field_divergence _ _ (hPi i) (ht i) σ y, smul_zero]
    rw [e0, Finset.sum_eq_zero fun i _ => ei i, add_zero]
  · exact s0.2.2.1.add (Finset.aestronglyMeasurable_fun_sum _ fun i _ => ((si i).2.2.1.const_smul (q i)))
  · intro σ y
    simp only [affineSecondDeriv, s0.2.2.2 σ y, fun i => (si i).2.2.2 σ y]

end Instantiation
end CellReduction
end Breakdown
