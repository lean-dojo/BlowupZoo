/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SharpCircleSquare

/-!
# A measurable matrix field is measurable on almost every circle of a cell

## Motivation

The estimates of a cell at a point of its rectangle are estimates for functions of the angle
on the circle through that point. A field on `ℝ³` that is measurable only up to null sets has
a measurable restriction to almost every circle, not to every circle. This module proves it
for the components of a matrix field in the moving frame. It serves the analogue with
fractional dissipation, in the bound of one cell (question `unforced`); the cell layer of the
unforced equations reaches it too.

## The idea

Under the map `((r, z), θ) ↦ cylPoint r θ z` the preimage of a null set of `ℝ³` is a null set
for the product measure on `r > 0`. So the composition of an almost everywhere strongly
measurable field with this map is almost everywhere strongly measurable for the product
measure, and its sections at almost every `(r, z)` are almost everywhere strongly measurable
in `θ`. The component `frameMat θ M a b` is continuous in `(θ, M)`, so composition with it
keeps this property. The rectangle of a cell lies in the half plane `r ≥ 0`.

## Main results

* **general lemma** `Breakdown.CellCert.CellAnalysis.SliceMeasurable.slice_aesm`: for a cell box `K`
  and an almost everywhere strongly measurable field `G` of linear maps of `ℝ³`, at almost
  every point `(r, z)` of `K.rect` the functions `θ ↦ frameMat θ (G(r, θ, z)) a b`, for all
  `a`, `b`, are almost everywhere strongly measurable on `(-π, π]`.

The module has 1 private lemma on compositions.

## Relations

The proof uses the change to cylinder coordinates of `NavierStokes.Unforced.FracCell.LowEntry`
and a comparison of measures from `NavierStokes.Unforced.FracCell.SharpCircleSquare`. The
lemma is used by `NavierStokes.Unforced.FracCell.SharpCircleStrain` and
`NavierStokes.Unforced.FracCell.SharpCircleWave`.

## What stays open

Nothing: the lemma is proved for every cell box and every such field.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.CellCert.CellAnalysis.SliceMeasurable

open SteadyCert Assembly
open Breakdown.CellCert.CellAnalysis.LowEntry.Internal
open Breakdown.CellCert.CellAnalysis.SharpCircleSquare.Internal

private theorem comp_aesm {E : Type*} [TopologicalSpace E] {μ : Measure ℝ} {Y : ℝ → E}
    (hY : AEStronglyMeasurable Y μ) (φ : ℝ → E → ℂ) (hφc : Continuous (fun w : ℝ × E => φ w.1 w.2)) :
    AEStronglyMeasurable (fun θ => φ θ (Y θ)) μ :=
  hφc.comp_aestronglyMeasurable (measurable_id.aestronglyMeasurable.prodMk hY)

theorem slice_aesm (K : CellBox) (hK : IsCellBox K) {G : Space → (Space →L[ℝ] Space)}
    (hG : AEStronglyMeasurable G volume) :
    ∀ᵐ p ∂(volume.restrict K.rect), ∀ a b : Fin 3,
      AEStronglyMeasurable (fun θ => (frameMat θ (G (cylPoint p.1 θ p.2)) a b : ℂ)) (volume.restrict (Ioc (-π) π)) := by
  have hF : AEStronglyMeasurable (fun w : (ℝ × ℝ) × ℝ => G (cylArg w)) muU :=
    hG.comp_quasiMeasurePreserving qmp
  rw [muU_def] at hF
  have hslice := hF.prodMk_left
  filter_upwards [ae_mono (rect_le K hK) hslice] with p hp a b
  have h1 : AEStronglyMeasurable (fun θ => G (cylPoint p.1 θ p.2)) (volume.restrict (Ioo (-π) π)) := hp
  have h2 := comp_aesm h1 (fun θ M => (frameMat θ M a b : ℂ)) (Complex.continuous_ofReal.comp (frameMat_cont a b))
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := -π) (b := π))]
  exact h2

end Breakdown.CellCert.CellAnalysis.SliceMeasurable
