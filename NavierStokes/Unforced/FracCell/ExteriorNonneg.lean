/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StExterior
public import Mathlib
public import NavierStokes.Unforced.FracCert.DefsLemmas
public import PDE.Analysis.Scalar.Inequalities

/-!
# The density of the form has a nonnegative integral over the exterior of the cells

## Motivation

The quadratic form of the cell certificate is an integral of a density over `ℝ³`. On the
cells it is bounded below by finite matrices. What happens on the unbounded rest of the
space? This module proves that the integral of the density over the exterior is nonnegative,
from a pointwise lower bound and an inequality of Hardy type. It serves the analogue with
fractional dissipation, in the step from the cells to the cell certificate
(question `unforced`).

## The idea

At a point `y` outside the cell region the density is at least
`g |∇v|² - W |v|² - M |v| |∇v|`, with a coefficient `g ≥ coefLower` and with
`|y|² W ≤ weightedWave`, `|y| M ≤ weightedMean`. Write `|v| = |y| · (|v|/|y|)` and use
`a b ≤ a²/4 + b²`. Then the density is at least
`(coefLower - weightedMean) |∇v|² - (weightedWave + weightedMean/4) |v|²/|y|²`. The exterior
is the set `{R(y) < |y|}` with `R` homogeneous of degree zero, and on it
`∫ |v|²/|y|² ≤ 4 ∫ |∇v|²`. So the integral of the lower bound is at least
`(coefLower - 2 · weightedMean - 4 · weightedWave) ∫ |∇v|²`, which is nonnegative by the test
of the exterior data.

## Main results

* **all** `Breakdown.CellCert.Exterior.exteriorNonneg_of`: the propositions `RayWeakStatement`
  and `ExteriorPointwiseStatement` imply `ExteriorNonnegStatement`: for `1 < α < 5/4`, form
  data, exterior data and an admissible field, the integral of the local density over the
  complement of the cell region is nonnegative.

The module has two private lemmas: the nonnegativity of the squared norm of a matrix, and
the inequality between real numbers described above.

## Relations

The three propositions are defined in `NavierStokes.Unforced.FracCell.StExterior`. The second
hypothesis is `Breakdown.CellCert.Exterior.exteriorPointwise`. The first is obtained in
`NavierStokes.Unforced.FracCell.FinalChain` from `Breakdown.CellCert.Exterior.rayWeak_of`,
`Breakdown.CellCert.Exterior.raySmooth_of` and `Breakdown.CellCert.Exterior.rayLine`: the
inequality on a half line, then for smooth fields, then for fields with a weak gradient. The
result is used there, through `Breakdown.CellCert.Exterior.exteriorPartNonneg_of`.

## What stays open

The theorem has two propositions as hypotheses, proved elsewhere in the folder. If the
density is not integrable on the exterior, the integral is zero by the convention of Mathlib
and the statement holds for that reason; the theorem does not assert integrability.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Exterior

open SteadyCert Assembly

theorem exteriorNonneg_of (h1 : RayWeakStatement) (h2 : ExteriorPointwiseStatement) :
    ExteriorNonnegStatement := by
  intro α hα1 hα2 k N c hc e he x hx
  have hso : IsSecondOrderField c.order x.1 x.2.1 x.2.2.1 := hx.1
  have hmeas : MeasurableSet (rayRegion e.radius) :=
    measurableSet_lt he.radius_measurable continuous_norm.measurable
  have hrestr : volume.restrict c.cellRegionᶜ = volume.restrict (rayRegion e.radius) :=
    Measure.restrict_congr_set he.exterior_eq
  rw [hrestr]
  obtain ⟨hQint, hQle⟩ := h1 e.radius e.radiusMin e.radiusMax he.radius_measurable he.radiusMin_pos
    he.radius_between he.radius_homogeneous x.1 x.2.1 hso.measurable_velocity hso.velocity_six
    hso.measurable_gradient hso.gradient_two hso.weak_gradient
  have hout : ∃ y, y ∉ c.cellRegion := by
    by_contra hno
    exact NormedSpace.unbounded_univ ℝ Space
      (hc.cellRegion_bounded.subset (fun y _ => by_contra fun h => hno ⟨y, h⟩))
  obtain ⟨y0, hy0⟩ := hout
  have htf : 0 ≤ traceFreeConst := Real.sqrt_nonneg _
  have hww : 0 ≤ e.weightedWave := by
    refine le_trans ?_ (he.wave_bound y0 hy0)
    exact mul_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg (div_nonneg htf (by norm_num))
      (he.waveCurlGradBound_nonneg y0)) (he.splitLength_pos y0 hy0).le)
  have hwm : 0 ≤ e.weightedMean := by
    refine le_trans ?_ (he.mean_bound y0 hy0)
    exact mul_nonneg (norm_nonneg _) (mul_nonneg htf (he.meanCurlGradBound_nonneg y0))
  have hEint : IntegrableOn (fun y => entrySq (x.2.1 y)) (rayRegion e.radius) :=
    hso.gradient_two.integrableOn
  have hA : 0 ≤ ∫ y in rayRegion e.radius, entrySq (x.2.1 y) :=
    setIntegral_nonneg hmeas (fun y _ => SteadyCert.entrySq_nonneg _)
  have hgint : IntegrableOn (fun y => (e.coefLower - e.weightedMean) * entrySq (x.2.1 y)
      - (e.weightedWave + e.weightedMean / 4) * (‖x.1 y‖ ^ 2 / ‖y‖ ^ 2)) (rayRegion e.radius) :=
    (hEint.const_mul _).sub (hQint.const_mul _)
  have hgval : ∫ y in rayRegion e.radius, ((e.coefLower - e.weightedMean) * entrySq (x.2.1 y)
      - (e.weightedWave + e.weightedMean / 4) * (‖x.1 y‖ ^ 2 / ‖y‖ ^ 2))
      = (e.coefLower - e.weightedMean) * (∫ y in rayRegion e.radius, entrySq (x.2.1 y))
        - (e.weightedWave + e.weightedMean / 4) * ∫ y in rayRegion e.radius, ‖x.1 y‖ ^ 2 / ‖y‖ ^ 2 := by
    rw [integral_sub (hEint.const_mul _) (hQint.const_mul _), integral_const_mul, integral_const_mul]
  have hg0 : 0 ≤ ∫ y in rayRegion e.radius, ((e.coefLower - e.weightedMean) * entrySq (x.2.1 y)
      - (e.weightedWave + e.weightedMean / 4) * (‖x.1 y‖ ^ 2 / ‖y‖ ^ 2)) := by
    rw [hgval]
    have hc4 : 0 ≤ e.weightedWave + e.weightedMean / 4 := by linarith
    have hB := mul_le_mul_of_nonneg_left hQle hc4
    have hT := mul_nonneg (sub_nonneg.mpr he.exterior_test) hA
    nlinarith [hB, hT]
  have hae : ∀ᵐ y ∂(volume.restrict (rayRegion e.radius)),
      (e.coefLower - e.weightedMean) * entrySq (x.2.1 y)
        - (e.weightedWave + e.weightedMean / 4) * (‖x.1 y‖ ^ 2 / ‖y‖ ^ 2)
        ≤ CellSplit.localDensity c α x y := by
    have hm1 : ∀ᵐ y ∂(volume.restrict (rayRegion e.radius)), y ∈ rayRegion e.radius :=
      ae_restrict_mem hmeas
    have hm2 : ∀ᵐ y ∂(volume.restrict (rayRegion e.radius)), y ∈ c.cellRegionᶜ := by
      rw [← hrestr]
      exact ae_restrict_mem₀ (hmeas.nullMeasurableSet.congr he.exterior_eq.symm)
    filter_upwards [hm1, hm2] with y hy hyc
    have hR : 0 ≤ e.radius y := le_trans he.radiusMin_pos.le (he.radius_between y).1
    have hn : 0 < ‖y‖ := lt_of_le_of_lt hR hy
    exact sub_le_of_sub_mul_sqrt_le (SteadyCert.entrySq_nonneg _) (norm_nonneg _) hn hwm
      (h2 α hα1 hα2 c hc e he x hx y hyc) (he.coef_lower y hyc) (he.wave_bound y hyc)
      (he.mean_bound y hyc)
  by_cases hLD : IntegrableOn (fun y => CellSplit.localDensity c α x y) (rayRegion e.radius)
  · exact hg0.trans (integral_mono_ae hgint hLD hae)
  · exact le_of_eq (integral_undef hLD).symm

end Exterior

end CellCert

end Breakdown
