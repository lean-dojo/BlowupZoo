/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SharpModeExpansionRegular
public import NavierStokes.Unforced.FracCell.SharpYChargeRegular

/-!
# The modes of a square integrable matrix field have summable weighted squares on a cell

## Motivation

The expansion of the density of a cell in angular modes contains pairings with the modes of
the actuator gradients and of the pin fields. Their convergence needs the weighted square
integrals of these modes over the rectangle of the cell to be summable over the modes. This
module proves it for every square integrable matrix field. It serves the analogue with
fractional dissipation, in the regularity of the mode expansion of a fractional cell system
(question `unforced`).

## The idea

A lemma of another module gives the summability over `n` of the integrals of
`r |gradMode m n E a b|²` over the rectangle; it is the inequality of Bessel on circles. The
weight of the statement is the line weight `w`. If the box touches the axis, `w = r` and
there is nothing to do. Otherwise `w = 1 ≤ r / r₁` on the rectangle, so each integral with the
weight `w` is at most `1 / r₁` times the integral with the weight `r` (`weighted_le`).

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.gradSeries_holds`: `GradSeriesStatement` holds. For
  a valid box, `m ≥ 1`, a measurable matrix field `E` with integrable squared entries and all
  `a`, `b`, the integrals over the rectangle of the line weight times `|gradMode m n E a b|²`
  are summable over `n ∈ ℤ`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.SharpMxGradSeries.Internal.weighted_le`: for a
  valid box with `r₁ ≠ 0` and `g ≥ 0` with `r g` integrable on the rectangle,
  `∫ w g ≤ r₁⁻¹ ∫ r g`.

## Relations

The statement `Breakdown.CellCert.CellAnalysis.GradSeriesStatement` is defined in
`NavierStokes.Unforced.FracCell.SharpModeExpansionRegular`. The proof uses the lemma `gm_sum`
of `NavierStokes.Unforced.FracCell.SharpYChargeRegular`. The theorem is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` and
`NavierStokes.Unforced.FracCell.SharpMxWaveCross`.

## What stays open

Nothing: the statement is proved for every field with the stated hypotheses.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.CellCert.CellAnalysis

namespace SharpMxGradSeries.Internal

theorem weighted_le (K : CellBox) (hK : IsCellBox K) (h0 : K.r₁ ≠ 0) (g : ℝ × ℝ → ℝ)
    (hg0 : ∀ p, 0 ≤ g p) (hgi : IntegrableOn (fun p : ℝ × ℝ => p.1 * g p) K.rect) :
    ∫ p in K.rect, K.lineWeight p.1 * g p ≤ K.r₁⁻¹ * ∫ p in K.rect, p.1 * g p := by
  have hr : 0 < K.r₁ := lt_of_le_of_ne hK.r_order.1 (Ne.symm h0)
  have hw : ∀ r, K.lineWeight r = 1 := fun r => by simp [CellBox.lineWeight, h0]
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => ?_) (hgi.const_mul _) ?_
  · simp only [hw, one_mul]; exact hg0 p
  · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    simp only [hw, one_mul]
    have h1 : K.r₁ ≤ p.1 := hp.1.1
    rw [← mul_assoc]
    have h2 : 1 ≤ K.r₁⁻¹ * p.1 := by
      rw [inv_mul_eq_div, le_div_iff₀ hr, one_mul]; exact h1
    nlinarith [hg0 p]

end SharpMxGradSeries.Internal

open SharpMxGradSeries.Internal in
theorem gradSeries_holds : GradSeriesStatement := by
  intro K hK m hm E hE1 hE2 a b
  have H := SharpYChargeRegular.Internal.gm_sum K hK m (by omega) hE1 hE2 a b
  by_cases h0 : K.r₁ = 0
  · have hw : ∀ r, K.lineWeight r = r := fun r => by simp [CellBox.lineWeight, h0]
    simp only [hw]
    exact H.2
  · refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => weighted_le K hK h0 _ (fun p => by positivity) (H.1 n))
      (H.2.mul_left K.r₁⁻¹)
    have hw : ∀ r, K.lineWeight r = 1 := fun r => by simp [CellBox.lineWeight, h0]
    simp only [hw, one_mul]
    exact integral_nonneg fun p => by positivity

end Breakdown.CellCert.CellAnalysis
