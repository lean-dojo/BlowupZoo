/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeStatements

/-!
# A height strip moment is the integral of the traces of the slices

A height strip moment over `[lo, hi] × [0, h]` records a function on the face `z = 0` without
pointwise values. By Fubini's theorem, `Breakdown.CertCell.Bridge.stripMomentTrace` shows that
`heightStripMoment 0 h lo hi wt F dF t` is the integral in `r` over `[lo, hi]` of `wt(r) t(r)` times
`upperTrace (F(r, ·)) (dF(r, ·)) h`, for `F`, `dF` integrable on the strip. Here `h > 0`, `lo < hi`,
and `wt`, `t` are continuous. `NavierStokes.Unforced.CertCell.CellLayerJunctions` and
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` use it.

## Motivation

The cell calculus records the value of a mode on a face `z = 0` of a cell by a strip moment,
an integral over the strip `[lo, hi] × [0, h]` that needs no pointwise values. To compare such
data across the plane `z = 0`, one has to know that the strip moment is the moment of the
one-dimensional traces of the slices. This module proves that. It serves the cell calculus of
the cell layer (question `unforced`).

## The idea

For `h > 0` the edge sign of the pair `(0, h)` is `-1`, and the height strip moment
`heightStripMoment 0 h lo hi wt F dF t` is minus the integral over `[lo, hi] × [0, h]` of
`(dF (1 - z/h) - F/h) wt(r) t(r)`. The functions `F` and `dF` are integrable on the strip and
`wt`, `t` are continuous, so by Fubini's theorem the double integral is an iterated integral.
The inner integral in `z` is `wt(r) t(r)` times `upperTrace` of the slice at `r`. For a smooth
`F` with `dF = ∂F/∂z` this trace is `F(r, 0)`.

## Main results

* **general lemma** `Breakdown.CertCell.Bridge.stripMomentTrace`: the proposition
  `StripMomentTraceHolds`. For `h > 0`, `lo < hi`, functions `F` and `dF` that are integrable
  on `[lo, hi] × [0, h]`, and continuous `wt`, `t`:
  `heightStripMoment 0 h lo hi wt F dF t` equals the integral over `r` from `lo` to `hi` of
  `wt(r) t(r)` times `upperTrace (F(r, ·)) (dF(r, ·)) h`.

This is the only declaration of the module.

## Relations

`Breakdown.CertCell.Bridge.StripMomentTraceHolds` and `Breakdown.CertCell.Bridge.upperTrace`
are defined in `NavierStokes.Unforced.CertCell.BridgeStatements`, and
`Breakdown.CellCert.CellFormula.heightStripMoment` in
`NavierStokes.Unforced.FracCell.StatementDefs`. The theorem is used in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`, for
`Breakdown.CertCell.Bridge.stripDataFlip` and for the matching of rows and fields, and in
`NavierStokes.Unforced.CertCell.CellLayerPartProofs`, for the credit patch bound and the
credit evaluation.

## What stays open

Nothing: the identity is proved for all integrable `F` and `dF` as stated. It does not say
that the trace is a boundary value of `F`; that needs a weak derivative and is used in other
modules.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

/-- A height strip moment over `[lo, hi] × [0, h]` is the integral in `r` of the weight times the
upper trace of the slice at `r`. For `0 < h`, `lo < hi`, `F` and `dF` integrable on
`Set.Icc lo hi ×ˢ Set.Icc 0 h` and continuous `wt`, `t`, `heightStripMoment 0 h lo hi wt F dF t = ∫
r in lo..hi, (wt r * t r) * upperTrace (fun z => F (r, z)) (fun z => dF (r, z)) h`. This is the
proposition `StripMomentTraceHolds`. -/
theorem stripMomentTrace : StripMomentTraceHolds := by
  intro h lo hi wt t F dF hh hlo hF hdF hwt ht
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hpt : ∀ p : ℝ × ℝ, ((((1 / (0 - h) : ℝ)) : ℂ) * F p + (((p.2 - h) / (0 - h) : ℝ) : ℂ) * dF p)
      * ((wt p.1 * t p.1 : ℝ) : ℂ)
      = (dF p * ((1 - p.2 / h : ℝ) : ℂ) - F p / (h : ℂ)) * ((wt p.1 * t p.1 : ℝ) : ℂ) := by
    intro p
    push_cast
    field_simp
    ring
  have hsign : CellCert.CellFormula.edgeSign 0 h = -1 := by
    simp [CellCert.CellFormula.edgeSign, not_lt.mpr hh.le]
  have hmin : min 0 h = 0 := min_eq_left hh.le
  have hmax : max 0 h = h := max_eq_right hh.le
  have hK : IsCompact (Set.Icc lo hi ×ˢ Set.Icc (0 : ℝ) h) := isCompact_Icc.prod isCompact_Icc
  have hwc : Continuous (fun p : ℝ × ℝ => ((wt p.1 * t p.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((hwt.mul ht).comp continuous_fst)
  have hint : IntegrableOn (fun p : ℝ × ℝ =>
      (dF p * ((1 - p.2 / h : ℝ) : ℂ) - F p / (h : ℂ)) * ((wt p.1 * t p.1 : ℝ) : ℂ))
      (Set.Icc lo hi ×ˢ Set.Icc 0 h) := by
    have hc : Continuous (fun p : ℝ × ℝ => ((1 - p.2 / h : ℝ) : ℂ)) := by fun_prop
    have h1 := hdF.mul_continuousOn hc.continuousOn hK
    have h2 : IntegrableOn (fun p : ℝ × ℝ => F p / (h : ℂ)) (Set.Icc lo hi ×ˢ Set.Icc 0 h) :=
      hF.div_const _
    exact (h1.sub h2).mul_continuousOn hwc.continuousOn hK
  unfold CellCert.CellFormula.heightStripMoment
  rw [hsign, hmin, hmax]
  simp_rw [hpt]
  rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod]),
    intervalIntegral.integral_of_le hlo.le, integral_Icc_eq_integral_Ioc, neg_one_mul, ← integral_neg]
  congr 1
  funext r
  unfold upperTrace
  simp only []
  rw [integral_mul_const, intervalIntegral.integral_of_le hh.le, integral_Icc_eq_integral_Ioc]
  ring

end Bridge

end CertCell

end Breakdown
