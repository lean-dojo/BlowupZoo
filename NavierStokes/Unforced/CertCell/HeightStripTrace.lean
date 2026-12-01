/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.BridgeTraceStatements
public import PDE.Analysis.MeasureTheory.Product

/-!
# A height strip moment is the integral in `r` of the side traces in `z`

The data of a field on a horizontal face `z = c` of a cell are strip moments, integrals over a strip
next to the face. `Breakdown.CertCell.SideTrace.heightStripTrace` says: for `c ≠ o`, `lo < hi`,
continuous `wt`, `t` and integrable `wt(r) t(r) F`, `wt(r) t(r) dF` on the strip,
`heightStripMoment c o lo hi wt F dF t` is `∫ wt(r) t(r) sideTrace (F(r, ·)) (dF(r, ·)) c o dr` over
`[lo, hi]`. The proof is Fubini's theorem, and `NavierStokes.Unforced.CertCell.CellLayerClosed` uses
the result.

## Motivation

The data of a field on a horizontal face `z = c` of a cell are strip moments: integrals over
the strip between the level `c` and another level `o`. Some statements of the cell layer
compare the moments of two strips with the same level and different other levels. For this
the moment is written as an integral, along the face, of a trace taken on each vertical
line. The module proves this for height strips, the proposition `HeightStripTraceHolds`. It
serves the trace statements of the cell layer (question `unforced`).

## The idea

For a function `f` of one variable with derivative `f'`, the side trace
`sideTrace f f' c o = ± ∫ (f(z)/(c - o) + (z - o)/(c - o) f'(z)) dz`, over the interval
between `c` and `o`, is the value `f(c)` when `f` is smooth: the integrand is the derivative
of `(z - o) f(z)/(c - o)`. The height strip moment is the integral of the same expression in
`F` and `dF` over the strip `[lo, hi] × [min(c, o), max(c, o)]`, times the weight
`wt(r) t(r)`. The integrand is integrable on the strip, because `(z - o)/(c - o)` is
continuous there. The theorem of Fubini turns the integral into an integral in `r` of the
integral in `z`, and the weight does not depend on `z`.

## Main results

* **all** `Breakdown.CertCell.SideTrace.heightStripTrace`: the proposition
  `HeightStripTraceHolds`. For `c ≠ o`, `lo < hi`, continuous `wt` and `t`, and `F`, `dF` such
  that `wt(r) t(r) F` and `wt(r) t(r) dF` are integrable on the strip,
  `heightStripMoment c o lo hi wt F dF t` equals
  `∫_{lo}^{hi} wt(r) t(r) sideTrace (F(r, ·)) (dF(r, ·)) c o dr`.

## Relations

`Breakdown.CertCell.SideTrace.HeightStripTraceHolds` and `sideTrace` are defined in
`NavierStokes.Unforced.CertCell.BridgeTraceStatements`; `heightStripMoment` is defined in
`NavierStokes.Unforced.FracCell.StatementDefs`. The theorem is used in
`NavierStokes.Unforced.CertCell.CellLayerClosed`, together with the statement that the side
trace does not depend on the other level.

The module uses the shared lemma `PDE.Analysis.setIntegral_prod_eq_integral_integral` of `PDE.Analysis.MeasureTheory.Product`.

## What stays open

Nothing: the identity is proved as stated. It does not say that the side trace is a boundary
value; that needs a weak derivative and is the subject of other trace statements.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace SideTrace

open CellCert.CellFormula

/-- The proposition `HeightStripTraceHolds`. For `c ≠ o`, `lo < hi`, continuous `wt` and `t`, and
`F`, `dF` such that `wt(r) t(r) F` and `wt(r) t(r) dF` are integrable on the strip,
`heightStripMoment c o lo hi wt F dF t` equals `∫_{lo}^{hi} wt(r) t(r) sideTrace (F(r, ·)) (dF(r,
·)) c o dr`. -/
theorem heightStripTrace : HeightStripTraceHolds := by
  intro c o lo hi wt F dF t _hco _hlh hwt ht hF hdF
  unfold heightStripMoment sideTrace
  have hK : IsCompact (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o)) := isCompact_Icc.prod isCompact_Icc
  have hB : ContinuousOn (fun p : ℝ × ℝ => ((((p.2 - o) / (c - o)) : ℝ) : ℂ))
      (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o)) := by
    apply Continuous.continuousOn
    fun_prop
  have h2 := hdF.continuousOn_mul hB hK
  have h1 := hF.const_mul ((((1 / (c - o)) : ℝ) : ℂ))
  have hG : IntegrableOn (fun p : ℝ × ℝ =>
      ((((1 / (c - o) : ℝ)) : ℂ) * F p + (((p.2 - o) / (c - o) : ℝ) : ℂ) * dF p) * ((wt p.1 * t p.1 : ℝ) : ℂ))
      (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o)) := by
    refine (IntegrableOn.add h1 h2).congr_fun (fun p _ => ?_) (measurableSet_Icc.prod measurableSet_Icc)
    simp only [Pi.add_apply]
    ring
  rw [setIntegral_prod_eq_integral_integral hG, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun r => ?_))
  simp only
  rw [integral_mul_const]
  ring

end SideTrace

end CertCell

end Breakdown
