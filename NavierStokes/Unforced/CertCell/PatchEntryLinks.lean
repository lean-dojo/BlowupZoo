/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.StripDataFlipLinks
import PDE.Analysis.MeasureTheory.IntervalIntegral

/-!
# The data of a patch entry give the traces on the patch against its test functions

The finite problem has as data the moments of the axial velocity mode on segments at the bottom of a
patch, while the credit bound is about traces against test functions.
`Breakdown.CertCell.Bridge.Internal.PatchEntryLinks.trace_data` shows that the matrix `traceMap` of
a valid patch entry turns the data of a perturbation into these traces, under three hypotheses on
traces and modes. Precisely, `traceMap` applied to `R.data v G` is the vector of the `patchTrace` of
the patch against its test functions, and the hypotheses are `StripMomentTraceHolds`,
`TraceHeightHolds` and `ModeHeightDerivHolds`. `NavierStokes.Unforced.CertCell.CreditPatchBound`
uses the theorem.

## Motivation

A patch entry lists segments of the bottom of a patch, test functions on each segment and a
matrix `traceMap`. The finite problem uses the moments of the axial velocity mode on the
segments as data. To apply the credit bound of a patch one must know that `traceMap` turns
these data into the traces against the test functions of the patch. This module proves it.
It serves the coupling entries of the cell layer (question `unforced`).

## The idea

Each datum is a strip moment of the mode over a segment, with a height that belongs to the
segment. A strip moment is the integral over the segment of the trace on `z = 0` (the upper
trace, defined by an integral over `[0, h]`) times the test function, and the upper trace
does not depend on the height `h` when the mode has a weak derivative in `z` on a longer
interval. So all data can be written with the height of the patch. The condition
`trace_expansion` of a patch entry says that `r` times a test function of the patch at
`(r, 0)` is, on each segment, the combination of the segment test functions with the
coefficients of `traceMap`. The segments cover `[inner, outer]` and overlap only in end
points, so the sum of the integrals over the segments is the integral over the bottom of
the patch.

## Main results

* **all** `Breakdown.CertCell.Bridge.Internal.PatchEntryLinks.trace_data`: for a valid patch
  entry `R` and a perturbation, `R.traceMap` applied to `R.data v G` is the vector of
  `patchTrace R.label v G R.inner R.outer R.height` against the test functions `R.test i`.
  The statements `StripMomentTraceHolds`, `TraceHeightHolds` and `ModeHeightDerivHolds` are
  hypotheses.
* **all** `Breakdown.CertCell.Bridge.Internal.PatchEntryLinks.data_eq`: under the same
  hypotheses each datum is the integral over its segment of the upper trace at the height of
  the patch times the test function of the segment.
* **general lemma** `Breakdown.CertCell.Bridge.Internal.PatchEntryLinks.trace_integrableOn`: if `F`
  and `dF` are integrable on `[lo, hi] × [0, h]`, the upper trace at height `h` of the slices
  `F (r, ·)` and `dF (r, ·)`, as a function of `r`, is integrable on `[lo, hi]`.

## Relations

`Breakdown.CertCell.Bridge.PatchEntry`, `Breakdown.CertCell.Bridge.IsPatchEntry` and the three
hypotheses are defined in `NavierStokes.Unforced.CertCell.BridgeStatements`. The module
imports `NavierStokes.Unforced.CertCell.StripDataFlipLinks`.
`NavierStokes.Unforced.CertCell.CreditPatchBound` uses
`Breakdown.CertCell.Bridge.Internal.PatchEntryLinks.trace_data`.

The module uses the shared lemmas `PDE.Analysis.sum_intervalIntegral_eq_of_cover_disjoint` of
`PDE.Analysis.MeasureTheory.IntervalIntegral`, and `PDE.Analysis.ae_forall_fin_ne` of
`PDE.Analysis.MeasureTheory.AlmostEverywhere`.

## What stays open

The three hypotheses are statements about traces and modes that other modules prove. That a
patch entry is valid is a hypothesis on data, which the conditions of a cell system supply.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Matrix

noncomputable section

namespace Breakdown.CertCell.Bridge

namespace Internal.PatchEntryLinks

/-- If `F` and `dF` are integrable on `[lo, hi] × [0, h]` with `h > 0`, then
`r ↦ upperTrace (F (r, ·)) (dF (r, ·)) h` is integrable on `[lo, hi]`. -/
theorem trace_integrableOn {F dF : ℝ × ℝ → ℂ} {lo hi h : ℝ} (hh : 0 < h)
    (hF : IntegrableOn F (Icc lo hi ×ˢ Icc 0 h)) (hdF : IntegrableOn dF (Icc lo hi ×ˢ Icc 0 h)) :
    IntegrableOn (fun r => upperTrace (fun z => F (r, z)) (fun z => dF (r, z)) h) (Icc lo hi) := by
  have hK : IsCompact (Icc lo hi ×ˢ Icc (0 : ℝ) h) := isCompact_Icc.prod isCompact_Icc
  have hc : Continuous (fun p : ℝ × ℝ => ((1 - p.2 / h : ℝ) : ℂ)) := by fun_prop
  have hk : IntegrableOn (fun p : ℝ × ℝ => dF p * ((1 - p.2 / h : ℝ) : ℂ) - F p / (h : ℂ))
      (Icc lo hi ×ˢ Icc 0 h) :=
    (hdF.mul_continuousOn hc.continuousOn hK).sub (hF.div_const _)
  have hk' : Integrable (fun p : ℝ × ℝ => dF p * ((1 - p.2 / h : ℝ) : ℂ) - F p / (h : ℂ))
      ((volume.restrict (Icc lo hi)).prod (volume.restrict (Icc (0 : ℝ) h))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hk
  refine hk'.integral_prod_left.neg.congr (Filter.Eventually.of_forall (fun r => ?_))
  rw [Pi.neg_apply]
  simp only [upperTrace]
  rw [intervalIntegral.integral_of_le hh.le, integral_Icc_eq_integral_Ioc]

open Internal.StripFlipLinks in
/-- If three trace statements hold, each datum `R.data v G d` of a valid patch entry `R` is an
integral over its segment of the upper trace at the patch height. The integrand is `upperTrace
(planeVel R.label v 2 r) (planeVelHeight R.label G 2 r) R.height` times the test function of the
datum on the segment, and `(v, G, H, g)` is a perturbation. The three statements are
`StripMomentTraceHolds`, `TraceHeightHolds` and `ModeHeightDerivHolds`. -/
theorem data_eq (hS : StripMomentTraceHolds) (hT : TraceHeightHolds) (hD : ModeHeightDerivHolds)
    (R : PatchEntry) (hR : IsPatchEntry R) {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hp : IsPerturbation Γ P v G H g) (d : Fin R.dataCount) :
    R.data v G d =
      ∫ r in (R.segment (R.dataOf d).1).lower..(R.segment (R.dataOf d).1).upper,
        upperTrace (planeVel R.label v 2 r) (planeVelHeight R.label G 2 r) R.height
          * (((R.segment (R.dataOf d).1).test (R.dataOf d).2 r : ℝ) : ℂ) := by
  have hDa := hD Γ P v G H g hp R.label 2
  rw [ae_restrict_iff' measurableSet_Ioi] at hDa
  have hseg := hR.segments (R.dataOf d).1
  obtain ⟨jF, jFz, -⟩ := plane_rect_integrable hp R.label 2 (b₁ := (R.segment (R.dataOf d).1).upper)
    (c₁ := 0) (d₁ := (R.segment (R.dataOf d).1).height) hseg.lower_pos
  have e0 := hS (R.segment (R.dataOf d).1).height (R.segment (R.dataOf d).1).lower
    (R.segment (R.dataOf d).1).upper (fun _ => 1) ((R.segment (R.dataOf d).1).test (R.dataOf d).2)
    _ _ hseg.height_pos hseg.lower_lt_upper jF jFz continuous_const (hseg.test_continuous _)
  refine e0.trans (intervalIntegral.integral_congr_ae ?_)
  filter_upwards [hDa] with r hr hmem
  rw [uIoc_of_le hseg.lower_lt_upper.le] at hmem
  have h2 := hr (hseg.lower_pos.trans hmem.1)
  have e := trace_eq_at_heights hT (fun k hk => (h2 k hk).1) hseg.height_pos hR.height_pos
  show (((1 : ℝ) * (R.segment (R.dataOf d).1).test (R.dataOf d).2 r : ℝ) : ℂ) *
      upperTrace (planeVel R.label v 2 r) (planeVelHeight R.label G 2 r) (R.segment (R.dataOf d).1).height = _
  rw [e]
  push_cast
  ring

open Internal.StripFlipLinks in
/-- If three trace statements hold, `traceMap` of a valid patch entry `R` maps its data `R.data v G`
to the traces of the patch against its test functions. The trace against `R.test i` is
`patchTrace R.label v G R.inner R.outer R.height (R.test i)`, and `(v, G, H, g)` is a perturbation.
The three statements are `StripMomentTraceHolds`, `TraceHeightHolds` and `ModeHeightDerivHolds`. -/
theorem trace_data (hS : StripMomentTraceHolds) (hT : TraceHeightHolds) (hD : ModeHeightDerivHolds)
    (R : PatchEntry) (hR : IsPatchEntry R) {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hp : IsPerturbation Γ P v G H g) :
    R.traceMap.map (fun t : ℝ => (t : ℂ)) *ᵥ R.data v G =
      fun i => patchTrace R.label v G R.inner R.outer R.height (fun p => (R.test i p : ℂ)) := by
  obtain ⟨iF, iFz, -⟩ := plane_rect_integrable hp R.label 2 (b₁ := R.outer) (c₁ := 0) (d₁ := R.height)
    hR.inner_pos
  have huI : IntegrableOn
      (fun r => upperTrace (planeVel R.label v 2 r) (planeVelHeight R.label G 2 r) R.height)
      (Icc R.inner R.outer) :=
    trace_integrableOn (F := fun p => planeVel R.label v 2 p.1 p.2)
      (dF := fun p => planeVelHeight R.label G 2 p.1 p.2) hR.height_pos iF iFz
  have hsub : ∀ s, Icc (R.segment s).lower (R.segment s).upper ⊆ Icc R.inner R.outer := fun s r hr =>
    ⟨(hR.segments_inside s).1.trans hr.1, hr.2.trans (hR.segments_inside s).2⟩
  have hdata := data_eq hS hT hD R hR hp
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hdata]
  calc ∑ d, ((R.traceMap i d : ℝ) : ℂ) *
        ∫ r in (R.segment (R.dataOf d).1).lower..(R.segment (R.dataOf d).1).upper,
          upperTrace (planeVel R.label v 2 r) (planeVelHeight R.label G 2 r) R.height
            * (((R.segment (R.dataOf d).1).test (R.dataOf d).2 r : ℝ) : ℂ)
      = ∑ d, ∑ s, ∫ r in (R.segment s).lower..(R.segment s).upper,
          upperTrace (planeVel R.label v 2 r) (planeVelHeight R.label G 2 r) R.height
            * (((if (R.dataOf d).1 = s then R.traceMap i d * (R.segment (R.dataOf d).1).test (R.dataOf d).2 r
                else 0 : ℝ)) : ℂ) := by
        refine Finset.sum_congr rfl (fun d _ => ?_)
        rw [Finset.sum_eq_single (R.dataOf d).1]
        · simp only [ite_true]
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr (fun r _ => ?_)
          push_cast
          ring
        · intro s _ hs
          simp [Ne.symm hs]
        · intro h
          exact absurd (Finset.mem_univ _) h
    _ = ∑ s, ∑ d, ∫ r in (R.segment s).lower..(R.segment s).upper,
          upperTrace (planeVel R.label v 2 r) (planeVelHeight R.label G 2 r) R.height
            * (((if (R.dataOf d).1 = s then R.traceMap i d * (R.segment (R.dataOf d).1).test (R.dataOf d).2 r
                else 0 : ℝ)) : ℂ) := Finset.sum_comm
    _ = ∑ s, ∫ r in (R.segment s).lower..(R.segment s).upper,
          upperTrace (planeVel R.label v 2 r) (planeVelHeight R.label G 2 r) R.height
            * ((r * R.test i (r, 0) : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        have hseg := hR.segments s
        rw [← intervalIntegral.integral_finsetSum]
        · refine intervalIntegral.integral_congr (fun r hr => ?_)
          rw [uIcc_of_le hseg.lower_lt_upper.le] at hr
          rw [← Finset.mul_sum, ← Complex.ofReal_sum, hR.trace_expansion i s r hr.1 hr.2]
        · intro d _
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hseg.lower_lt_upper.le]
          refine (huI.mono_set (hsub s)).mul_continuousOn ?_ isCompact_Icc
          refine (Complex.continuous_ofReal.comp ?_).continuousOn
          exact Continuous.if_const _ (continuous_const.mul ((hR.segments _).test_continuous _))
            continuous_const
    _ = ∫ r in R.inner..R.outer,
          upperTrace (planeVel R.label v 2 r) (planeVelHeight R.label G 2 r) R.height
            * ((r * R.test i (r, 0) : ℝ) : ℂ) := by
        refine sum_intervalIntegral_eq_of_cover_disjoint _ (fun s => (R.segment s).lower) (fun s => (R.segment s).upper) ?_
          hR.inner_lt_outer.le (fun s => (hR.segments s).lower_lt_upper.le) hR.segments_cover
          hR.segments_disjoint hR.segments_inside
        refine huI.mul_continuousOn ?_ isCompact_Icc
        refine (Complex.continuous_ofReal.comp ?_).continuousOn
        exact continuous_id.mul (((hR.test_slope_bound i).continuous).comp (continuous_id.prodMk continuous_const))
    _ = patchTrace R.label v G R.inner R.outer R.height (fun p => (R.test i p : ℂ)) := by
        unfold patchTrace
        refine intervalIntegral.integral_congr (fun r _ => ?_)
        simp only []
        push_cast
        ring


end Internal.PatchEntryLinks

end Breakdown.CertCell.Bridge
