/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.GaugePlaneOddMain
import PDE.Analysis.MeasureTheory.AlmostEverywhere
import PDE.Analysis.MeasureTheory.Integrability

/-!
# Three moments on the plane z = 0 that vanish for the angular index zero

The reflection `z ↦ −z` maps a mode of index `(ν, 0)` with even `ν` to itself, so a component that
changes sign under the reflection has vanishing moments on the plane `z = 0`. We prove three such
cases from hypotheses on reflected moments, for example
`Breakdown.CertCell.PlaneOdd.Internal.strip_velocity_zero`: the strip moment of a velocity component
with `frameSign a = −1` is zero. The hypotheses are `StripDataFlipAxisHolds` or
`CornerDataFlipAxisHolds`, `HarmonicLiftStatement` and `PeriodicSecondOrderHolds`, for a
perturbation with the reflection symmetry. `NavierStokes.Unforced.CertCell.GaugePlaneOdd` uses the
three results.

## Motivation

For a mode of angular index zero and even time frequency, the reflection `z ↦ −z` maps the
mode to itself. Components that change sign under the reflection have vanishing moments on
the plane `z = 0`. This module proves the three cases that the gauge statement needs. It
serves the cell layer, which derives the coercive estimate of an extended certificate from
a cell system (question `unforced`).

## The idea

Take an even `ν`. The cosine part plus `i` times the sine part of a strip moment of the
harmonics is the strip moment of the mode of index `(ν, 0)`. The reflected index is again
`(ν, 0)`. For a velocity component `a` with `frameSign a = −1`, the statement on reflected strip
moments says that the moment equals minus itself, so it is zero. For the height derivative
of a gradient component the sign is `−frameSign a`, so the moment vanishes when
`frameSign a = 1`; here the weight is `r`, which is admissible at the axis. The corner moment
of a component with `frameSign a = −1` vanishes in the same way.

## Main results

* **all** `Breakdown.CertCell.PlaneOdd.Internal.strip_velocity_zero`: if
  `StripDataFlipAxisHolds`, `HarmonicLiftStatement` and `PeriodicSecondOrderHolds` hold, then for
  a perturbation with the reflection symmetry, an even `ν`, a component `a` with
  `frameSign a = −1`, `lo ≥ 0`, `h > 0` and continuous `wt`, `t`, the strip moment on `z = 0` of
  the cosine harmonic of the velocity plus `i` times that of the sine harmonic is zero.
* **all** `Breakdown.CertCell.PlaneOdd.Internal.strip_gradient_zero`: under the same
  statements, for `frameSign a = 1`, the strip moment with the weight `r` of the height
  derivative of the component `a`, cosine part plus `i` times sine part, is zero.
* **all** `Breakdown.CertCell.PlaneOdd.Internal.corner_zero`: if `CornerDataFlipAxisHolds`,
  `HarmonicLiftStatement` and `PeriodicSecondOrderHolds` hold, then for `frameSign a = −1`,
  `cr > 0` and `h > 0` the corner moment at `(cr, 0)` with the sides `cr + 1`, `h`, cosine part
  plus `i` times sine part, is zero.

## Relations

The module imports `NavierStokes.Unforced.CertCell.GaugePlaneOddMain` and uses
`Breakdown.CertCell.PlaneOdd.Internal.lift_even`,
`Breakdown.CertCell.PlaneOdd.Internal.strip_combine` and
`Breakdown.CertCell.PlaneOdd.Internal.corner_combine`.
`NavierStokes.Unforced.CertCell.GaugePlaneOdd` uses the three results, and
`NavierStokes.Unforced.CertCell.RowsMatchKeyFlipMain` uses `strip_velocity_zero`.

## What stays open

The statements on reflected moments, the lift of time harmonics and the regularity of a
perturbation are hypotheses here; they are proved in their own modules.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown

namespace CertCell

namespace PlaneOdd.Internal

open SteadyCert CellCert CellCert.Assembly CellCert.CellAnalysis CellCert.CellFormula CellCert.CellEnergy
open CellCert.CellCoordinates CellCalculus LocalField PlaneFlipFacts

variable {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
  {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g : ℝ → Space → Space}

/-- If `StripDataFlipAxisHolds`, `HarmonicLiftStatement` and `PeriodicSecondOrderHolds` hold, a
strip moment of the velocity on `z = 0` is zero. Here the perturbation has the symmetry `flipPoint`
without time shift, `ν` is even, the component `a` has `frameSign a = -1`, `lo ≥ 0`, `h > 0`, and
`wt`, `t` are continuous. The moment is `heightStripMoment 0 h lo hi wt` of the angular mode of
order zero of the cosine harmonic `ν` of the velocity, with its height derivative, plus `i` times
that of the sine harmonic. -/
theorem strip_velocity_zero (hS : StripDataFlipAxisHolds) (hL : HarmonicLiftStatement) (hP : PeriodicSecondOrderHolds)
    (hp : IsPerturbation Γ P v G H g) (hf : ∃ γ ∈ Γ, (∀ y, γ.1 y = flipPoint y) ∧ γ.2 = 0) (m : ℕ) {ν : ℤ}
    (hν : Even ν) (a : Fin 3) (ha : frameSign a = -1) {lo hi h : ℝ} (hlo : 0 ≤ lo) (hh : 0 < h)
    {wt t : ℝ → ℝ} (hwt : Continuous wt) (ht : Continuous t) :
    heightStripMoment 0 h lo hi wt (fun p => modeVec m 0 (harmonicCos ν v) p.1 p.2 a)
        (gradMode m 0 (harmonicCos ν G) a 2) t
      + Complex.I * heightStripMoment 0 h lo hi wt (fun p => modeVec m 0 (harmonicSin ν v) p.1 p.2 a)
        (gradMode m 0 (harmonicSin ν G) a 2) t = 0 := by
  by_cases hlh : lo < hi
  swap
  · rw [strip_null _ _ _ _ _ _ _ _ hlh, strip_null _ _ _ _ _ _ _ _ hlh, mul_zero, add_zero]
  obtain ⟨hc, hs, hae⟩ := lift_even hL m (hP Γ P v G H g hp) hν
  have hK : IsCompact (Icc lo hi ×ˢ Icc (min 0 h) (max 0 h)) := isCompact_Icc.prod isCompact_Icc
  have hM : MeasurableSet (Icc lo hi ×ˢ Icc (min 0 h) (max 0 h)) := measurableSet_Icc.prod measurableSet_Icc
  obtain ⟨cV, cG⟩ := mode_int hc m (hi := hi) (z₁ := min 0 h) (z₂ := max 0 h) hlo
  obtain ⟨sV, sG⟩ := mode_int hs m (hi := hi) (z₁ := min 0 h) (z₂ := max 0 h) hlo
  rw [strip_combine (F := SideTrace.planeVelocity (ν, 0) v a) (dF := SideTrace.planeGrad (ν, 0) G a 2)
    (integrableOn_add_mul_continuous_of_isCompact hK (cV a) (cG a 2) 0 h hwt ht) (integrableOn_add_mul_continuous_of_isCompact hK (sV a) (sG a 2) 0 h hwt ht)
    (by
      filter_upwards [ae_restrict_of_ae_fst_pos_imp hM (fun p hp => hlo.trans hp.1.1) hae] with p hp
      exact ⟨hp.1 a, hp.2.1 a 2⟩)]
  have e := (hS Γ P v G H g hp hf (ν, 0) a lo hi h h wt t hlo hlh hh hh hwt ht).1
  rw [flipLabel_axis, ha] at e
  push_cast at e
  linear_combination e / 2

/-- If `StripDataFlipAxisHolds`, `HarmonicLiftStatement` and `PeriodicSecondOrderHolds` hold, a
strip moment of a height derivative on `z = 0` is zero. Here the perturbation has the symmetry
`flipPoint` without time shift, `ν` is even, the component `a` has `frameSign a = 1`, `lo ≥ 0`,
`h > 0` and `t` is continuous. The moment is `heightStripMoment 0 h lo hi` with the weight `r` of
the height derivative of the component `a` of the velocity, in the angular mode of order zero of the
cosine harmonic `ν`, plus `i` times that of the sine harmonic. -/
theorem strip_gradient_zero (hS : StripDataFlipAxisHolds) (hL : HarmonicLiftStatement) (hP : PeriodicSecondOrderHolds)
    (hp : IsPerturbation Γ P v G H g) (hf : ∃ γ ∈ Γ, (∀ y, γ.1 y = flipPoint y) ∧ γ.2 = 0) (m : ℕ) {ν : ℤ}
    (hν : Even ν) (a : Fin 3) (ha : frameSign a = 1) {lo hi h : ℝ} (hlo : 0 ≤ lo) (hh : 0 < h)
    {t : ℝ → ℝ} (ht : Continuous t) :
    heightStripMoment 0 h lo hi (fun r => r) (gradMode m 0 (harmonicCos ν G) a 2)
        (modeThird m 0 (harmonicCos ν H) a 2 2) t
      + Complex.I * heightStripMoment 0 h lo hi (fun r => r) (gradMode m 0 (harmonicSin ν G) a 2)
        (modeThird m 0 (harmonicSin ν H) a 2 2) t = 0 := by
  by_cases hlh : lo < hi
  swap
  · rw [strip_null _ _ _ _ _ _ _ _ hlh, strip_null _ _ _ _ _ _ _ _ hlh, mul_zero, add_zero]
  obtain ⟨hc, hs, hae⟩ := lift_even hL m (hP Γ P v G H g hp) hν
  have hK : IsCompact (Icc lo hi ×ˢ Icc (min 0 h) (max 0 h)) := isCompact_Icc.prod isCompact_Icc
  have hM : MeasurableSet (Icc lo hi ×ˢ Icc (min 0 h) (max 0 h)) := measurableSet_Icc.prod measurableSet_Icc
  have hbox : IsCellBox ⟨lo, hi, min 0 h, max 0 h⟩ :=
    ⟨⟨hlo, hlh⟩, ⟨le_min le_rfl hh.le, min_lt_max.2 hh.ne⟩⟩
  obtain ⟨-, cG⟩ := mode_int hc m (hi := hi) (z₁ := min 0 h) (z₂ := max 0 h) hlo
  obtain ⟨-, sG⟩ := mode_int hs m (hi := hi) (z₁ := min 0 h) (z₂ := max 0 h) hlo
  rw [strip_combine (wt := fun r => r) (F := SideTrace.planeGrad (ν, 0) G a 2) (dF := planeSlope (ν, 0) H a 2 2)
    (integrableOn_add_mul_fst_mul_of_isCompact hK (cG a 2) (third_weighted hc hbox m a 2 2) 0 h ht hM)
    (integrableOn_add_mul_fst_mul_of_isCompact hK (sG a 2) (third_weighted hs hbox m a 2 2) 0 h ht hM)
    (by
      filter_upwards [ae_restrict_of_ae_fst_pos_imp hM (fun p hp => hlo.trans hp.1.1) hae] with p hp
      exact ⟨hp.2.1 a 2, hp.2.2 a 2 2⟩)]
  have e := (hS Γ P v G H g hp hf (ν, 0) a lo hi h h (fun r => r) t hlo hlh hh hh continuous_id ht).2
    (PlaneFlipFacts.axis_admissible hlo ht)
  rw [flipLabel_axis, ha] at e
  push_cast at e
  linear_combination e / 2

/-- If `CornerDataFlipAxisHolds`, `HarmonicLiftStatement` and `PeriodicSecondOrderHolds` hold, a
corner moment of the velocity at a point `(cr, 0)` is zero. Here the perturbation has the symmetry
`flipPoint` without time shift, `ν` is even, the component `a` has `frameSign a = -1`, `cr > 0` and
`h > 0`. The moment is `cornerMoment cr (cr + 1) 0 h` of the angular mode of order zero of the
cosine harmonic `ν` of the velocity and its derivatives, plus `i` times that of the sine harmonic.
-/
theorem corner_zero (hC : CornerDataFlipAxisHolds) (hL : HarmonicLiftStatement) (hP : PeriodicSecondOrderHolds)
    (hp : IsPerturbation Γ P v G H g) (hf : ∃ γ ∈ Γ, (∀ y, γ.1 y = flipPoint y) ∧ γ.2 = 0) (m : ℕ) {ν : ℤ}
    (hν : Even ν) (a : Fin 3) (ha : frameSign a = -1) {cr h : ℝ} (hcr : 0 < cr) (hh : 0 < h) :
    cornerMoment cr (cr + 1) 0 h (fun p => modeVec m 0 (harmonicCos ν v) p.1 p.2 a)
        (gradMode m 0 (harmonicCos ν G) a 0) (gradMode m 0 (harmonicCos ν G) a 2)
        (modeThird m 0 (harmonicCos ν H) a 0 2)
      + Complex.I * cornerMoment cr (cr + 1) 0 h (fun p => modeVec m 0 (harmonicSin ν v) p.1 p.2 a)
        (gradMode m 0 (harmonicSin ν G) a 0) (gradMode m 0 (harmonicSin ν G) a 2)
        (modeThird m 0 (harmonicSin ν H) a 0 2) = 0 := by
  obtain ⟨hc, hs, hae⟩ := lift_even hL m (hP Γ P v G H g hp) hν
  have hne : cr ≠ cr + 1 := ne_of_lt (lt_add_one cr)
  have hK : IsCompact (Icc (min cr (cr + 1)) (max cr (cr + 1)) ×ˢ Icc (min 0 h) (max 0 h)) :=
    isCompact_Icc.prod isCompact_Icc
  have hM : MeasurableSet (Icc (min cr (cr + 1)) (max cr (cr + 1)) ×ˢ Icc (min 0 h) (max 0 h)) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hlo : 0 < min cr (cr + 1) := lt_min hcr (by linarith)
  have hbox : IsCellBox ⟨min cr (cr + 1), max cr (cr + 1), min 0 h, max 0 h⟩ :=
    ⟨⟨hlo.le, min_lt_max.2 hne⟩, ⟨le_min le_rfl hh.le, min_lt_max.2 hh.ne⟩⟩
  obtain ⟨cV, cG⟩ := mode_int hc m (hi := max cr (cr + 1)) (z₁ := min 0 h) (z₂ := max 0 h) hlo.le
  obtain ⟨sV, sG⟩ := mode_int hs m (hi := max cr (cr + 1)) (z₁ := min 0 h) (z₂ := max 0 h) hlo.le
  rw [corner_combine (F := SideTrace.planeVelocity (ν, 0) v a) (Fr := SideTrace.planeGrad (ν, 0) G a 0) (Fz := SideTrace.planeGrad (ν, 0) G a 2)
    (Frz := planeSlope (ν, 0) H a 0 2)
    (corner_integrable hK (cV a) (cG a 0) (cG a 2) (third_plain hc hbox hlo m a 0 2) _ _ _ _)
    (corner_integrable hK (sV a) (sG a 0) (sG a 2) (third_plain hs hbox hlo m a 0 2) _ _ _ _)
    (by
      filter_upwards [ae_restrict_of_ae_fst_pos_imp hM (fun p hp => hlo.le.trans hp.1.1) hae] with p hp
      exact ⟨hp.1 a, hp.2.1 a 0, hp.2.1 a 2, hp.2.2 a 0 2⟩)]
  have e := hC Γ P v G H g hp hf (ν, 0) a cr (cr + 1) h h hcr (by linarith) hne hh hh
  rw [flipLabel_axis, ha] at e
  push_cast at e
  linear_combination e / 2

end PlaneOdd.Internal

end CertCell

end Breakdown
