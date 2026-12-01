/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SegmentPairDefs
public import NavierStokes.Unforced.FracCell.MeshDataAffineModes
public import NavierStokes.Unforced.FracCell.CylModeWeak
public import NavierStokes.Unforced.FracCell.ModeRadialPartsA
import PDE.Analysis.MeasureTheory.Integral

/-!
# The pressure mode and the radial mode of the pressure gradient form a weak pair

An admissible tuple `x` ends with a gradient field `Q`, and the pressure of a layout `L` is the
potential of `Q` minus a gauge constant. If `L` has the order of the cell data,
`Breakdown.CellCert.CellFormula.modes_radial_pair_pressure` shows that the pressure mode
`L.pressMode n x` and the mode `L.pressureGradMode n x 0` of the radial component of `Q` form an
`IsRadialWeakPair`. It rests on `Breakdown.CellCert.CellFormula.pressure_weak`: the potential of `Q`
minus any constant has the weak gradient `Q`.
`NavierStokes.Unforced.FracCell.SegmentIndependenceParts` and
`NavierStokes.Unforced.FracCell.LayoutRowPressureBoundaryParts` use the pair.

## Motivation

The fifth entry of an admissible tuple is a gradient field `Q`, which stands for the gradient
of a pressure. The true data of a cell layout contain moments of the pressure on face
segments. For these the angular modes of the potential of `Q` and of `Q` itself must form weak
derivative pairs. This module proves the radial pair and the weak identity for the potential.
It serves the analogue with fractional dissipation (the bound for one cell of the fractional
cell system), and the cell layer of the unforced chain uses its lemmas too
(question `unforced`).

## The idea

The potential `potentialOf Q` of a gradient field satisfies `∫ ∂_j φ q = -∫ φ Q_j` for test
functions `φ`. The integral of a derivative of a test function is zero, so a constant can be
subtracted from the potential (`pressure_weak`); the layout subtracts the gauge constant.
Taking angular modes of this identity, with test functions supported in `r > 0`, gives the
weak pair of the pressure mode and of the mode of the radial component of `Q`. Integrability
away from the axis follows from the integrability of `r` times the function (`off_axis_int`).

## Main results

* **all** `Breakdown.CellCert.CellFormula.modes_radial_pair_pressure`: for an admissible tuple
  `x`, a layout `L` of the same order and a mode `n`,
  `IsRadialWeakPair (L.pressMode n x) (L.pressureGradMode n x 0)`.
* **general lemma** `Breakdown.CellCert.CellFormula.pressure_weak`: for a gradient field `Q` and a
  real `e`, `∫ ∂_j φ (potentialOf Q - e) = -∫ φ ⟨Q, e_j⟩` for every test function `φ` and every `j`.
* **general lemma** `Breakdown.FracInternal.SegmentModes.off_axis_int`: if `r F` is integrable on a
  measurable set on which `|r| ≥ δ > 0`, then `F` is integrable there.

## Relations

The module uses `Breakdown.CellCert.CellFormula.IsRadialWeakPair` of
`NavierStokes.Unforced.FracCell.SegmentPairDefs`, and the modules
`NavierStokes.Unforced.FracCell.MeshDataAffineModes`,
`NavierStokes.Unforced.FracCell.CylModeWeak` and
`NavierStokes.Unforced.FracCell.ModeRadialPartsA`. Its results are used by
`NavierStokes.Unforced.FracCell.SegmentModesHeight`,
`NavierStokes.Unforced.FracCell.SegmentIndependenceParts`,
`NavierStokes.Unforced.FracCell.LayoutRowPressureBoundaryParts`,
`NavierStokes.Unforced.CertCell.RowsMatchTracePairs` and
`NavierStokes.Unforced.CertCell.LabelRowProfilePressure`.

The module uses the shared lemma `Breakdown.deriv_integral_zero` of
`NavierStokes.Unforced.Space.Calculus`.

## What stays open

Nothing inside the module. `potentialOf Q` is defined by choice, with the value zero if `Q`
has no potential; for a gradient field a potential exists, and this is used here.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown.FracInternal.SegmentModes

/-- If `r F` is integrable on a measurable set on which `|r| ≥ δ > 0`, then `F` is integrable there.
-/
theorem off_axis_int {F : ℝ × ℝ → ℂ} {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ p ∈ S, δ ≤ |p.1|) (hw : IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * F p) S) : IntegrableOn F S := by
  have hm : AEStronglyMeasurable F (volume.restrict S) := by
    have h2 := (Complex.measurable_ofReal.comp (measurable_fst.inv)).aestronglyMeasurable.mul hw.aestronglyMeasurable
    refine h2.congr ?_
    filter_upwards [ae_restrict_mem hS] with p hp
    have hp0 : p.1 ≠ 0 := fun h => by
      have := hd p hp
      rw [h, abs_zero] at this
      linarith
    show ((p.1⁻¹ : ℝ) : ℂ) * ((p.1 : ℂ) * F p) = F p
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hp0, Complex.ofReal_one, one_mul]
  refine Integrable.mono' (hw.norm.const_mul (1 / δ)) hm ?_
  filter_upwards [ae_restrict_mem hS] with p hp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
  refine le_mul_of_one_le_left (norm_nonneg _) ?_
  rw [div_mul_eq_mul_div, one_mul, one_le_div hδ]
  exact hd p hp

end Breakdown.FracInternal.SegmentModes

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis
open Breakdown.FracInternal.SegmentModes

/-- For a gradient field `Q` and a real `e`, `∫ ∂_j φ (potentialOf Q - e) = -∫ φ ⟨Q, e_j⟩` for every
test function `φ` and every `j`. -/
theorem pressure_weak {Q : Space → Space} (hQ : IsGradientField Q) (e : ℝ) :
    ∀ φ : Space → ℝ, IsTestScalar φ → ∀ j : Fin 3,
      ∫ y, fderiv ℝ φ y (unitVector j) • (potentialOf Q y - e) =
        -∫ y, φ y • (innerSL ℝ (Q y) : Space →L[ℝ] ℝ) (unitVector j) := by
  intro φ hφ j
  have hq := MeshGaugeLinearPotential.potentialOf_spec Q hQ
  have hloc := Breakdown.FracInternal.MeshDataAffineModes.pot_locInt hq
  have hz := deriv_integral_zero (hφ.1.of_le (by simp)) hφ.2 (unitVector j)
  have hd : Continuous (fun y => fderiv ℝ φ y (unitVector j)) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable (fun y => fderiv ℝ φ y (unitVector j) * potentialOf Q y) :=
    hloc.integrable_smul_left_of_hasCompactSupport hd (hφ.2.fderiv_apply (𝕜 := ℝ) _)
  have i2 : Integrable (fun y => fderiv ℝ φ y (unitVector j) * e) := hz.1.mul_const e
  have e1 : (fun y => fderiv ℝ φ y (unitVector j) • (potentialOf Q y - e)) =
      fun y => fderiv ℝ φ y (unitVector j) * potentialOf Q y - fderiv ℝ φ y (unitVector j) * e := by
    funext y; rw [smul_eq_mul]; ring
  have e2 : (fun y => φ y • (innerSL ℝ (Q y) : Space →L[ℝ] ℝ) (unitVector j)) =
      fun y => φ y * inner ℝ (Q y) (unitVector j) := by
    funext y; rw [smul_eq_mul, innerSL_apply_apply]
  rw [e1, e2, integral_sub i1 i2, integral_mul_const, hz.2, zero_mul, sub_zero]
  exact hq.2.2 φ hφ j

theorem modes_radial_pair_pressure {k N : ℕ} (c : FracCellData k N) (x : FieldTuple k) (hx : IsAdmissible c x)
    (L : CellLayout) (_hL : L.order = c.order) (n : ℤ) :
    IsRadialWeakPair (L.pressMode n x) (L.pressureGradMode n x 0) := by
  have hG : IsGradientField x.2.2.2.2 := hx.2.1
  have hint := fun r₁ r₂ z₁ z₂ =>
    MeshDataAffineModes.gradient_modes_integrable L.order x.2.2.2.2 hG n (L.gaugeValue x / L.gaugeUnit).re
      r₁ r₂ z₁ z₂
  refine ⟨fun R Z => ⟨(hint 0 R (-Z) Z).1, (hint 0 R (-Z) Z).2 0⟩, fun δ R Z hδ => ?_, ?_⟩
  · refine off_axis_int (measurableSet_Icc.prod measurableSet_Icc) hδ (fun p hp => ?_) ((hint δ R (-Z) Z).2 0)
    rw [abs_of_pos (hδ.trans_le hp.1.1)]
    exact hp.1.1
  · intro ψ hψ hc hpos
    have hq := MeshGaugeLinearPotential.potentialOf_spec x.2.2.2.2 hG
    obtain ⟨_, _, hQ2, hQm, _⟩ := hG
    have hQloc := Breakdown.FracInternal.MeshDataAffineModes.locInt_of_sq hQm hQ2
    have hf : LocallyIntegrable (L.pressureOf x) volume :=
      (Breakdown.FracInternal.MeshDataAffineModes.pot_locInt hq).sub (locallyIntegrable_const _)
    have hg : ∀ j : Fin 3, LocallyIntegrable
        (fun y => (innerSL ℝ (x.2.2.2.2 y) : Space →L[ℝ] ℝ) (unitVector j)) volume := by
      intro j
      refine (locallyIntegrable_iff).2 fun K hK => ?_
      refine Integrable.mono' ((hQloc.integrableOn_isCompact hK).norm)
        ((hQm.inner aestronglyMeasurable_const).restrict) (Filter.Eventually.of_forall fun y => ?_)
      rw [innerSL_apply_apply]
      refine (norm_inner_le_norm _ _).trans ?_
      simp [unitVector]
    have hw := (cylModeWeak ℝ (L.pressureOf x) (fun y => (innerSL ℝ (x.2.2.2.2 y) : Space →L[ℝ] ℝ)) hf hg
      (pressure_weak hx.2.1 _) (fun _ => ContinuousLinearMap.id ℝ ℝ) contDiff_const L.order n ψ hψ hc hpos).1
    have hpm : ∀ p : ℝ × ℝ, L.pressMode n x p = (1 / (2 * Real.pi) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth L.order n * θ : ℝ) * Complex.I) *
          ((ContinuousLinearMap.id ℝ ℝ (L.pressureOf x (cylPoint p.1 θ p.2)) : ℝ) : ℂ) := by
      intro p
      rfl
    have hgm : ∀ p : ℝ × ℝ, L.pressureGradMode n x 0 p = (1 / (2 * Real.pi) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth L.order n * θ : ℝ) * Complex.I) *
          ((ContinuousLinearMap.id ℝ ℝ ((innerSL ℝ (x.2.2.2.2 (cylPoint p.1 θ p.2)) : Space →L[ℝ] ℝ)
            (radialUnit θ)) : ℝ) : ℂ) := by
      intro p
      simp only [ContinuousLinearMap.id_apply, innerSL_apply_apply]
      rfl
    simp only [hpm, hgm]
    exact integral_mul_const_mul_eq_neg _ hw

end Breakdown.CellCert.CellFormula
