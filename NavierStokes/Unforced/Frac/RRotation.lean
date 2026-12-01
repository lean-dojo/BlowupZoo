/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StRealize
public import NavierStokes.Unforced.FreqTr.FieldOp
public import NavierStokes.Unforced.FreqTr.Rotation
public import PDE.Analysis.Complex.Definitions

/-!
# Rotations commute with the fractional heat flow and with the dilation

## Motivation

The orbit of a rotating profile is periodic up to the rotation `rotX R` of `Freq.X`. The
transfer theorem needs that this isometry commutes with the operators of the framework. This
module proves it for the heat flow and the dilation. It serves the realization of the
fractional equations, in the analogue with fractional dissipation (question `unforced`).

## The idea

On the Fourier side a rotation acts by `f ↦ R f(R⁻¹ ξ)`. The heat factor depends on `ξ` only
through `|ξ|`, and the dilation scales the argument by a positive number and multiplies by a
number; both commute with the rotation of the argument and with the linear map `R` on the
values. The statements on `L²` pass to `X`, since the operators on `X` are restrictions. For
`μ ≤ 0` the dilation is zero by definition, and the rule is trivial.

## Main results

* **all** `Breakdown.Freq.fracRotationAlgebra`: for `α > 0`, `FracHeatSemigroup α` and
  `FracDilationAlgebra α` imply `FracRotationAlgebra α`: for every linear isometry `R` of
  `ℝ³`, `rotX R` commutes with `fracHeatX α t` for all `t` and with `fracDilX α μ` for all `μ`.
* **general lemma** `Breakdown.Freq.FracInternal.Rotation.rotL2_fracHeatL2`:
  `rotL2 R (fracHeatL2 α t y) = fracHeatL2 α t (rotL2 R y)`.
* **general lemma** `Breakdown.Freq.FracInternal.Rotation.rotL2_fracDilL2`: for `μ > 0`,
  `rotL2 R (fracDilL2 α μ y) = fracDilL2 α μ (rotL2 R y)`.

## Relations

`Breakdown.Freq.FracRotationAlgebra` is defined in `NavierStokes.Unforced.Frac.StRealize`; the
module uses `NavierStokes.Unforced.FreqTr.Rotation`. The theorem is used by
`NavierStokes.Unforced.Frac.RExports` and `NavierStokes.Unforced.FracCert.MildSimCompose`.

## What stays open

Nothing beyond the two hypotheses, which `Breakdown.Freq.fracHeatSemigroup` and
`Breakdown.Freq.fracDilationAlgebra_holds` prove.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace FracInternal.Rotation

open Internal.Rotation

theorem rotL2_fracHeatL2 (R : Space ≃ₗᵢ[ℝ] Space) (α t : ℝ) (y : L2C) :
    rotL2 R (fracHeatL2 α t y) = fracHeatL2 α t (rotL2 R y) := by
  have hR := rotL2_realized fieldOpRealized R
  rcases fieldOp_cases id (fun ξ => fracHeatFactor α t ξ • ContinuousLinearMap.id ℝ Coef) with h | h
  · simp only [fracHeatL2, h, zero_apply, map_zero]
  · change IsRealizedBy (fracHeatL2 α t) _ _ at h
    apply Lp.ext
    filter_upwards [hR (fracHeatL2 α t y), ae_comp (qmp_liso R.symm) (h y), h (rotL2 R y), hR y]
      with ξ a b c d
    simp only [id] at b c
    rw [a, b, c, d]
    simp [fracHeatFactor, map_smul]

theorem rotL2_fracDilL2 (R : Space ≃ₗᵢ[ℝ] Space) (α : ℝ) {μ : ℝ} (hμ : 0 < μ) (y : L2C) :
    rotL2 R (fracDilL2 α μ y) = fracDilL2 α μ (rotL2 R y) := by
  have hR := rotL2_realized fieldOpRealized R
  have hc : μ ^ (-(1 / (2 * α))) ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
  rcases fieldOp_cases (fun ξ => (μ ^ (-(1 / (2 * α)))) • ξ)
      (fun _ => (μ ^ (1 - 3 / (2 * α))) • ContinuousLinearMap.id ℝ Coef) with h | h
  · simp only [fracDilL2, h, zero_apply, map_zero]
  · change IsRealizedBy (fracDilL2 α μ) _ _ at h
    apply Lp.ext
    filter_upwards [hR (fracDilL2 α μ y), ae_comp (qmp_liso R.symm) (h y), h (rotL2 R y),
      ae_comp (MeasureTheory.Measure.quasiMeasurePreserving_smul MeasureTheory.volume hc) (hR y)] with ξ a b c d
    rw [a, b, c, d]
    simp [map_smul]

end FracInternal.Rotation

open Internal.Rotation FracInternal.Rotation in
theorem fracRotationAlgebra (α : ℝ) (_hα : 0 < α) (h1 : FracHeatSemigroup α)
    (h2 : FracDilationAlgebra α) : FracRotationAlgebra α := by
  intro R
  refine ⟨fun t x => ?_, fun μ x => ?_⟩
  · apply Subtype.ext
    rw [rotX_coe fieldOpRealized, h1.2.2.2.2.2, h1.2.2.2.2.2, rotX_coe fieldOpRealized,
      rotL2_fracHeatL2]
  · by_cases hμ : 0 < μ
    · apply Subtype.ext
      rw [rotX_coe fieldOpRealized, h2.2.2.2.2 μ hμ, h2.2.2.2.2 μ hμ, rotX_coe fieldOpRealized,
        rotL2_fracDilL2 R α hμ]
    · simp [fracDilX, hμ]

end Breakdown.Freq
