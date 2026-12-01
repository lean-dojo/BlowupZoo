/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpace
public import NavierStokes.Unforced.Frac.OpCovariance
import PDE.Analysis.Calculus.SpaceTime.TimeFirst

/-!
# From unit viscosity to every viscosity

## Motivation

The chain produces a datum without a global smooth solution of bounded energy for the
viscosity one. The conclusion `Breakdown.FractionalBreakdownOnSpace` asks for such a datum
for every viscosity `ν > 0`. This module passes from one to the other by a scaling. It
serves the end of the analogue with fractional dissipation on `ℝ³` (question `unforced`).

## The idea

If `(u, p)` solves the equations with viscosity `ν` from the datum `ν u₀`, then
`ũ(t, x) = ν⁻¹ u(t/ν, x)` and `p̃(t, x) = ν⁻² p(t/ν, x)` solve them with viscosity one from
`u₀`: the time derivative, the advection term and the pressure gradient pick up `ν⁻²`, and
the dissipation term `ν (-Δ)^α u` becomes `ν⁻² ν (-Δ)^α u = ν⁻¹ (-Δ)^α u = (-Δ)^α ũ`. Only
the amplitude and the time are scaled, not the space variable. Smoothness and zero
divergence are kept, and the energy bound is multiplied by `ν⁻²`. So a solution of bounded
energy for `ν` from `ν u₀` would give one for viscosity one from `u₀`.

## Main results

* **all** `Breakdown.fracScaling`: `FracScalingStatement`: for every `α`, if some smooth
  divergence-free `u₀` with compact support has `FracNoBoundedSolution α u₀`, then
  `FractionalBreakdownOnSpace α`. The datum for the viscosity `ν` is `ν u₀`.
* **general lemma** `Breakdown.advectionAt_const_smul` (in `NavierStokes.Unforced.Space.Calculus`),
  `Breakdown.divergenceAt_scale` and `Breakdown.gradientAt_mul` (in `NavierStokes.Unforced.Space.Coord`): the
  advection term, the divergence and the gradient of a constant multiple.

The other 2 public declarations give smoothness of a time slice and differentiability in
time of a function that is smooth on `[0, ∞) × ℝ³`.

## Relations

`Breakdown.FracScalingStatement` and `Breakdown.FracNoBoundedSolution` are defined in
`NavierStokes.Unforced.Frac.StSpace`. The module uses `Breakdown.covariance` for the
operator of a constant multiple. The theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports`
(`Breakdown.FracInternal.SpaceAssembly.breakdownOnSpace_of_mild`).

The module uses the shared lemmas `Breakdown.contDiffOn_rescale` and
`Breakdown.hasDerivAt_rescale_time` of `NavierStokes.Unforced.Space.Calculus`.

## What stays open

Nothing: the implication is proved for every `α`. The datum without a solution for unit
viscosity is its hypothesis.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

theorem fracScaling : FracScalingStatement := by
  intro α h ν hν
  obtain ⟨u₀, hsm, hcs, hdiv, hno⟩ := h
  refine ⟨fun x => ν • u₀ x, hsm.const_smul ν, hcs.smul_left (f := fun _ => ν), ?_, ?_⟩
  · intro x
    rw [divergenceAt_scale, hdiv x, mul_zero]
  rintro ⟨u, p, hs, C, hC⟩
  apply hno
  have hν0 : ν ≠ 0 := hν.ne'
  refine ⟨fun t x => ν⁻¹ • u (t / ν) x, fun t x => (ν⁻¹) ^ 2 * p (t / ν) x, ⟨?_, ?_, ?_, ?_, ?_⟩,
    (ν⁻¹) ^ 2 * C, ?_⟩
  · exact contDiffOn_rescale hs.smooth_velocity hν ν⁻¹
  · exact contDiffOn_rescale hs.smooth_pressure hν ((ν⁻¹) ^ 2)
  · intro x
    simp [hs.initial, smul_smul, inv_mul_cancel₀ hν0]
  · intro t ht x
    have hst : 0 < t / ν := div_pos ht hν
    have hu : ContDiff ℝ ∞ (u (t / ν)) := ContDiffOn.contDiff_prodMk_right hs.smooth_velocity hst.le
    have hud : DifferentiableAt ℝ (u (t / ν)) x := (hu.differentiable (by simp)) x
    have hgt := differentiableAt_time_of_contDiffOn hs.smooth_velocity hst x
    have hu2 : ContDiff ℝ 2 (u (t / ν)) := hu.of_le (WithTop.coe_le_coe.mpr le_top)
    rw [(hasDerivAt_rescale_time hgt ν⁻¹).deriv, advectionAt_const_smul hud,
      (covariance α (u (t / ν)) hu2).2.1 ν⁻¹ x, gradientAt_mul]
    have key := congrArg (fun w : Space => (ν⁻¹) ^ 2 • w) (hs.momentum (t / ν) hst x)
    simp only [smul_add, smul_neg, smul_smul] at key
    have hc : (ν⁻¹) ^ 2 * ν = ν⁻¹ := by field_simp
    rw [hc] at key
    rw [one_smul, smul_smul, one_div, ← sq]
    convert key using 2
  · intro t ht x
    have hst : 0 < t / ν := div_pos ht hν
    rw [divergenceAt_scale, hs.incompressible (t / ν) hst x, mul_zero]
  · intro t ht
    have hst : 0 ≤ t / ν := div_nonneg ht hν.le
    have hpt : ∀ x, ENNReal.ofReal (‖ν⁻¹ • u (t / ν) x‖ ^ 2) =
        ENNReal.ofReal ((ν⁻¹) ^ 2) * ENNReal.ofReal (‖u (t / ν) x‖ ^ 2) := by
      intro x
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ENNReal.ofReal_mul (sq_nonneg _)]
    simp only [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (sq_nonneg _)]
    gcongr
    exact hC (t / ν) hst

end Breakdown
