/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.Basic
import PDE.Analysis.Calculus.SpaceTime.TimeFirst

/-!
# From viscosity one to every viscosity by scaling

If `(u, p)` solves the equations with viscosity `ν` from `ν u₀`, then `ν⁻¹ u(t/ν, x)` and
`ν⁻² p(t/ν, x)` solve them with viscosity one from `u₀`, and the energy stays bounded.
`Breakdown.breakdownOnSpace_of_unit_viscosity` concludes: if some smooth, compactly supported,
divergence-free `u₀` starts no smooth solution of bounded energy with viscosity one, then
`BreakdownOnSpace` holds. `Breakdown.breakdownOnSpace_of_exports` in
`NavierStokes.Unforced.Uniqueness.Main` and `NavierStokes.Unforced.Weak.OrbitBreakdown` use it.

## Motivation

The breakdown argument is carried out for viscosity one. The statement on `ℝ³` asks for data for
every viscosity `ν > 0`. This module removes the gap by the scaling of the equations. It serves
the last step of the chain from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

If `(u, p)` solves the equations with viscosity `ν` from the data `ν u₀`, then
`ũ(t, x) = ν⁻¹ u(t/ν, x)` and `p̃(t, x) = ν⁻² p(t/ν, x)` solve the equations with viscosity one
from `u₀`: each term of the momentum equation is multiplied by `ν⁻²`. The energy of `ũ` is
`ν⁻²` times that of `u`, so it stays bounded. Hence, if `u₀` has no smooth solution of bounded
energy for viscosity one, `ν u₀` has none for viscosity `ν`. The data `ν u₀` are smooth,
compactly supported and divergence-free when `u₀` is.

## Main results

* **all** `Breakdown.breakdownOnSpace_of_unit_viscosity`: if there is a smooth, compactly
  supported, divergence-free `u₀` such that no smooth solution of bounded energy with viscosity
  one starts from `u₀`, then the breakdown statement on `ℝ³` holds, for every viscosity `ν > 0`.

## Relations

Uses the definitions of `NavierStokes.Unforced.Uniqueness.Basic` and
`NavierStokes.Unforced.Defs`. Used by `Breakdown.breakdownOnSpace_of_exports` in
`NavierStokes.Unforced.Uniqueness.Main` and by `NavierStokes.Unforced.Weak.OrbitBreakdown`.

## What stays open

The existence of data without a solution for viscosity one is the hypothesis. The library
derives it only from a profile or a weak profile.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

private lemma sumSecondPartialsAt_const_smul {v : Space → Space} {x : Space}
    (hv : ContDiff ℝ ∞ v) (c : ℝ) :
    sumSecondPartialsAt (fun y => c • v y) x = c • sumSecondPartialsAt v x := by
  have h2 : ContDiffAt ℝ 2 v x := (hv.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  simp [sumSecondPartialsAt, iteratedFDeriv_const_smul_apply' h2, Finset.smul_sum]

/-- Data with no smooth solution of bounded energy for viscosity one give breakdown on `ℝ³`. If a
smooth, compactly supported, divergence-free `u₀` has `NoBoundedSmoothSolution 1 u₀`, then
`BreakdownOnSpace` holds, with the data `ν u₀` for each viscosity `ν > 0`. The proof rescales a
solution `(u, p)` with viscosity `ν` from `ν u₀` to `ν⁻¹ u(t/ν, x)` and `ν⁻² p(t/ν, x)`, a solution
with viscosity one from `u₀` whose energy is `ν⁻²` times that of `u`. -/
theorem breakdownOnSpace_of_unit_viscosity
    (h : ∃ u₀ : Space → Space, ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      (∀ x, divergenceAt u₀ x = 0) ∧ NoBoundedSmoothSolution 1 u₀) :
    BreakdownOnSpace := by
  intro ν hν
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
    rw [(hasDerivAt_rescale_time hgt ν⁻¹).deriv, advectionAt_const_smul hud,
      sumSecondPartialsAt_const_smul hu, gradientAt_mul]
    have key := congrArg (fun w : Space => (ν⁻¹) ^ 2 • w) (hs.momentum (t / ν) hst x)
    simp only [smul_add, smul_sub, smul_smul] at key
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
