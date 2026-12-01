/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Profile.StatementsPhysical

/-!
# A profile in physical variables solves the Navier–Stokes equations for `t < 1`

The profile in physical variables, `u(t, x) = (1 - t)^(-1/2) W(s₀ - log(1 - t), x/√(1 - t))` with
the pressure `p(t, x) = (1 - t)⁻¹ q(s₀ - log(1 - t), x/√(1 - t))`, solves the momentum equation
`∂ₜu = Δu - (u·∇)u - ∇p` for `t < 1`. This is `PhysicalMomentum`, and
`Breakdown.physicalMomentum_holds` proves it from `PhysicalTimeDeriv`, `DilateCalculus` and
`GradientScale`. `Breakdown.physicalMild_unconditional` in `NavierStokes.Unforced.Profile.Orbit`
passes it to `Breakdown.physicalPairingDeriv_holds`.

## Motivation

A profile solves the equations in self-similar variables. Is the field
`u(t, x) = (1 - t)^(-1/2) W(s₀ - log(1 - t), x/√(1 - t))`, with the pressure
`p(t, x) = (1 - t)⁻¹ q(s₀ - log(1 - t), x/√(1 - t))`, a classical solution of the
Navier–Stokes equations with unit viscosity before the time one? The module proves the
momentum equation. It serves step 1 of the chain, from a profile to an orbit
(question `unforced`). The chains space, torus, weak and cell reach the module.

## The idea

With `λ = (1 - t)^(-1/2)`, `s = s₀ - log(1 - t)` and `y = λx`, the time derivative of `u` is
`λ³ (∂ₛW + ½ W + ½ (y·∇)W)(s, y)`. The profile equation says that this bracket equals
`ΔW - (W·∇)W - ∇q` at `(s, y)`. The rules for rescaled fields give
`Δu = λ³ ΔW`, `(u·∇)u = λ³ (W·∇)W` and `∇p = λ³ ∇q` at the same point. So
`∂ₜu = Δu - (u·∇)u - ∇p`.

## Main results

* **all** `Breakdown.physicalMomentum_holds`: if `PhysicalTimeDeriv`, `DilateCalculus` and
  `GradientScale` hold, then for every similarity profile `(W, q)`, every `s₀`, every `t < 1`
  and every `x`, the function `τ ↦ physicalField W s₀ τ x` has at `t` the derivative
  `Δu(x) - (u·∇)u(x) - ∇p(x)`, with `u = physicalField W s₀ t` and
  `p = physicalPressure q s₀ t` (`PhysicalMomentum`).

The other declaration is private.

## Relations

The statements are defined in `NavierStokes.Unforced.Profile.StatementsPhysical` and
`NavierStokes.Unforced.Profile.StatementsField`. The hypotheses are proved in
`NavierStokes.Unforced.Profile.TimeDeriv` and `NavierStokes.Unforced.Profile.Dilate`.
`NavierStokes.Unforced.Profile.Orbit` passes the theorem to
`Breakdown.physicalPairingDeriv_holds`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.Profile.Orbit` supplies the hypotheses. The
statement is for a given similarity profile and for times before one; nothing is said at
`t = 1`.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

private lemma gradientAt_const_mul_of_contDiff (c : ℝ) (g : Space → ℝ) (hg : ContDiff ℝ ∞ g) (x : Space) :
    gradientAt (fun y => c * g y) x = c • gradientAt g x := by
  have hd : DifferentiableAt ℝ g x := (hg.differentiable (by simp)) x
  unfold gradientAt
  rw [fderiv_const_mul hd c, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_apply, smul_eq_mul, mul_smul]

/-- A profile in physical variables satisfies `∂ₜu = Δu - (u·∇)u - ∇p` at every `x` and every
`t < 1`. Here `u = physicalField W s₀ t` and `p = physicalPressure q s₀ t` for a similarity profile
`(W, q)`, and the hypotheses are `PhysicalTimeDeriv`, `DilateCalculus` and `GradientScale`. The
proof writes the time derivative as `λ³ (∂ₛW + ½ W + ½ (y·∇)W)` with `λ = physicalScale t`, replaces
the bracket by `ΔW - (W·∇)W - ∇q` with the profile equation, and matches the three terms with `Δu`,
`(u·∇)u` and `∇p` by the rules for rescaled fields. -/
theorem physicalMomentum_holds (htime : PhysicalTimeDeriv) (hcalc : DilateCalculus)
    (hgrad : GradientScale) : PhysicalMomentum := by
  intro W q C h s₀ t ht x
  refine (htime W h.smooth s₀ t ht x).congr_deriv ?_
  have hres := h.residual (physicalTime s₀ t) (physicalScale t • x)
  unfold SimilarityResidual at hres
  have hsim : deriv (fun σ => W σ (physicalScale t • x)) (physicalTime s₀ t)
        + (1 / 2 : ℝ) • W (physicalTime s₀ t) (physicalScale t • x)
        + (1 / 2 : ℝ) • fderiv ℝ (W (physicalTime s₀ t)) (physicalScale t • x)
            (physicalScale t • x)
      = sumSecondPartialsAt (W (physicalTime s₀ t)) (physicalScale t • x)
        - advectionAt (W (physicalTime s₀ t)) (physicalScale t • x)
        - gradientAt (q (physicalTime s₀ t)) (physicalScale t • x) := by
    rw [← sub_eq_zero, ← hres]
    abel
  rw [hsim]
  have hWs : ContDiff ℝ ∞ (W (physicalTime s₀ t)) :=
    h.smooth.comp (contDiff_prodMk_right (physicalTime s₀ t))
  have hqs : ContDiff ℝ ∞ (q (physicalTime s₀ t)) :=
    h.smooth_pressure.comp (contDiff_prodMk_right (physicalTime s₀ t))
  obtain ⟨-, hssp, hadv⟩ := hcalc ((1 - t)⁻¹) (W (physicalTime s₀ t)) hWs x
  have hpres : physicalPressure q s₀ t =
      fun y => physicalScale t ^ 2 * (fun z => q (physicalTime s₀ t) (physicalScale t • z)) y := by
    funext y
    have hnn : (0 : ℝ) ≤ (1 - t)⁻¹ := inv_nonneg.mpr (by linarith)
    simp only [physicalPressure, physicalScale, Real.sq_sqrt hnn]
  have hqc : ContDiff ℝ ∞ (fun z => q (physicalTime s₀ t) (physicalScale t • z)) :=
    hqs.comp (contDiff_const_smul (physicalScale t))
  have hfield : physicalField W s₀ t = dilateField ((1 - t)⁻¹) (W (physicalTime s₀ t)) := rfl
  rw [hfield, hssp, hadv, hpres, gradientAt_const_mul_of_contDiff _ _ hqc x,
    hgrad (physicalScale t) (q (physicalTime s₀ t)) hqs x]
  change physicalScale t ^ 3 • _ = physicalScale t ^ 3 • _ - physicalScale t ^ 3 • _ - _
  rw [smul_smul, smul_sub, smul_sub]
  congr 2

end Breakdown
