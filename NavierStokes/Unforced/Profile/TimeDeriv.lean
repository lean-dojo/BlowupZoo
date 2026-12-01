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
# The time derivative of a profile in physical variables

The field `u(t, x) = λ W(s, λx)`, with `λ = (1 - t)^(-1/2)` and `s = s₀ - log(1 - t)`, has the time
derivative `λ³ (∂ₛW + ½ W + ½ (y·∇)W)(s, λx)`. `Breakdown.physicalTimeDeriv_holds` proves it for
every `W` that is smooth in `(s, y)` and every `t < 1`, which explains the terms `½ W + ½ (y·∇)W` of
the self-similar equations. The proof is the chain rule, with `dλ/dt = λ³/2` and `ds/dt = λ²`.
`NavierStokes.Unforced.Profile.Orbit` passes it to `Breakdown.physicalDifference_holds`,
`Breakdown.physicalMomentum_holds` and `Breakdown.physicalPairingDeriv_holds`.

## Motivation

To check that `u(t, x) = λ W(s, λx)`, with `λ = (1 - t)^(-1/2)` and `s = s₀ - log(1 - t)`,
solves the Navier–Stokes equations, one first needs its time derivative in terms of the
profile. The module computes it. The result explains the terms `½ W + ½ (y·∇)W` of the
self-similar equations. It serves step 1 of the chain, from a profile to an orbit
(question `unforced`). The chains space, torus, weak and cell reach the module.

## The idea

This is the chain rule. For `t < 1`, `dλ/dt = λ³/2` and `ds/dt = λ²`. So
`∂ₜ(λ W(s, λx)) = (λ³/2) W + λ (λ² ∂ₛW + (λ³/2) (x·∇)W)`, and with `y = λx` this is
`λ³ (∂ₛW + ½ W + ½ (y·∇)W)(s, y)`. Only the smoothness of `W` in `(s, y)` is used.

## Main results

* **all** `Breakdown.physicalTimeDeriv_holds`: for every `W` that is smooth in `(s, y)`, every
  `s₀`, every `t < 1` and every `x`, the function `τ ↦ physicalField W s₀ τ x` has at `t` the
  derivative `λ³ (∂ₛW(s, y) + ½ W(s, y) + ½ ∇W(s, y) y)` with `λ = physicalScale t`,
  `s = physicalTime s₀ t` and `y = λx` (`PhysicalTimeDeriv`).

The other two declarations are private.

## Relations

The statement is defined in `NavierStokes.Unforced.Profile.StatementsPhysical`.
`NavierStokes.Unforced.Profile.Orbit` passes the theorem to
`Breakdown.physicalDifference_holds`, `Breakdown.physicalMomentum_holds` and
`Breakdown.physicalPairingDeriv_holds`.

## What stays open

Nothing: the formula is proved for every smooth `W` as stated, for times before one.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

private lemma hasDerivAt_physicalScale {t : ℝ} (ht : t < 1) :
    HasDerivAt physicalScale (physicalScale t ^ 3 / 2) t := by
  have h1 : (1 - t) ≠ 0 := by linarith
  have hc : HasDerivAt (fun τ : ℝ => 1 - τ) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hi : HasDerivAt (fun τ : ℝ => (1 - τ)⁻¹) (-(-1) / (1 - t) ^ 2) t := hc.fun_inv h1
  have hpos : (1 - t)⁻¹ ≠ 0 := inv_ne_zero h1
  have hs := hi.sqrt hpos
  refine hs.congr_deriv ?_
  have hp : 0 < 1 - t := by linarith
  have ha : physicalScale t ^ 2 = (1 - t)⁻¹ := by
    unfold physicalScale
    exact Real.sq_sqrt (inv_nonneg.mpr hp.le)
  have hne : physicalScale t ≠ 0 := by
    unfold physicalScale
    exact (Real.sqrt_pos.mpr (inv_pos.mpr hp)).ne'
  change -(-1) / (1 - t) ^ 2 / (2 * physicalScale t) = physicalScale t ^ 3 / 2
  field_simp
  have : (1 - t) = (physicalScale t ^ 2)⁻¹ := by rw [ha, inv_inv]
  rw [this]
  field_simp

private lemma hasDerivAt_physicalTime (s₀ : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (physicalTime s₀) (physicalScale t ^ 2) t := by
  have h1 : (1 - t) ≠ 0 := by linarith
  have hc : HasDerivAt (fun τ : ℝ => 1 - τ) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hl := (hc.log h1).const_sub s₀
  refine hl.congr_deriv ?_
  have hp : 0 < 1 - t := by linarith
  have ha : physicalScale t ^ 2 = (1 - t)⁻¹ := by
    unfold physicalScale
    exact Real.sq_sqrt (inv_nonneg.mpr hp.le)
  rw [ha]
  field_simp

/-- For `t < 1`, `τ ↦ physicalField W s₀ τ x` has at `t` the derivative
`λ³ (∂ₛW(s, y) + ½ W(s, y) + ½ ∇W(s, y) y)`. Here `W` is smooth in `(s, y)`, `λ = physicalScale t`,
`s = physicalTime s₀ t` and `y = λ x`. This is the proposition `PhysicalTimeDeriv`, proved with no
hypothesis. -/
theorem physicalTimeDeriv_holds : PhysicalTimeDeriv := by
  intro W hW s₀ t ht x
  set Φ : ℝ × Space → Space := fun z => W z.1 z.2 with hΦdef
  have hdiff : Differentiable ℝ Φ := hW.differentiable (by simp)
  set a := physicalScale t with hadef
  set σ := physicalTime s₀ t with hσdef
  set y := a • x with hydef
  set D := fderiv ℝ Φ (σ, y) with hDdef
  have hD : HasFDerivAt Φ D (σ, y) := (hdiff (σ, y)).hasFDerivAt
  have hD1 : D (1, 0) = deriv (fun s => W s y) σ := by
    have hg : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : Space)) σ :=
      (hasDerivAt_id σ).prodMk (hasDerivAt_const σ y)
    have := hD.comp_hasDerivAt σ hg
    exact this.deriv.symm
  have hD2 : ∀ h : Space, D (0, h) = fderiv ℝ (W σ) y h := by
    intro h
    have := hD.comp y (hasFDerivAt_prodMk_right σ y)
    have e := this.fderiv
    have e2 : fderiv ℝ (W σ) y = D.comp (ContinuousLinearMap.inr ℝ ℝ Space) := e
    rw [e2]
    rfl
  have hpath : HasDerivAt (fun τ => (physicalTime s₀ τ, physicalScale τ • x))
      (a ^ 2, (a ^ 3 / 2) • x) t :=
    (hasDerivAt_physicalTime s₀ ht).prodMk ((hasDerivAt_physicalScale ht).smul_const x)
  have hcomp := hD.comp_hasDerivAt t hpath
  have hprod := (hasDerivAt_physicalScale ht).smul hcomp
  have hfun : (fun τ => physicalField W s₀ τ x) =
      (physicalScale • (Φ ∘ fun τ => (physicalTime s₀ τ, physicalScale τ • x))) := by
    funext τ
    rfl
  rw [hfun]
  refine hprod.congr_deriv ?_
  have hsplit : ((a ^ 2, (a ^ 3 / 2) • x) : ℝ × Space) = a ^ 2 • ((1 : ℝ), (0 : Space)) + ((0 : ℝ), (a ^ 3 / 2) • x) := by
    ext <;> simp
  have hW0 : (Φ ∘ fun τ => (physicalTime s₀ τ, physicalScale τ • x)) t = W σ y := rfl
  rw [hW0, hsplit, map_add, map_smul, hD1, hD2, map_smul, hydef, map_smul]
  module
