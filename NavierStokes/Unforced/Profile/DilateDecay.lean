/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Profile.StatementsField
public import PDE.Analysis.Scalar.Inequalities.Basic

/-!
# The rescaling of a field with decay is a field with decay

A decay field is a smooth divergence-free field with `|f| ≤ C/(1 + |y|)` and `|∇f| ≤ C/(1 + |y|)²`,
and the profile in physical variables is a rescaling `√μ W(√μ ·)` of a time slice of the profile.
`Breakdown.decayFieldDilate_holds` shows that, if `DilateCalculus` holds, `dilateField μ f` is a
decay field for every `μ > 0` and every decay field `f`. `NavierStokes.Unforced.Profile.Orbit`
applies it to `Breakdown.dilateCalculus_holds` and passes the result to
`Breakdown.physicalMild_holds`.

## Motivation

The notion of a realization speaks about decay fields: smooth divergence-free fields with
`|f| ≤ C/(1 + |y|)` and `|∇f| ≤ C/(1 + |y|)²`. The profile in physical variables at time `t`
is the rescaling `√μ W(√μ ·)` of a time slice, with `μ = (1 - t)⁻¹`. The module shows that it
is again a decay field, so that the realization can be applied to it. It serves step 1 of the
chain, from a profile to an orbit (question `unforced`). The chains space, torus, weak and
cell reach the module.

## The idea

Smoothness is kept by the rescaling, and the divergence of the rescaled field is `μ` times
the divergence of `f` at the rescaled point, which is zero. For the bounds, with `λ = √μ`:
`λ C/(1 + λ|y|)` and `λ² C/(1 + λ|y|)²` are at most `C'/(1 + |y|)` and `C'/(1 + |y|)²` for a
constant `C'` that depends on `λ` and `C`, because `1 + |y| ≤ max(1, 1/λ) (1 + λ|y|)`.

## Main results

* **all** `Breakdown.decayFieldDilate_holds`: if `DilateCalculus` holds, then for every
  `μ > 0` and every decay field `f`, `dilateField μ f` is a decay field (`DecayFieldDilate`).

The other two declarations are private.

## Relations

The statement is defined in `NavierStokes.Unforced.Profile.StatementsField`, and the
hypothesis is proved in `NavierStokes.Unforced.Profile.Dilate`.
`NavierStokes.Unforced.Profile.Orbit` passes the theorem to `Breakdown.physicalMild_holds`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.Profile.Dilate` proves the hypothesis.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

/-- If `DilateCalculus` holds, then for every `μ > 0` and every decay field `f`, `dilateField μ f`
is a decay field (`DecayFieldDilate`). Here `dilateField μ f y = √μ f(√μ y)`. `DilateCalculus` says
that for smooth `f` the derivative, the Laplacian and the advection term of `dilateField μ f` at `x`
are those of `f` at `√μ x` times `(√μ)²`, `(√μ)³` and `(√μ)³`. -/
theorem decayFieldDilate_holds (hcalc : DilateCalculus) : DecayFieldDilate := by
  intro μ f hμ hf
  obtain ⟨hsm, hdiv, Cf, hC⟩ := hf
  set c := Real.sqrt μ with hcdef
  have hc : 0 < c := Real.sqrt_pos.mpr hμ
  have hCf : 0 ≤ Cf := by
    have h0 := (hC 0).1
    simp only [norm_zero, add_zero, div_one] at h0
    exact (norm_nonneg _).trans h0
  have hfd : ∀ y, fderiv ℝ (dilateField μ f) y = c ^ 2 • fderiv ℝ f (c • y) :=
    fun y => (hcalc μ f hsm y).1
  have hnorm : ∀ y : Space, ‖c • y‖ = c * ‖y‖ := fun y => by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
  refine ⟨?_, ?_, ?_⟩
  · exact (hsm.comp (contDiff_const_smul c)).const_smul c
  · intro y
    have h := hdiv (c • y)
    unfold divergenceAt at h ⊢
    simp only [hfd, FunLike.coe_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, h, mul_zero]
  · set m := max 1 c⁻¹
    refine ⟨c * Cf * m + c ^ 2 * Cf * m ^ 2, fun y => ⟨?_, ?_⟩⟩
    · have e1 : ‖dilateField μ f y‖ = c * ‖f (c • y)‖ := by
        simp only [dilateField, ← hcdef, norm_smul, Real.norm_of_nonneg hc.le]
      have b1 : ‖f (c • y)‖ ≤ Cf / (1 + c * ‖y‖) := by
        have := (hC (c • y)).1; rwa [hnorm] at this
      have b2 := div_one_add_mul_le hc (norm_nonneg y) hCf
      have hm : 0 ≤ m := le_trans zero_le_one (le_max_left _ _)
      have hpos : 0 < 1 + ‖y‖ := by positivity
      rw [e1]
      calc c * ‖f (c • y)‖ ≤ c * (Cf * m / (1 + ‖y‖)) :=
            mul_le_mul_of_nonneg_left (b1.trans b2) hc.le
        _ = c * Cf * m / (1 + ‖y‖) := by ring
        _ ≤ (c * Cf * m + c ^ 2 * Cf * m ^ 2) / (1 + ‖y‖) := by
            apply div_le_div_of_nonneg_right _ hpos.le
            have : 0 ≤ c ^ 2 * Cf * m ^ 2 := by positivity
            linarith
    · have e1 : ‖fderiv ℝ (dilateField μ f) y‖ = c ^ 2 * ‖fderiv ℝ f (c • y)‖ := by
        rw [hfd, norm_smul, Real.norm_of_nonneg (by positivity)]
      have b1 : ‖fderiv ℝ f (c • y)‖ ≤ Cf / (1 + c * ‖y‖) ^ 2 := by
        have := (hC (c • y)).2; rwa [hnorm] at this
      have b2 := div_one_add_mul_sq_le hc (norm_nonneg y) hCf
      have hm : 0 ≤ m := le_trans zero_le_one (le_max_left _ _)
      have hpos : 0 < (1 + ‖y‖) ^ 2 := by positivity
      rw [e1]
      calc c ^ 2 * ‖fderiv ℝ f (c • y)‖ ≤ c ^ 2 * (Cf * m ^ 2 / (1 + ‖y‖) ^ 2) :=
            mul_le_mul_of_nonneg_left (b1.trans b2) (by positivity)
        _ = c ^ 2 * Cf * m ^ 2 / (1 + ‖y‖) ^ 2 := by ring
        _ ≤ (c * Cf * m + c ^ 2 * Cf * m ^ 2) / (1 + ‖y‖) ^ 2 := by
            apply div_le_div_of_nonneg_right _ hpos.le
            have : 0 ≤ c * Cf * m := by positivity
            linarith

end Breakdown
