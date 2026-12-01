/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Weak.StatementsTime

/-!
# The scaled test fields are admissible in the weak profile equations

The weak profile equations are tested with fields of the special form `(σ, y) ↦ α(σ) λ² (-Δφ)(λ y)`,
`λ = e^(-(σ - s₀)/2)`, which must be smooth, compactly supported and divergence-free.
`Breakdown.WeakProfile.scaledTestField_holds` proves this: for a smooth `α` with compact support and
a test field `φ`, `scaledTest α s₀ φ` satisfies `IsSpaceTimeTestField`.
`NavierStokes.Unforced.Weak.Main` uses it, and `Breakdown.WeakProfile.similarityIdentity_holds`
takes the proposition as a hypothesis.

## Motivation

The weak profile equations hold against smooth, compactly supported, divergence-free test
fields of time and space. The argument tests them with fields of the special form
`α(σ) λ² (-Δφ)(λ y)`, `λ = e^{-(σ-s₀)/2}`. This module checks that these fields are admissible.
It serves the step from a weak profile to an orbit, for the breakdown on `ℝ³` from a weak
profile (question `unforced`).

## The idea

The scale `λ(σ)` is smooth and positive, so the field is smooth in `(σ, y)`. Its support in `σ`
lies in the support of `α`, which is compact, and there `λ` is bounded below, so the support in
`y` is bounded. The Laplacian of a divergence-free field is divergence-free, and a dilation in
`y` multiplies the divergence by a constant.

## Main results

* **all** `Breakdown.WeakProfile.scaledTestField_holds`: for every smooth `α` with compact
  support, every `s₀` and every test field `φ`, the field
  `(σ, y) ↦ α(σ) λ(σ)² (-Δφ)(λ(σ) y)` is smooth, has compact support, and is divergence-free in
  `y` at each `σ`. This is the proposition `ScaledTestField`.

The other 3 declarations of the module are private.

## Relations

Uses the proposition `Breakdown.WeakProfile.ScaledTestField` and the definition
`Breakdown.WeakProfile.scaledTest`. Used by `NavierStokes.Unforced.Weak.Main` and
`NavierStokes.Unforced.CertTorus.TopStatements`.

## What stays open

Nothing: the statement is proved for all `α` and `φ` in the class.
-/

@[expose] public section

open MeasureTheory Set Real Metric
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.WeakProfile

open Freq

private theorem contDiff_similarityScale (s₀ : ℝ) : ContDiff ℝ ∞ (similarityScale s₀) := by
  unfold similarityScale
  fun_prop

private theorem divergenceAt_scaled {ψ : Space → Space} (hψ : ContDiff ℝ ∞ ψ) (c b : ℝ)
    (y : Space) :
    divergenceAt (fun y => c • ψ (b • y)) y = c * b * divergenceAt ψ (b • y) := by
  have hd : HasFDerivAt ψ (fderiv ℝ ψ (b • y)) (b • y) :=
    ((hψ.differentiable (by simp)) (b • y)).hasFDerivAt
  have hl : HasFDerivAt (fun y : Space => b • y) (b • ContinuousLinearMap.id ℝ Space) y :=
    (hasFDerivAt_id y).const_smul b
  have h : HasFDerivAt (fun y => c • ψ (b • y))
      (c • ((fderiv ℝ ψ (b • y)).comp (b • ContinuousLinearMap.id ℝ Space))) y :=
    (hd.comp y hl).const_smul c
  unfold divergenceAt
  rw [h.fderiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
  ring

/-- For smooth `α` with compact support and a test field `φ`, `scaledTest α s₀ φ` is smooth, has
compact support and is divergence free in `y` at each `σ`. Here `scaledTest α s₀ φ` is the field
`(σ, y) ↦ α(σ) λ(σ)² (-Δφ)(λ(σ) y)` with `λ(σ) = e^(-(σ - s₀)/2)`. This is the proposition
`ScaledTestField`, proved with no hypothesis. -/
theorem scaledTestField_holds : ScaledTestField := by
  intro α s₀ φ hα hαc hφ
  have hψ := Freq.negSsp_isTestField hφ
  refine ⟨?_, ?_, ?_⟩
  · have hβ := contDiff_similarityScale s₀
    exact ((hα.comp contDiff_fst).mul ((hβ.comp contDiff_fst).pow 2)).smul
      (hψ.1.comp ((hβ.comp contDiff_fst).smul contDiff_snd))
  · obtain ⟨r, hr⟩ := hαc.isCompact.isBounded.subset_closedBall 0
    obtain ⟨R, hR⟩ := hψ.2.1.isCompact.isBounded.subset_closedBall 0
    have hm0 : 0 < Real.exp (-(r - s₀) / 2) := Real.exp_pos _
    refine HasCompactSupport.intro ((isCompact_closedBall (0 : ℝ) r).prod
      (isCompact_closedBall (0 : Space) (R / Real.exp (-(r - s₀) / 2)))) ?_
    rintro ⟨σ, y⟩ hz
    simp only [scaledTest]
    by_cases hσ : σ ∈ closedBall (0 : ℝ) r
    · have hy : y ∉ closedBall (0 : Space) (R / Real.exp (-(r - s₀) / 2)) :=
        fun hy => hz ⟨hσ, hy⟩
      have hσr : σ ≤ r := by
        have h1 := mem_closedBall_zero_iff.mp hσ
        rw [Real.norm_eq_abs] at h1
        exact (abs_le.mp h1).2
      have hβm : Real.exp (-(r - s₀) / 2) ≤ similarityScale s₀ σ := by
        unfold similarityScale
        exact Real.exp_le_exp.mpr (by linarith)
      have h0 : negSsp φ (similarityScale s₀ σ • y) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro h
        have h1 := mem_closedBall_zero_iff.mp (hR h)
        rw [norm_smul, Real.norm_of_nonneg (scale_pos s₀ σ).le] at h1
        have h2 : R / Real.exp (-(r - s₀) / 2) < ‖y‖ := by
          rw [mem_closedBall_zero_iff, not_le] at hy
          exact hy
        have h3 : R < Real.exp (-(r - s₀) / 2) * ‖y‖ := by
          rw [div_lt_iff₀ hm0] at h2
          linarith
        nlinarith [norm_nonneg y]
      rw [h0, smul_zero]
    · have h0 : α σ = 0 := image_eq_zero_of_notMem_tsupport (fun h => hσ (hr h))
      rw [h0, zero_mul, zero_smul]
  · intro σ y
    exact (divergenceAt_scaled hψ.1 _ _ y).trans (by rw [hψ.2.2, mul_zero])
