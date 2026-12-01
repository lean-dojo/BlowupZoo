/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Selfsimilar.ForwardMildRegularity

/-!
# Parabolic smoothing of ancient mild solutions in similarity variables

## Motivation

PDEAtlas's `forwardMild_memSobolev_succ` gains one Sobolev order for a forward mild solution on
a compact interval `[σ, τ]`, at times after `σ`. A path on the half line `τ ≤ 0` that solves
the mild equation from every starting time `σ ≤ 0` has no first time. Does it gain the order at
every time, with one path of the higher order that solves the equation of the higher order?

## The idea

Yes. Apply the theorem of the compact interval on `[σ, 0]` for every `σ`. This gives a path of
the higher order on `(σ, 0]`. Two such paths agree where both are defined, because both lower
to the given path and lowering the order is injective. So the paths glue to one path on
`τ ≤ 0`: at the time `t` take the path that starts at `t - 1`. It is continuous, and it solves
the equation of the higher order from every starting time.

The equation is the quasilinear one: the operator family at the time `s` is frozen at the
solution, `A₀ s (lower (U s))` at the lower order and `A s (U s)` at the higher order. The
conclusion has the family of the higher order frozen at the lowering of the new path, so the
theorem iterates.

## Main results

* `ancientMild_memSobolev_succ` (**all** orders `k`, all forcings `f` continuous in vector
  `Hᵏ⁺¹` on `τ ≤ 0`, all operator families `A₀`, `A` that are compatible with lowering the
  order and continuous along the path): a path in vector `Hᵏ⁺¹`, continuous on `τ ≤ 0`, that
  solves the mild equation from every `σ ≤ 0`, is the lowering of a path in vector `Hᵏ⁺²` with
  the same two properties one order higher.

## Relations

Uses `forwardMild_memSobolev_succ` and `vectorLower_injective`. The two steps of the bootstrap
of the correction of Hou, Wang and Yang are cases:
`NavierStokes.Nonuniqueness.UnstableProfile.Localization.IsCorrectionLift.succ` (every
localization of the far field) and `NavierStokes.Nonuniqueness.IsForwardLift.succ` (the
explicit cutoff of PDEAtlas at every radius). The proof is the one of PDEAtlas's
`NavierStokes.Nonuniqueness.IsCorrectionLift.succ`, which is a third case.

## What stays open

No bound of the new path as `τ → -∞` is proved. The bound `C (t - σ)^(-1/2)` of the compact
interval is not uniform in `σ` here, because the bounds of the operator families are taken on
`[σ, 0]`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace IncompressibleFlow
open HeatEquation.WholeSpace PDE.Analysis.Evolution
open scoped ENNReal NNReal Sobolev

namespace NavierStokes.Selfsimilar

set_option linter.missingDocs true

variable {k : ℕ}

/-- **Parabolic smoothing on the half line `τ ≤ 0`.** Let `U` be a path in vector `Hᵏ⁺¹(ℝ³)`,
continuous on `τ ≤ 0`, that solves for all `σ ≤ τ ≤ 0`

`U τ = S₀(τ - σ) U σ + ∫ σ..τ, Π S₀(τ - s) (lower (f s) + A₀ s (lower (U s)) (U s)) ds`,

with a forcing `f` continuous in `Hᵏ⁺¹` and operator families `A₀ s w : Hᵏ⁺¹ → Hᵏ` and
`A s w : Hᵏ⁺² → Hᵏ⁺¹`, frozen at coefficients `w` in `Hᵏ` and in `Hᵏ⁺¹`, that agree after
forgetting the top order and are continuous in the operator norm along `U`. Then there is a path
`W` in vector `Hᵏ⁺²`, continuous on `τ ≤ 0`, whose lowering is `U`, and it solves the same
equation one order higher, with `A s (lower (W s))`, from every `σ ≤ 0`.

Proof: `forwardMild_memSobolev_succ` on each interval `[σ, 0]` gives a path on `(σ, 0]`. The
paths of different `σ` agree, because lowering the order is injective. -/
theorem ancientMild_memSobolev_succ
    {A₀ : ℝ → VectorH 3 k → VectorH 3 (k + 1) →L[ℝ] VectorH 3 k}
    {A : ℝ → VectorH 3 (k + 1) → VectorH 3 (k + 2) →L[ℝ] VectorH 3 (k + 1)}
    {f U : ℝ → VectorH 3 (k + 1)}
    (hlow : ∀ s ≤ 0, ∀ w v,
      vectorLower 3 k (A s w v) = A₀ s (vectorLower 3 k w) (vectorLower 3 (k + 1) v))
    (hf : ContinuousOn f (Iic 0)) (hU : ContinuousOn U (Iic 0))
    (hA₀ : ContinuousOn (fun s ↦ A₀ s (vectorLower 3 k (U s))) (Iic 0))
    (hA : ContinuousOn (fun s ↦ A s (U s)) (Iic 0))
    (hUeq : ∀ σ τ, σ ≤ τ → τ ≤ 0 →
      U τ = vectorSelfsimilarHeat 3 (k + 1) (τ - σ).toNNReal (U σ) +
        ∫ s in σ..τ, projectedSelfsimilarHeatGainKernel 3 k (τ - s)
          (vectorLower 3 k (f s) + A₀ s (vectorLower 3 k (U s)) (U s))) :
    ∃ W : ℝ → VectorH 3 (k + 2), ContinuousOn W (Iic 0) ∧
      (∀ τ ≤ 0, vectorLower 3 (k + 1) (W τ) = U τ) ∧
      ∀ σ τ, σ ≤ τ → τ ≤ 0 →
        W τ = vectorSelfsimilarHeat 3 (k + 2) (τ - σ).toNNReal (W σ) +
          ∫ s in σ..τ, projectedSelfsimilarHeatGainKernel 3 (k + 1) (τ - s)
            (f s + A s (vectorLower 3 (k + 1) (W s)) (W s)) := by
  have hex : ∀ σ : ℝ, ∃ Wσ : ℝ → VectorH 3 (k + 2), ContinuousOn Wσ (Ioc σ 0) ∧
      (∀ t ∈ Ioc σ 0, vectorLower 3 (k + 1) (Wσ t) = U t) ∧
      ∀ σ' ∈ Ioc σ 0, ∀ t ∈ Icc σ' 0,
        Wσ t = vectorSelfsimilarHeat 3 (k + 2) (t - σ').toNNReal (Wσ σ') +
          ∫ r in σ'..t, projectedSelfsimilarHeatGainKernel 3 (k + 1) (t - r)
            (f r + A r (U r) (Wσ r)) := by
    intro σ
    have hsub : Icc σ 0 ⊆ Iic (0 : ℝ) := fun t ht ↦ ht.2
    have hA₀' := hA₀.mono hsub
    have hA' := hA.mono hsub
    obtain ⟨a₀, ha₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hA₀'
    obtain ⟨a₁, ha₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hA'
    obtain ⟨Wσ, hWc, -, hWlow, -, hWeq⟩ := forwardMild_memSobolev_succ (k := k) (σ := σ)
      (τ := 0) (a := max a₀ a₁)
      (A₀ := fun r ↦ A₀ r (vectorLower 3 k (U r))) (A := fun r ↦ A r (U r)) (f := f) (U := U)
      ((hA₀'.comp continuousOn_fst fun _ ↦ And.left).clm_apply continuousOn_snd)
      (fun r hr ↦ (ha₀ r hr).trans (le_max_left _ _))
      ((hA'.comp continuousOn_fst fun _ ↦ And.left).clm_apply continuousOn_snd)
      (fun r hr ↦ (ha₁ r hr).trans (le_max_right _ _))
      (fun r hr v ↦ hlow r hr.2 (U r) v) (hf.mono hsub) (hU.mono hsub)
      (fun t ht ↦ hUeq σ t ht.1.le ht.2)
    exact ⟨Wσ, hWc, hWlow, hWeq⟩
  choose Wσ hWc hWlow hWeq using hex
  -- Lifts from different starting times agree.
  have hagree : ∀ σ t, t ∈ Ioc σ 0 → Wσ σ t = Wσ (t - 1) t := fun σ t ht ↦
    vectorLower_injective 3 (k + 1) ((hWlow σ t ht).trans
      (hWlow (t - 1) t ⟨by linarith, ht.2⟩).symm)
  refine ⟨fun t ↦ Wσ (t - 1) t, fun t₀ ht₀ ↦ ?_, fun τ hτ ↦ hWlow (τ - 1) τ ⟨by linarith, hτ⟩,
    fun σ τ hστ hτ ↦ ?_⟩
  · have hnhds : Ioc (t₀ - 1) 0 ∈ 𝓝[Iic 0] t₀ :=
      mem_nhdsWithin.mpr ⟨Ioi (t₀ - 1), isOpen_Ioi, by simp, fun t ht ↦ ⟨ht.1, ht.2⟩⟩
    have h₁ : ContinuousWithinAt (Wσ (t₀ - 1)) (Ioc (t₀ - 1) 0) t₀ :=
      hWc (t₀ - 1) t₀ ⟨by linarith, ht₀⟩
    exact (h₁.congr (fun t ht ↦ (hagree _ t ht).symm) rfl).mono_of_mem_nhdsWithin hnhds
  · have hσ : σ ∈ Ioc (σ - 1) 0 := ⟨by linarith, hστ.trans hτ⟩
    have h := hWeq (σ - 1) σ hσ τ ⟨hστ, hτ⟩
    rw [hagree (σ - 1) τ ⟨by linarith, hτ⟩] at h
    beta_reduce
    refine h.trans (congrArg₂ (· + ·) rfl (intervalIntegral.integral_congr fun r hr ↦ ?_))
    rw [uIcc_of_le hστ] at hr
    have hr' : r ∈ Ioc (σ - 1) 0 := ⟨by linarith [hr.1], hr.2.trans hτ⟩
    beta_reduce
    rw [hagree (σ - 1) r hr', hWlow (r - 1) r ⟨by linarith, hr'.2⟩]

end NavierStokes.Selfsimilar
