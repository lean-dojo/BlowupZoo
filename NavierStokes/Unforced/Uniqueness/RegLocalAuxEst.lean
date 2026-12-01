/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegLocalAuxEstPart1
public import NavierStokes.Unforced.Uniqueness.RegLocalAuxEstPart2
public import NavierStokes.Unforced.Uniqueness.RegLocalAuxEstPart3
public import NavierStokes.Unforced.Uniqueness.RegLocalAuxEstPart4
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.ENNReal.Basic

/-!
# The Picard map maps a ball to itself and is a contraction on a short interval

We bound the Picard map `Φ` with a measurable initial symbol `F₀` on an interval `[a, a + δ]`,
`0 < δ ≤ 1`, for `m ≥ 3` and curves that are continuous in `Hᵐ` with `‖G(t)‖²_{Hᵐ} ≤ B` there.
`Breakdown.SmoothFlow.varConstMap_bound` gives `‖Φ(G)(t)‖²_{Hᵐ} ≤ 2 ‖F₀‖²_{Hᵐ} + C δ B²`, with `C`
depending on `m` only. `Breakdown.SmoothFlow.varConstMap_contract` gives `‖Φ(G)(t) - Φ(H)(t)‖²_{Hᵐ}
≤ C δ B sup_s ‖G(s) - H(s)‖²_{Hᵐ}` when `‖F₀‖_{Hᵐ}` is finite.
`Breakdown.SmoothFlow.exists_varConst_fixedPoint` in
`NavierStokes.Unforced.Uniqueness.RegLocalAuxFix` uses both to iterate `Φ` on a ball.

## Motivation

The fixed point argument for local existence needs two estimates of the Picard map: a bound of its
values and a bound of the difference of two values. This module proves both, with a factor `δ`,
the length of the interval. It serves the local existence of the regularity step of the chain from
a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

The Picard map of `G` is the heat part of `F₀` plus the integral of the nonlinear term against
the heat factor. The heat factor is at most one, so the heat part has norm at most `‖F₀‖_{Hᵐ}`.
The integral gains one derivative with a factor `2 (t - a)`, and the nonlinear term satisfies
`‖N(f)‖²_{H^{m-1}} ≤ C ‖f‖⁴_{Hᵐ}` and
`‖N(f) - N(g)‖²_{H^{m-1}} ≤ C (‖f‖²_{Hᵐ} + ‖g‖²_{Hᵐ}) ‖f - g‖²_{Hᵐ}`. On an interval of length
`δ ≤ 1` this gives the two estimates.

## Main results

Both statements are for `m ≥ 3`, with a constant `C > 0` that depends on `m` only, for
`0 < δ ≤ 1`, a measurable symbol `F₀`, and curves that are continuous in `Hᵐ` on `[a, a + δ]`
with squared `Hᵐ` norm at most `B` there. `Φ` is the Picard map with initial symbol `F₀`.

* **all** `Breakdown.SmoothFlow.varConstMap_bound`:
  `‖Φ(G)(t)‖²_{Hᵐ} ≤ 2 ‖F₀‖²_{Hᵐ} + C δ B²` for `t` in `[a, a + δ]`.
* **all** `Breakdown.SmoothFlow.varConstMap_contract`: if moreover `‖F₀‖_{Hᵐ}` is finite,
  `‖Φ(G)(t) - Φ(H)(t)‖²_{Hᵐ} ≤ C δ B sup_s ‖G(s) - H(s)‖²_{Hᵐ}` for `t` in `[a, a + δ]`.

## Relations

Uses `Breakdown.SmoothFlow.hsNormSq_heatIntegral_le`,
`Breakdown.SmoothFlow.exists_measurable_nonlin_curve`,
`Breakdown.SmoothFlow.hsNormSq_nonlinSymbol_le`, `Breakdown.SmoothFlow.hsNormSq_nonlinSymbol_sub_le`
and `Breakdown.SmoothFlow.continuousOn_nonlinSymbol_curve` of the four modules
`RegLocalAuxEstPart1` to `RegLocalAuxEstPart4`. Used by
`Breakdown.SmoothFlow.exists_varConst_fixedPoint` in
`NavierStokes.Unforced.Uniqueness.RegLocalAuxFix`.

## What stays open

Nothing: the estimates are proved for all curves in the class. The statements give the
existence of the constants, not their values.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

private theorem hsNormSq_heat_smul_le (m : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (f : Space → Coef) :
    hsNormSq m (fun ξ => ((heatSymbol τ ξ : ℝ) : ℂ) • f ξ) ≤ hsNormSq m f := by
  unfold hsNormSq
  refine lintegral_mono fun ξ => mul_le_mul_right ?_ _
  have h1 : ‖(((heatSymbol τ ξ : ℝ) : ℂ))‖ₑ ≤ 1 := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    simp only [heatSymbol]
    rw [abs_of_pos (Real.exp_pos _)]
    refine ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))
    have := Real.pi_pos
    positivity
  rw [eNorm_smul]
  calc (‖(((heatSymbol τ ξ : ℝ) : ℂ))‖ₑ * ‖f ξ‖ₑ) ^ 2 ≤ (1 * ‖f ξ‖ₑ) ^ 2 := by gcongr
    _ = ‖f ξ‖ₑ ^ 2 := by rw [one_mul]

/-- The Picard map `Φ = varConstMap a F₀` satisfies `‖Φ(G)(t)‖²_{Hᵐ} ≤ 2 ‖F₀‖²_{Hᵐ} + C δ B²` for
`t` in `[a, a + δ]`. Here `m ≥ 3`, `0 < δ ≤ 1`, `F₀` is measurable and `G` is a curve that is
continuous in `Hᵐ` on `[a, a + δ]` with `‖G(t)‖²_{Hᵐ} ≤ B` there. The constant `C > 0` depends on
`m` only. -/
theorem varConstMap_bound (m : ℕ) (hm : 3 ≤ m) : ∃ C : ℝ, 0 < C ∧
    ∀ (a δ B : ℝ) (F₀ : Space → Coef) (G : ℝ → Space → Coef), 0 < δ → δ ≤ 1 →
      AEStronglyMeasurable F₀ volume → IsHsCurve m G a (a + δ) →
      (∀ t ∈ Icc a (a + δ), hsNormSq m (G t) ≤ ENNReal.ofReal B) →
      ∀ t ∈ Icc a (a + δ),
        hsNormSq m (varConstMap a F₀ G t) ≤ 2 * hsNormSq m F₀ + ENNReal.ofReal (C * δ * B ^ 2) := by
  obtain ⟨C₁, hC₁, hN⟩ := hsNormSq_nonlinSymbol_le m hm
  refine ⟨4 * C₁, by positivity, ?_⟩
  intro a δ B F₀ G hδ hδ1 hF₀ hG hB t ht
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hab : a ≤ a + δ := by linarith
  obtain ⟨u, hu, hueq⟩ := exists_measurable_nonlin_curve hab (fun s hs => (hG.1 s hs).1)
    (continuousOn_nonlinSymbol_curve (by omega) hG)
  have hsub : ∀ s ∈ Icc a t, s ∈ Icc a (a + δ) := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hsplit : varConstMap a F₀ G t = (fun ξ => ((heatSymbol (t - a) ξ : ℝ) : ℂ) • F₀ ξ) +
      fun ξ => ∫ s in a..t, ((heatSymbol (t - s) ξ : ℝ) : ℂ) • u s ξ := by
    funext ξ
    simp only [varConstMap, Pi.add_apply]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    simp only [hueq s (hsub s hs)]
  have hmeas0 : AEStronglyMeasurable (fun ξ => ((heatSymbol (t - a) ξ : ℝ) : ℂ) • F₀ ξ) volume := by
    have hc0 : Continuous fun ξ : Space => ((heatSymbol (t - a) ξ : ℝ) : ℂ) := by
      unfold heatSymbol
      fun_prop
    exact hc0.aestronglyMeasurable.smul hF₀
  have hK : ∀ s ∈ Ioc a t, hsNormSq n (u s) ≤ ENNReal.ofReal C₁ * ENNReal.ofReal (B ^ 2) := by
    intro s hs
    have hs' := hsub s (Ioc_subset_Icc_self hs)
    rw [hueq s hs']
    have := hN (G s) (hG.1 s hs').1
    simp only [Nat.add_sub_cancel] at this
    refine this.trans (mul_le_mul_right ?_ _)
    exact (pow_le_pow_left₀ zero_le (hB s hs') 2).trans (sq_ofReal_le_ofReal_sq B)
  have hta : 0 ≤ t - a := by linarith [ht.1]
  have hbase := hsNormSq_heatIntegral_le n ht.1 (by linarith [ht.2]) u hu _ hK
  rw [hsplit]
  refine (hsNormSq_add_le_left _ hmeas0).trans (add_le_add
    (mul_le_mul_right (hsNormSq_heat_smul_le _ hta F₀) 2) ?_)
  refine (mul_le_mul_right hbase 2).trans ?_
  rw [← ENNReal.ofReal_mul hC₁.le, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_nonneg hC₁.le (sq_nonneg B)
  nlinarith [ht.2]

/-- The Picard map `Φ = varConstMap a F₀` satisfies `‖Φ(G)(t) - Φ(H)(t)‖²_{Hᵐ} ≤ C δ B sup_s ‖G(s) -
H(s)‖²_{Hᵐ}` for `t` in `[a, a + δ]`. Here `m ≥ 3`, `0 < δ ≤ 1`, `F₀` is measurable with `‖F₀‖_{Hᵐ}`
finite, and `G`, `H` are curves that are continuous in `Hᵐ` on `[a, a + δ]` with squared `Hᵐ` norm
at most `B` there. The constant `C > 0` depends on `m` only, and the supremum is over `s` in
`[a, a + δ]`. -/
theorem varConstMap_contract (m : ℕ) (hm : 3 ≤ m) : ∃ C : ℝ, 0 < C ∧
    ∀ (a δ B : ℝ) (F₀ : Space → Coef) (G H : ℝ → Space → Coef), 0 < δ → δ ≤ 1 →
      AEStronglyMeasurable F₀ volume → hsNormSq m F₀ < ⊤ →
      IsHsCurve m G a (a + δ) → IsHsCurve m H a (a + δ) →
      (∀ t ∈ Icc a (a + δ), hsNormSq m (G t) ≤ ENNReal.ofReal B) →
      (∀ t ∈ Icc a (a + δ), hsNormSq m (H t) ≤ ENNReal.ofReal B) →
      ∀ t ∈ Icc a (a + δ),
        hsNormSq m (varConstMap a F₀ G t - varConstMap a F₀ H t) ≤
          ENNReal.ofReal (C * δ * B) * ⨆ s ∈ Icc a (a + δ), hsNormSq m (G s - H s) := by
  obtain ⟨C₃, hC₃, hD⟩ := hsNormSq_nonlinSymbol_sub_le m hm
  refine ⟨4 * C₃, by positivity, ?_⟩
  intro a δ B F₀ G H hδ hδ1 hF₀ hF₀m hG hH hBG hBH t ht
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hab : a ≤ a + δ := by linarith
  have hcG := continuousOn_nonlinSymbol_curve (by omega) hG
  have hcH := continuousOn_nonlinSymbol_curve (by omega) hH
  obtain ⟨u, hu, hueq⟩ := exists_measurable_nonlin_curve hab (fun s hs => (hG.1 s hs).1) hcG
  obtain ⟨v, hv, hveq⟩ := exists_measurable_nonlin_curve hab (fun s hs => (hH.1 s hs).1) hcH
  have hsub : ∀ s ∈ Icc a t, s ∈ Icc a (a + δ) := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hint : ∀ K : ℝ → Space → Coef,
      (∀ ξ, ContinuousOn (fun s => nonlinSymbol (K s) ξ) (Icc a (a + δ))) → ∀ ξ,
      IntervalIntegrable (fun s => ((heatSymbol (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (K s) ξ)
        volume a t := by
    intro K hK ξ
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.1]
    exact ContinuousOn.smul (f := fun s => ((heatSymbol (t - s) ξ : ℝ) : ℂ))
      (g := fun s => nonlinSymbol (K s) ξ) (continuous_heat_coe t ξ).continuousOn
      ((hK ξ).mono fun s hs => hsub s hs)
  have hdiff : varConstMap a F₀ G t - varConstMap a F₀ H t =
      fun ξ => ∫ s in a..t, ((heatSymbol (t - s) ξ : ℝ) : ℂ) • (u s ξ - v s ξ) := by
    funext ξ
    simp only [Pi.sub_apply, varConstMap, add_sub_add_left_eq_sub]
    rw [← intervalIntegral.integral_sub (hint G hcG ξ) (hint H hcH ξ)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    simp only [hueq s (hsub s hs), hveq s (hsub s hs), smul_sub]
  have hK : ∀ s ∈ Ioc a t, hsNormSq n (fun ξ => u s ξ - v s ξ) ≤
      ENNReal.ofReal C₃ * (ENNReal.ofReal B + ENNReal.ofReal B) *
        ⨆ s ∈ Icc a (a + δ), hsNormSq (n + 1) (G s - H s) := by
    intro s hs
    have hs' := hsub s (Ioc_subset_Icc_self hs)
    have heq : (fun ξ => u s ξ - v s ξ) = nonlinSymbol (G s) - nonlinSymbol (H s) := by
      funext ξ
      simp [hueq s hs', hveq s hs']
    rw [heq]
    have := hD (G s) (H s) (hG.1 s hs').1 (hH.1 s hs').1 (hG.1 s hs').2 (hH.1 s hs').2
    simp only [Nat.add_sub_cancel] at this
    refine this.trans ?_
    gcongr
    · exact hBG s hs'
    · exact hBH s hs'
    · exact le_iSup₂ (f := fun s _ => hsNormSq (n + 1) (G s - H s)) s hs'
  have hmeasN : Measurable (Function.uncurry fun s ξ => u s ξ - v s ξ) := hu.sub hv
  have hbase := hsNormSq_heatIntegral_le n ht.1 (by linarith [ht.2]) _ hmeasN _ hK
  have hconst : 2 * ENNReal.ofReal (t - a) * (ENNReal.ofReal C₃ * (ENNReal.ofReal B + ENNReal.ofReal B)) ≤
      ENNReal.ofReal (4 * C₃ * δ * B) := by
    rcases le_or_gt 0 B with hB | hB
    · rw [← ENNReal.ofReal_add hB hB, ← ENNReal.ofReal_mul hC₃.le, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by nlinarith [ht.1])]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [ht.1, ht.2, mul_nonneg hC₃.le hB])
    · simp [ENNReal.ofReal_of_nonpos hB.le]
  rw [hdiff]
  refine hbase.trans ?_
  calc 2 * ENNReal.ofReal (t - a) * (ENNReal.ofReal C₃ * (ENNReal.ofReal B + ENNReal.ofReal B) *
        ⨆ s ∈ Icc a (a + δ), hsNormSq (n + 1) (G s - H s))
      = 2 * ENNReal.ofReal (t - a) * (ENNReal.ofReal C₃ * (ENNReal.ofReal B + ENNReal.ofReal B)) *
        ⨆ s ∈ Icc a (a + δ), hsNormSq (n + 1) (G s - H s) := by ring
    _ ≤ _ := mul_le_mul_left hconst _

end Breakdown.SmoothFlow
