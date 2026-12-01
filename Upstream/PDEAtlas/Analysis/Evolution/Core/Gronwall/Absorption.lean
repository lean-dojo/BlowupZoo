/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.Evolution.Core.Gronwall.Integrable
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Pow.YoungAbsorption

/-!
# An energy inequality with a supercritical right side forces the energy to vanish

## Motivation

In the uniqueness theorem of Prodi and Serrin (the condition (1.3) of Hou, Wang and Yang,
arXiv:2509.25116v3) the difference `w` of two solutions satisfies

`½ ‖w(t)‖₂² + ∫₀ᵗ ‖∇w‖₂² ≤ C ∫₀ᵗ ‖u‖_q ‖w‖₂^{1-3/q} ‖∇w‖₂^{1+3/q}`.

Why does this force `w = 0`?

## The idea

Write `y = ‖w‖₂²`, `D = ‖∇w‖₂²`, `K = ‖u‖_q` and `α = 3/q`. Young's inequality with an absorbed
factor gives `C K y^{(1-α)/2} D^{(1+α)/2} ≤ D + C' K^{2/(1-α)} y`, so the dissipation cancels and
`y(t) ≤ 2 C' ∫₀ᵗ K^{2/(1-α)} y`. Gronwall's lemma for a bounded measurable `y` and an integrable
coefficient gives `y = 0`. The coefficient is integrable exactly when `K ∈ L^{2/(1-α)}_t`, that
is `‖u‖_q ∈ Lˢ_t` with `s = 2q/(q-3)`: the condition `3/q + 2/s = 1`.

## Main results

* `ae_eq_zero_of_add_dissipation_le` (**all** `0 < α < 1`, all bounded measurable `y ≥ 0`, all
  integrable `D ≥ 0`, all measurable `K ≥ 0` with `K^{2/(1-α)}` integrable): the inequality
  `y(t) + 2 ∫₀ᵗ D ≤ 2 C₀ ∫₀ᵗ K y^{(1-α)/2} D^{(1+α)/2}` for almost every `t` gives `y = 0` almost
  everywhere.

## Relations

Uses the staged `Real.exists_mul_rpow_mul_rpow_le` and
`ae_eq_zero_of_le_intervalIntegral_mul`.

## What stays open

Nothing in this step. The inequality itself, for the difference of two weak solutions one of
which is in the critical class, is `PDE.Analysis.Evolution.WeakStrong.ae_norm_sub_sq_add_le`,
from the cross identity.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace PDE.Analysis.Evolution

/-- **The closing step of the uniqueness theorem of Prodi and Serrin.** Let `0 < α < 1`. Let
`y ≥ 0` be bounded and measurable on `(0, T]`, `D ≥ 0` integrable, and `K ≥ 0` measurable with
`K^{2/(1-α)}` integrable. If for almost every `t ∈ (0, T]`

`y(t) + 2 ∫₀ᵗ D ≤ 2 C₀ ∫₀ᵗ K y^{(1-α)/2} D^{(1+α)/2}`,

then `y = 0` almost everywhere on `(0, T]`.

Proof: Young's inequality absorbs `D`, and Gronwall's lemma with the integrable coefficient
`K^{2/(1-α)}` does the rest. -/
theorem ae_eq_zero_of_add_dissipation_le {y D K : ℝ → ℝ} {T M α C₀ : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hC₀ : 0 ≤ C₀)
    (hym : AEStronglyMeasurable y (volume.restrict (Ioc 0 T)))
    (hy0 : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ y t)
    (hyM : ∀ᵐ t ∂volume.restrict (Ioc 0 T), y t ≤ M)
    (hD0 : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ D t) (hDint : IntegrableOn D (Ioc 0 T))
    (hKm : AEStronglyMeasurable K (volume.restrict (Ioc 0 T)))
    (hK0 : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ K t)
    (hKint : IntegrableOn (fun t ↦ K t ^ (2 / (1 - α))) (Ioc 0 T))
    (h : ∀ᵐ t ∂volume.restrict (Ioc 0 T), y t + 2 * ∫ s in (0 : ℝ)..t, D s ≤
      2 * C₀ * ∫ s in (0 : ℝ)..t, K s * y s ^ ((1 - α) / 2) * D s ^ ((1 + α) / 2)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), y t = 0 := by
  have h1 : 0 < 1 - α := by linarith
  obtain ⟨C, hC, hY⟩ := Real.exists_mul_rpow_mul_rpow_le hα0 hα1 one_pos
  set σ : ℝ := 2 / (1 - α) with hσ
  have hσ0 : 0 < σ := by positivity
  -- the coefficient of Gronwall's lemma
  set k : ℝ → ℝ := fun t ↦ 2 * (C * C₀ ^ σ) * K t ^ σ with hk
  have hkint : IntegrableOn k (Ioc 0 T) := hKint.const_mul _
  have hk0 : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ k t := by
    filter_upwards [hK0] with t ht
    have := Real.rpow_nonneg ht σ
    have := Real.rpow_nonneg hC₀ σ
    positivity
  -- the pointwise absorption
  have hpt : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      C₀ * (K s * y s ^ ((1 - α) / 2) * D s ^ ((1 + α) / 2)) ≤
        D s + C * C₀ ^ σ * K s ^ σ * y s := by
    filter_upwards [hy0, hD0, hK0] with s hy hD hK
    have h := hY (C₀ * K s) (√(y s)) (√(D s)) (mul_nonneg hC₀ hK) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hD, Real.sq_sqrt hy, one_mul, Real.mul_rpow hC₀ hK,
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hy, ← Real.rpow_mul hD,
      show (1 : ℝ) / 2 * (1 - α) = (1 - α) / 2 by ring,
      show (1 : ℝ) / 2 * (1 + α) = (1 + α) / 2 by ring] at h
    calc C₀ * (K s * y s ^ ((1 - α) / 2) * D s ^ ((1 + α) / 2))
        = C₀ * K s * y s ^ ((1 - α) / 2) * D s ^ ((1 + α) / 2) := by ring
      _ ≤ D s + C * (C₀ ^ σ * K s ^ σ) * y s := h
      _ = D s + C * C₀ ^ σ * K s ^ σ * y s := by ring
  -- integrability of the two sides
  have hky : IntegrableOn (fun s ↦ C * C₀ ^ σ * K s ^ σ * y s) (Ioc 0 T) := by
    refine ((hKint.norm.const_mul (C * C₀ ^ σ * max M 0))).mono'
      ((hKint.aestronglyMeasurable.const_mul _).mul hym) ?_
    filter_upwards [hy0, hyM, hK0] with s h₀ h₁ h₂
    have hKσ := Real.rpow_nonneg h₂ σ
    have hCσ := Real.rpow_nonneg hC₀ σ
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hKσ]
    calc C * C₀ ^ σ * K s ^ σ * y s ≤ C * C₀ ^ σ * K s ^ σ * max M 0 := by
          gcongr
          exact h₁.trans (le_max_left _ _)
      _ = C * C₀ ^ σ * max M 0 * K s ^ σ := by ring
  have hmeas : AEStronglyMeasurable
      (fun s ↦ C₀ * (K s * y s ^ ((1 - α) / 2) * D s ^ ((1 + α) / 2)))
      (volume.restrict (Ioc 0 T)) :=
    ((hKm.mul ((Real.continuous_rpow_const (by linarith)).comp_aestronglyMeasurable hym)).mul
      ((Real.continuous_rpow_const (by linarith)).comp_aestronglyMeasurable
        hDint.aestronglyMeasurable)).const_mul _
  have hlhs : IntegrableOn (fun s ↦ C₀ * (K s * y s ^ ((1 - α) / 2) * D s ^ ((1 + α) / 2)))
      (Ioc 0 T) := by
    refine (hDint.add hky).mono' hmeas ?_
    filter_upwards [hpt, hy0, hD0, hK0] with s hs hy hD hK
    rw [Real.norm_of_nonneg (by
      have := Real.rpow_nonneg hy ((1 - α) / 2)
      have := Real.rpow_nonneg hD ((1 + α) / 2)
      positivity)]
    exact hs
  -- Gronwall
  refine ae_eq_zero_of_le_intervalIntegral_mul hkint hk0 hym hy0 hyM ?_
  filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with t ht htmem
  have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right htmem.2
  rw [intervalIntegral.integral_of_le htmem.1.le,
    intervalIntegral.integral_of_le htmem.1.le] at ht
  rw [intervalIntegral.integral_of_le htmem.1.le]
  have hconst : C₀ * ∫ s in Ioc 0 t, K s * y s ^ ((1 - α) / 2) * D s ^ ((1 + α) / 2) =
      ∫ s in Ioc 0 t, C₀ * (K s * y s ^ ((1 - α) / 2) * D s ^ ((1 + α) / 2)) :=
    (integral_const_mul _ _).symm
  have hmono : ∫ s in Ioc 0 t, C₀ * (K s * y s ^ ((1 - α) / 2) * D s ^ ((1 + α) / 2)) ≤
      ∫ s in Ioc 0 t, (D s + C * C₀ ^ σ * K s ^ σ * y s) :=
    setIntegral_mono_ae_restrict (hlhs.mono_set hsub) ((hDint.add hky).mono_set hsub)
      (ae_restrict_of_ae_restrict_of_subset hsub hpt)
  rw [integral_add (hDint.mono_set hsub) (hky.mono_set hsub)] at hmono
  have hk' : ∫ s in Ioc 0 t, k s * y s = 2 * ∫ s in Ioc 0 t, C * C₀ ^ σ * K s ^ σ * y s := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by simp only [hk]; ring)
  rw [hk']
  linarith

end PDE.Analysis.Evolution
