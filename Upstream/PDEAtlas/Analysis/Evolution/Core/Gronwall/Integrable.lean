/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Gronwall's lemma for a bounded measurable function and an integrable coefficient

## Motivation

PDEAtlas has Gronwall's lemma for continuous energies and continuous or constant coefficients
(`le_mul_exp_of_le_const_add_mul_intervalIntegral`,
`le_mul_exp_integral_of_le_const_add_intervalIntegral`). In a uniqueness proof for weak
solutions the energy `y(t) = ‖w(t)‖₂²` is only bounded and measurable, and the coefficient
`k(t) = C ‖u(t)‖_q^s` is only integrable. Does `y(t) ≤ ∫₀ᵗ k y` for almost every `t` still give
`y = 0`? This is the last step of the uniqueness theorem of Prodi and Serrin (the condition
(1.3) of Hou, Wang and Yang, arXiv:2509.25116v3).

## The idea

The primitive `F(t) = ∫₀ᵗ k y` is nondecreasing, and `y ≤ F` almost everywhere. So for
`a ≤ b`, `F(b) - F(a) = ∫_a^b k y ≤ F(b) ∫_a^b k`. Where `∫_a^b k ≤ 1/2` this gives
`F(b) ≤ 2 F(a)`. The primitive of `k` is uniformly continuous on `[0, T]`, so `[0, T]` splits
into finitely many such intervals, and `F(0) = 0` spreads to `F(T) = 0`.

## Main results

* `ae_eq_zero_of_le_intervalIntegral_mul` (**all** `T`, all integrable `k ≥ 0`, all bounded
  measurable `y ≥ 0`): if `y(t) ≤ ∫₀ᵗ k y` for almost every `t ∈ (0, T]`, then `y = 0` almost
  everywhere on `(0, T]`.

## Relations

PDEAtlas's `eq_zero_on_of_nonneg_le_mul_intervalIntegral` is the case of a continuous `y` and a
constant coefficient.

## What stays open

The inhomogeneous form `y ≤ δ + ∫₀ᵗ k y`, with the bound `δ exp(∫ k)`, is not stated.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace PDE.Analysis.Evolution

/-- **Gronwall's lemma for a bounded measurable function and an integrable coefficient.** Let
`k ≥ 0` be integrable on `(0, T]` and let `y ≥ 0` be measurable and bounded there. If

`y(t) ≤ ∫₀ᵗ k(s) y(s) ds` for almost every `t ∈ (0, T]`,

then `y = 0` almost everywhere on `(0, T]`. -/
theorem ae_eq_zero_of_le_intervalIntegral_mul {y k : ℝ → ℝ} {T M : ℝ}
    (hk : IntegrableOn k (Ioc 0 T)) (hk0 : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ k t)
    (hym : AEStronglyMeasurable y (volume.restrict (Ioc 0 T)))
    (hy0 : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ y t)
    (hyM : ∀ᵐ t ∂volume.restrict (Ioc 0 T), y t ≤ M)
    (h : ∀ᵐ t ∂volume.restrict (Ioc 0 T), y t ≤ ∫ s in (0 : ℝ)..t, k s * y s) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), y t = 0 := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioc_eq_empty (not_lt.mpr hT), Measure.restrict_empty]
    simp
  set g : ℝ → ℝ := fun s ↦ k s * y s with hg
  -- `k y` is integrable and nonnegative
  have hgint : IntegrableOn g (Ioc 0 T) := by
    refine (hk.norm.const_mul (max M 0)).mono' (hk.aestronglyMeasurable.mul hym) ?_
    filter_upwards [hy0, hyM] with s h₀ h₁
    rw [hg, norm_mul, Real.norm_of_nonneg h₀, mul_comm]
    exact mul_le_mul_of_nonneg_right (h₁.trans (le_max_left _ _)) (norm_nonneg _)
  have hg0 : ∀ᵐ s ∂volume.restrict (Ioc 0 T), 0 ≤ g s := by
    filter_upwards [hk0, hy0] with s h₁ h₂ using mul_nonneg h₁ h₂
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → b ≤ T → Ioc a b ⊆ Ioc 0 T := fun ha hb ↦
    Ioc_subset_Ioc ha hb
  have hgI : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T → IntervalIntegrable g volume a b :=
    fun ha hab hb ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hgint.mono_set (hsub ha hb))
  have hkI : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T → IntervalIntegrable k volume a b :=
    fun ha hab hb ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hk.mono_set (hsub ha hb))
  set F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s with hF
  set G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, k s with hG
  -- increments of the primitives
  have hFinc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T → F b - F a = ∫ s in Ioc a b, g s :=
    fun {a b} ha hab hb ↦ by
      rw [hF, intervalIntegral.integral_interval_sub_left (hgI le_rfl (ha.trans hab) hb)
        (hgI le_rfl ha (hab.trans hb)), intervalIntegral.integral_of_le hab]
  have hGinc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T → G b - G a = ∫ s in Ioc a b, k s :=
    fun {a b} ha hab hb ↦ by
      rw [hG, intervalIntegral.integral_interval_sub_left (hkI le_rfl (ha.trans hab) hb)
        (hkI le_rfl ha (hab.trans hb)), intervalIntegral.integral_of_le hab]
  have hFmono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T → F a ≤ F b := fun {a b} ha hab hb ↦ by
    have h₁ := hFinc ha hab hb
    have h₂ : 0 ≤ ∫ s in Ioc a b, g s :=
      setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset (hsub ha hb) hg0)
    linarith
  have hF0 : F 0 = 0 := by rw [hF]; exact intervalIntegral.integral_same
  -- the key inequality on an interval
  have hkey : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T → F b - F a ≤ F b * (G b - G a) :=
    fun {a b} ha hab hb ↦ by
      rw [hFinc ha hab hb, hGinc ha hab hb, ← integral_const_mul]
      refine setIntegral_mono_ae_restrict (hgint.mono_set (hsub ha hb))
        ((hk.mono_set (hsub ha hb)).const_mul _) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub ha hb) h,
        ae_restrict_of_ae_restrict_of_subset (hsub ha hb) hk0,
        ae_restrict_mem measurableSet_Ioc] with s h₁ h₂ h₃
      have h₄ : F s ≤ F b := hFmono (ha.trans h₃.1.le) h₃.2 hb
      calc g s = k s * y s := rfl
        _ ≤ k s * F b := mul_le_mul_of_nonneg_left (h₁.trans h₄) h₂
        _ = F b * k s := mul_comm _ _
  -- a partition of `[0, T]` on which `G` increases by less than `1/2`
  have hGcont : ContinuousOn G (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := k)
      (a := 0) (b := T) (by
        rw [uIcc_of_le hT.le]
        exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr hk)
    rwa [uIcc_of_le hT.le] at h
  obtain ⟨δ, hδ, hδG⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hGcont) (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  have hN0 : (0 : ℝ) < N := (div_pos hT hδ).trans hN
  have hstep : T / N < δ := by
    rw [div_lt_iff₀ hN0]
    have := (div_lt_iff₀ hδ).mp hN
    linarith
  have hpt : ∀ i : ℕ, i ≤ N → F (i * T / N) = 0 := by
    intro i
    induction i with
    | zero => intro _; simpa using hF0
    | succ i ih =>
      intro hi
      have hiN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      have ha0 : 0 ≤ (i : ℝ) * T / N := by positivity
      have hab : (i : ℝ) * T / N ≤ ((i + 1 : ℕ) : ℝ) * T / N := by
        push_cast
        gcongr
        linarith
      have hbT : ((i + 1 : ℕ) : ℝ) * T / N ≤ T := by
        push_cast
        rw [div_le_iff₀ hN0]
        nlinarith
      have hFa := ih (Nat.le_of_succ_le hi)
      have hk' := hkey ha0 hab hbT
      have hFb : 0 ≤ F (((i + 1 : ℕ) : ℝ) * T / N) := by
        have := hFmono ha0 hab hbT
        linarith
      have hdist : dist (G (((i + 1 : ℕ) : ℝ) * T / N)) (G ((i : ℝ) * T / N)) < 1 / 2 := by
        refine hδG _ ⟨ha0.trans hab, hbT⟩ _ ⟨ha0, hab.trans hbT⟩ ?_
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)]
        have : ((i + 1 : ℕ) : ℝ) * T / N - (i : ℝ) * T / N = T / N := by
          push_cast
          ring
        rw [this]
        exact hstep
      rw [Real.dist_eq] at hdist
      have hG' := (abs_lt.mp hdist).2
      nlinarith
  have hFT : F T = 0 := by
    have h := hpt N le_rfl
    rwa [mul_div_assoc, mul_div_cancel₀ _ hN0.ne'] at h
  filter_upwards [h, hy0, ae_restrict_mem measurableSet_Ioc] with t h₁ h₂ h₃
  have h₄ : F t ≤ F T := hFmono h₃.1.le h₃.2 le_rfl
  have h₅ : y t ≤ F t := h₁
  linarith

end PDE.Analysis.Evolution
