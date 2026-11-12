/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

public import BoussinesqBlowup.Lit.CalderonZygmund.CZCore.Basic
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Marcinkiewicz interpolation

`marcinkiewicz_weak11_strong`: a sublinear operator `T` on bounded compactly supported functions
that is of weak type `(1, 1)` with constant `A₁` and bounded on `L^r` with constant `A_r` is bounded
on `L^p` for every `1 < p < r`, with the explicit bound
`∫ |T f|^p ≤ p (2 A₁ / (p - 1) + (2 A_r)^r / (r - p)) ∫ |f|^p`
(`marcinkiewicz_weak11_strong_lintegral`). The proof splits `f` at each height `s` into the part
above `s` (`cutAbove`) and the part below (`cutBelow`), bounds the measure of `{|T f| > s}` by the
weak bound for one and the strong bound for the other (`meas_lt_T_le_weak_add_strong`), and
integrates over `s` with the layer cake formula.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  Mathematical Series 30, Princeton University Press, 1970,
  [doi:10.1515/9781400883882](https://doi.org/10.1515/9781400883882). Chapter I, which introduces
  the interpolation theorems.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249, Springer,
  New York, 2014, [doi:10.1007/978-1-4939-1194-3](https://doi.org/10.1007/978-1-4939-1194-3).
  Chapter 1, `L^p` Spaces and Interpolation.
-/

public section

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal Convolution

noncomputable section

namespace BoussinesqBlowup.Lit.CalderonZygmund

variable {n : ℕ}

/-- The part of `f` where `|f| > s`, zero elsewhere. -/
def cutAbove (f : En n → ℂ) (s : ℝ) : En n → ℂ := fun x ↦ if s < ‖f x‖ then f x else 0

/-- The part of `f` where `|f| ≤ s`, zero elsewhere. -/
def cutBelow (f : En n → ℂ) (s : ℝ) : En n → ℂ := fun x ↦ if s < ‖f x‖ then 0 else f x

/-- The two parts add up to `f`. -/
private theorem cutAbove_add_cutBelow (f : En n → ℂ) (s : ℝ) : cutAbove f s + cutBelow f s = f := by
  funext x
  simp only [Pi.add_apply, cutAbove, cutBelow]
  split_ifs <;> simp

/-- `|cutAbove f s x|` is `|f x|` where `|f x| > s` and zero elsewhere. -/
private theorem enorm_cutAbove (f : En n → ℂ) (s : ℝ) (x : En n) :
    ‖cutAbove f s x‖ₑ = if s < ‖f x‖ then ‖f x‖ₑ else 0 := by
  simp only [cutAbove]
  split_ifs <;> simp

/-- Applying a measurable map that fixes `0` and does not increase norms keeps a function bounded
with compact support. -/
private theorem BoundedCompactSupport.comp_of_norm_le {f : En n → ℂ}
    (hf : BoundedCompactSupport f) {φ : ℂ → ℂ}
    (hφ : Measurable φ) (h0 : φ 0 = 0)
    (hle : ∀ z, ‖φ z‖ ≤ ‖z‖) : BoundedCompactSupport (fun x ↦ φ (f x)) := by
  refine ⟨(hφ.comp_aemeasurable hf.aesm.aemeasurable).aestronglyMeasurable, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hf.bdd
    exact ⟨M, fun x ↦ (hle _).trans (hM x)⟩
  · refine hf.cpt.mono fun x hx ↦ ?_
    simp only [Function.mem_support, ne_eq] at hx ⊢
    intro h
    apply hx
    simp [h, h0]

/-- The part above `s` of a bounded compactly supported function is one. -/
private theorem BoundedCompactSupport.cutAbove {f : En n → ℂ} (hf : BoundedCompactSupport f)
    (s : ℝ) :
    BoundedCompactSupport (cutAbove f s) :=
  hf.comp_of_norm_le (φ := fun z ↦ if s < ‖z‖ then z else 0)
    (Measurable.ite (measurableSet_lt measurable_const measurable_norm)
      measurable_id measurable_const)
    (by simp) fun z ↦ by by_cases h : s < ‖z‖ <;> simp [h]

/-- The part below `s` of a bounded compactly supported function is one. -/
private theorem BoundedCompactSupport.cutBelow {f : En n → ℂ} (hf : BoundedCompactSupport f)
    (s : ℝ) :
    BoundedCompactSupport (cutBelow f s) :=
  hf.comp_of_norm_le (φ := fun z ↦ if s < ‖z‖ then 0 else z)
    (Measurable.ite (measurableSet_lt measurable_const measurable_norm)
      measurable_const measurable_id)
    (by simp) fun z ↦ by by_cases h : s < ‖z‖ <;> simp [h]

/-- `∫ |cutBelow f s|^r` written with the condition `|f x| ≤ s` inside the integral. -/
private theorem lintegral_enorm_rpow_cutBelow (f : En n → ℂ) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, ‖cutBelow f s x‖ₑ ^ r = ∫⁻ x, (if s < ‖f x‖ then 0 else ‖f x‖ₑ ^ r) := by
  refine lintegral_congr fun x ↦ ?_
  simp only [cutBelow]
  split_ifs
  · simp [ENNReal.zero_rpow_of_pos hr]
  · rfl

/-- If `|u| ≤ |v| + |w|` a.e., then `|{|u| > a + b}| ≤ |{|v| > a}| + |{|w| > b}|`. -/
private theorem meas_lt_norm_le_add {u v w : En n → ℂ} (h : ∀ᵐ x ∂volume, ‖u x‖ ≤ ‖v x‖ + ‖w x‖)
    (a b : ℝ) :
    volume {x | a + b < ‖u x‖} ≤ volume {x | a < ‖v x‖} + volume {x | b < ‖w x‖} := by
  calc volume {x | a + b < ‖u x‖}
      ≤ volume ({x | a < ‖v x‖} ∪ {x | b < ‖w x‖}) := by
        refine measure_mono_ae (h.mono fun x hx (hux : a + b < ‖u x‖) ↦ ?_)
        change a < ‖v x‖ ∨ b < ‖w x‖
        by_contra hc
        push Not at hc
        linarith [hc.1, hc.2]
    _ ≤ volume {x | a < ‖v x‖} + volume {x | b < ‖w x‖} := measure_union_le _ _

/-- Chebyshev's inequality `|{|g| > t}| ≤ t^(-r) ∫ |g|^r` for `r, t > 0`. -/
private theorem meas_lt_norm_le_rpow_mul_lintegral {g : En n → ℂ}
    (hg : AEStronglyMeasurable g volume) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    volume {x | t < ‖g x‖} ≤ ENNReal.ofReal (t ^ (-r)) * ∫⁻ x, ‖g x‖ₑ ^ r := by
  have hmeas : AEMeasurable (fun x ↦ ‖g x‖ₑ ^ r) volume := hg.enorm.pow_const r
  have key := mul_meas_ge_le_lintegral₀ hmeas (ENNReal.ofReal t ^ r)
  have hc0 : ENNReal.ofReal t ^ r ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr ht) ENNReal.ofReal_ne_top).ne'
  have hctop : ENNReal.ofReal t ^ r ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr.le ENNReal.ofReal_ne_top
  calc volume {x | t < ‖g x‖}
      ≤ volume {x | ENNReal.ofReal t ^ r ≤ ‖g x‖ₑ ^ r} := by
        refine measure_mono fun x hx ↦ ?_
        simp only [mem_ofPred_eq] at hx ⊢
        have hx' : ENNReal.ofReal t ≤ ‖g x‖ₑ := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hx.le
        gcongr
    _ ≤ (∫⁻ x, ‖g x‖ₑ ^ r) / ENNReal.ofReal t ^ r := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hctop), mul_comm]
        exact key
    _ = ENNReal.ofReal (t ^ (-r)) * ∫⁻ x, ‖g x‖ₑ ^ r := by
        rw [div_eq_mul_inv, mul_comm, ← ENNReal.rpow_neg, ENNReal.ofReal_rpow_of_pos ht]

/-- An `L^r` bound with constant `A` gives `∫ |g|^r ≤ A^r ∫ |h|^r`. -/
private theorem lintegral_rpow_le_of_eLpNorm_le {g h : En n → ℂ} {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (hle : eLpNorm g (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal A * eLpNorm h (ENNReal.ofReal r) volume)
    (hg : AEStronglyMeasurable g volume) (hh : AEStronglyMeasurable h volume) :
    ∫⁻ x, ‖g x‖ₑ ^ r ≤ ENNReal.ofReal (A ^ r) * ∫⁻ x, ‖h x‖ₑ ^ r := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 ENNReal.ofReal_ne_top hg,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 ENNReal.ofReal_ne_top hh,
    ENNReal.toReal_ofReal hr.le] at hle
  have h1 := ENNReal.rpow_le_rpow hle hr.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne',
    ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hA hr.le] at h1

/-- Conversely, `∫ |g|^p ≤ C ∫ |h|^p` gives the `L^p` bound with constant `C^(1/p)`. -/
private theorem eLpNorm_le_of_lintegral_rpow_le {g h : En n → ℂ} {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hle : ∫⁻ x, ‖g x‖ₑ ^ p ≤ ENNReal.ofReal C * ∫⁻ x, ‖h x‖ₑ ^ p)
    (hg : AEStronglyMeasurable g volume) (hh : AEStronglyMeasurable h volume) :
    eLpNorm g (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C ^ (1 / p)) * eLpNorm h (ENNReal.ofReal p) volume := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top hg,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top hh,
    ENNReal.toReal_ofReal hp.le]
  have h1 := ENNReal.rpow_le_rpow hle (z := 1 / p) (by positivity)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hC (by positivity)] at h1

/-- `∫_0^y s^(p - 2) ds = y^(p - 1) / (p - 1)` for `p > 1`. -/
private theorem lintegral_Ioi_rpow_of_lt {p : ℝ} (hp : 1 < p) {y : ℝ} (hy : 0 ≤ y) :
    ∫⁻ s in Ioi (0 : ℝ), (if s < y then ENNReal.ofReal (s ^ (p - 2)) else 0) =
      ENNReal.ofReal (y ^ (p - 1) / (p - 1)) := by
  have h1 : (fun s : ℝ ↦ if s < y then ENNReal.ofReal (s ^ (p - 2)) else 0) =
      (Iio y).indicator (fun s ↦ ENNReal.ofReal (s ^ (p - 2))) := by rfl
  rw [h1, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have h2 : Iio y ∩ Ioi (0 : ℝ) = Ioo 0 y := by grind
  rw [h2, setLIntegral_congr Ioo_ae_eq_Ioc]
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ (p - 2)) (Ioc 0 y) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := y) (by linarith))
  rw [← ofReal_integral_eq_lintegral_ofReal hint, ← intervalIntegral.integral_of_le hy,
    integral_rpow (Or.inl (by linarith))]
  · have hp1 : p - 2 + 1 = p - 1 := by ring
    rw [hp1, Real.zero_rpow (sub_pos.mpr hp).ne', sub_zero]
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun s hs ↦ ?_)
    exact Real.rpow_nonneg hs.1.le _

/-- `∫_y^∞ s^q ds = y^(q + 1) / (-(q + 1))` for `q < -1` and `y > 0`. -/
private theorem lintegral_Ioi_rpow_of_ge {q : ℝ} (hq : q < -1) {y : ℝ} (hy : 0 < y) :
    ∫⁻ s in Ioi (0 : ℝ), (if s < y then 0 else ENNReal.ofReal (s ^ q)) =
      ENNReal.ofReal (y ^ (q + 1) / (-(q + 1))) := by
  have h1 : (fun s : ℝ ↦ if s < y then (0 : ℝ≥0∞) else ENNReal.ofReal (s ^ q)) =
      (Ici y).indicator (fun s ↦ ENNReal.ofReal (s ^ q)) := by
    funext s
    by_cases h : s < y
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]
  rw [h1, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have h2 : Ici y ∩ Ioi (0 : ℝ) = Ici y := by grind
  rw [h2, ← setLIntegral_congr Ioi_ae_eq_Ici]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hq hy),
    integral_Ioi_rpow_of_lt hq hy]
  · rw [neg_div, div_neg]
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun s hs ↦ ?_)
    exact Real.rpow_nonneg (hy.le.trans (le_of_lt hs)) _

/-- Measurability of `(s, x) ↦ G (s, |f x|)` on the product. -/
private theorem aemeasurable_prod_norm {f : En n → ℂ} (hf : AEStronglyMeasurable f volume)
    {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) (μ : Measure ℝ) :
    AEMeasurable (fun z : ℝ × En n ↦ G (z.1, ‖f z.2‖)) (μ.prod volume) := by fun_prop

/-- The weak part integrated over the heights:
`∫_0^∞ (∫_{|f| > γ s} |f|) s^(p-2) ds = γ^(1-p) / (p - 1) ∫ |f|^p`. -/
private theorem lintegral_lintegral_cutAbove {f : En n → ℂ} (hf : AEStronglyMeasurable f volume)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ) :
    ∫⁻ s in Ioi (0 : ℝ), (∫⁻ x, (if γ * s < ‖f x‖ then ‖f x‖ₑ else 0)) *
        ENNReal.ofReal (s ^ (p - 2)) =
      ENNReal.ofReal (γ ^ (1 - p) / (p - 1)) * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have step1 : ∀ s : ℝ, (∫⁻ x, (if γ * s < ‖f x‖ then ‖f x‖ₑ else 0)) * ENNReal.ofReal (s ^ (p - 2))
      = ∫⁻ x, (if γ * s < ‖f x‖ then ‖f x‖ₑ * ENNReal.ofReal (s ^ (p - 2)) else 0) := by
    intro s
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x ↦ ?_
    split_ifs <;> simp
  simp_rw [step1]
  have hmeas : AEMeasurable (Function.uncurry fun (s : ℝ) (x : En n) ↦
      (if γ * s < ‖f x‖ then ‖f x‖ₑ * ENNReal.ofReal (s ^ (p - 2)) else 0))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hG : Measurable (fun z : ℝ × ℝ ↦
        if γ * z.1 < z.2 then ENNReal.ofReal z.2 * ENNReal.ofReal (z.1 ^ (p - 2)) else 0) := by
      refine Measurable.ite ?_ ?_ measurable_const
      · exact measurableSet_lt (measurable_fst.const_mul γ) measurable_snd
      · exact measurable_snd.ennreal_ofReal.mul (measurable_fst.pow_const _).ennreal_ofReal
    refine (aemeasurable_prod_norm hf hG _).congr (ae_of_all _ fun z ↦ ?_)
    change _ = (if γ * z.1 < ‖f z.2‖ then ‖f z.2‖ₑ * ENNReal.ofReal (z.1 ^ (p - 2)) else 0)
    simp only [ofReal_norm]
  rw [lintegral_lintegral_swap hmeas]
  have inner : ∀ x : En n, ∫⁻ s in Ioi (0 : ℝ),
      (if γ * s < ‖f x‖ then ‖f x‖ₑ * ENNReal.ofReal (s ^ (p - 2)) else 0)
      = ENNReal.ofReal (γ ^ (1 - p) / (p - 1)) * ‖f x‖ₑ ^ p := by
    intro x
    have h1 : ∀ s : ℝ, (if γ * s < ‖f x‖ then ‖f x‖ₑ * ENNReal.ofReal (s ^ (p - 2)) else 0)
        = ‖f x‖ₑ * (if s < ‖f x‖ / γ then ENNReal.ofReal (s ^ (p - 2)) else 0) := by
      intro s
      have hiff : γ * s < ‖f x‖ ↔ s < ‖f x‖ / γ := by rw [lt_div_iff₀ hγ, mul_comm]
      by_cases hs : s < ‖f x‖ / γ
      · rw [ite_eq_left (hiff.mpr hs), ite_eq_left hs]
      · rw [ite_eq_right (mt hiff.mp hs), ite_eq_right hs, mul_zero]
    simp_rw [h1]
    rw [lintegral_const_mul' _ _ enorm_ne_top,
      lintegral_Ioi_rpow_of_lt hp (div_nonneg (norm_nonneg _) hγ.le), ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
      ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.div_rpow (norm_nonneg _) hγ.le]
    have hfp : ‖f x‖ ^ p = ‖f x‖ * ‖f x‖ ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add' (norm_nonneg _) (show (1 : ℝ) + (p - 1) ≠ 0 by linarith), Real.rpow_one]
    have hγp : γ ^ (1 - p) = (γ ^ (p - 1))⁻¹ := by cas
    have hγ0 : γ ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hγ _).ne'
    have hp0 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
    rw [hfp, hγp]
    field_simp
  simp_rw [inner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The strong part integrated over the heights:
`∫_0^∞ (∫_{|f| ≤ s} |f|^r) s^(p-1-r) ds = 1 / (r - p) ∫ |f|^p`. -/
private theorem lintegral_lintegral_cutBelow {f : En n → ℂ} (hf : AEStronglyMeasurable f volume)
    {p r : ℝ} (hp : 1 < p) (hpr : p < r) :
    ∫⁻ s in Ioi (0 : ℝ), (∫⁻ x, (if s < ‖f x‖ then 0 else ‖f x‖ₑ ^ r)) *
        ENNReal.ofReal (s ^ (p - 1 - r)) =
      ENNReal.ofReal (1 / (r - p)) * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have hr : 0 < r := by linarith
  have step1 : ∀ s : ℝ, (∫⁻ x, (if s < ‖f x‖ then 0 else ‖f x‖ₑ ^ r)) *
      ENNReal.ofReal (s ^ (p - 1 - r))
      = ∫⁻ x, (if s < ‖f x‖ then 0 else ‖f x‖ₑ ^ r * ENNReal.ofReal (s ^ (p - 1 - r))) := by
    intro s
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x ↦ ?_
    split_ifs <;> simp
  simp_rw [step1]
  have hmeas : AEMeasurable (Function.uncurry fun (s : ℝ) (x : En n) ↦
      (if s < ‖f x‖ then 0 else ‖f x‖ₑ ^ r * ENNReal.ofReal (s ^ (p - 1 - r))))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hG : Measurable (fun z : ℝ × ℝ ↦
        if z.1 < z.2 then 0 else ENNReal.ofReal z.2 ^ r * ENNReal.ofReal (z.1 ^ (p - 1 - r))) := by
      refine Measurable.ite ?_ measurable_const ?_
      · exact measurableSet_lt measurable_fst measurable_snd
      · exact (measurable_snd.ennreal_ofReal.pow_const r).mul
          (measurable_fst.pow_const _).ennreal_ofReal
    refine (aemeasurable_prod_norm hf hG _).congr (ae_of_all _ fun z ↦ ?_)
    change _ = (if z.1 < ‖f z.2‖ then 0 else ‖f z.2‖ₑ ^ r * ENNReal.ofReal (z.1 ^ (p - 1 - r)))
    simp only [ofReal_norm]
  rw [lintegral_lintegral_swap hmeas]
  have inner : ∀ x : En n, ∫⁻ s in Ioi (0 : ℝ),
      (if s < ‖f x‖ then 0 else ‖f x‖ₑ ^ r * ENNReal.ofReal (s ^ (p - 1 - r)))
      = ENNReal.ofReal (1 / (r - p)) * ‖f x‖ₑ ^ p := by
    intro x
    have h1 : ∀ s : ℝ, (if s < ‖f x‖ then 0 else ‖f x‖ₑ ^ r * ENNReal.ofReal (s ^ (p - 1 - r)))
        = ‖f x‖ₑ ^ r * (if s < ‖f x‖ then 0 else ENNReal.ofReal (s ^ (p - 1 - r))) := by
      intro s
      split_ifs <;> simp
    simp_rw [h1]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr.le enorm_ne_top)]
    rcases (norm_nonneg (f x)).eq_or_lt with h0 | hpos
    · rw [← ofReal_norm, ← h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hr,
        ENNReal.zero_rpow_of_pos (by linarith), zero_mul, mul_zero]
    · rw [lintegral_Ioi_rpow_of_ge (by linarith) hpos, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hsum : ‖f x‖ ^ r * ‖f x‖ ^ (p - 1 - r + 1) = ‖f x‖ ^ p := by
        rw [← Real.rpow_add hpos]; ring_nf
      have hrp : r - p ≠ 0 := (sub_pos.mpr hpr).ne'
      have hq : -(p - 1 - r + 1) = r - p := by ring
      rw [hq, mul_div_assoc', hsum]
      field_simp
  simp_rw [inner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The layer cake formula `∫ |g|^p = p ∫_0^∞ |{|g| > s}| s^(p-1) ds`. -/
private theorem lintegral_enorm_rpow_eq_layercake {g : En n → ℂ}
    (hg : AEStronglyMeasurable g volume) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ‖g x‖ₑ ^ p =
      ENNReal.ofReal p * ∫⁻ s in Ioi (0 : ℝ),
        volume {x | s < ‖g x‖} * ENNReal.ofReal (s ^ (p - 1)) := by
  have h := lintegral_rpow_eq_lintegral_meas_lt_mul volume
    (Filter.Eventually.of_forall fun x ↦ norm_nonneg (g x)) hg.norm.aemeasurable hp
  rw [← h]
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

/-- The distribution of `T f` at height `s`, split at height `s`: at most
`2 A₁ / s ∫_{|f| > s} |f|` plus `(2 A_r)^r s^(-r) ∫_{|f| ≤ s} |f|^r`. -/
private theorem meas_lt_T_le_weak_add_strong {r A₁ Ar : ℝ} (hr : 0 < r) (hAr : 0 ≤ Ar)
    (T : (En n → ℂ) → (En n → ℂ))
    (hT : ∀ f, BoundedCompactSupport f → AEStronglyMeasurable (T f) volume)
    (hsub : ∀ f g, BoundedCompactSupport f → BoundedCompactSupport g →
      ∀ᵐ x ∂volume, ‖T (f + g) x‖ ≤ ‖T f x‖ + ‖T g x‖)
    (hweak : ∀ f, BoundedCompactSupport f → ∀ t : ℝ, 0 < t →
      volume {x | t < ‖T f x‖} ≤ ENNReal.ofReal (A₁ / t) * eLpNorm f 1 volume)
    (hstrong : ∀ f, BoundedCompactSupport f → eLpNorm (T f) (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal Ar * eLpNorm f (ENNReal.ofReal r) volume)
    {f : En n → ℂ} (hf : BoundedCompactSupport f) {s : ℝ} (hs : 0 < s) :
    volume {x | s < ‖T f x‖} ≤
      ENNReal.ofReal (2 * A₁ / s) * (∫⁻ x, (if s < ‖f x‖ then ‖f x‖ₑ else 0)) +
        ENNReal.ofReal ((2 * Ar) ^ r * s ^ (-r)) * ∫⁻ x, (if s < ‖f x‖ then 0 else ‖f x‖ₑ ^ r) := by
  have hfa : BoundedCompactSupport (cutAbove f s) := hf.cutAbove s
  have hfb : BoundedCompactSupport (cutBelow f s) := hf.cutBelow s
  have hsplit : T f = T (cutAbove f s + cutBelow f s) := by rw [cutAbove_add_cutBelow]
  have hs2 : 0 < s / 2 := by linarith
  have h1 : volume {x | s < ‖T f x‖} ≤
      volume {x | s / 2 < ‖T (cutAbove f s) x‖} + volume {x | s / 2 < ‖T (cutBelow f s) x‖} := by
    have key := meas_lt_norm_le_add (hsub _ _ hfa hfb) (s / 2) (s / 2)
    rwa [add_halves, ← hsplit] at key
  have hc : A₁ / (s / 2) = 2 * A₁ / s := by rw [div_div_eq_mul_div, mul_comm]
  have h2 : volume {x | s / 2 < ‖T (cutAbove f s) x‖} ≤
      ENNReal.ofReal (2 * A₁ / s) * ∫⁻ x, (if s < ‖f x‖ then ‖f x‖ₑ else 0) := by
    have key := hweak _ hfa (s / 2) hs2
    rw [eLpNorm_one_eq_lintegral_enorm hfa.aesm, hc] at key
    simp_rw [enorm_cutAbove] at key
    exact key
  have hreal : (s / 2) ^ (-r) * Ar ^ r = (2 * Ar) ^ r * s ^ (-r) := by
    rw [Real.rpow_neg hs2.le, Real.rpow_neg hs.le, Real.div_rpow hs.le zero_le_two,
      Real.mul_rpow zero_le_two hAr]
    field_simp
  have h3 : volume {x | s / 2 < ‖T (cutBelow f s) x‖} ≤
      ENNReal.ofReal ((2 * Ar) ^ r * s ^ (-r)) * ∫⁻ x, (if s < ‖f x‖ then 0 else ‖f x‖ₑ ^ r) := by
    calc volume {x | s / 2 < ‖T (cutBelow f s) x‖}
        ≤ ENNReal.ofReal ((s / 2) ^ (-r)) * ∫⁻ x, ‖T (cutBelow f s) x‖ₑ ^ r :=
          meas_lt_norm_le_rpow_mul_lintegral (hT _ hfb) hr hs2
      _ ≤ ENNReal.ofReal ((s / 2) ^ (-r)) *
            (ENNReal.ofReal (Ar ^ r) * ∫⁻ x, ‖cutBelow f s x‖ₑ ^ r) := by
          gcongr
          exact lintegral_rpow_le_of_eLpNorm_le hr hAr (hstrong _ hfb) (hT _ hfb) hfb.aesm
      _ = ENNReal.ofReal ((2 * Ar) ^ r * s ^ (-r)) *
            ∫⁻ x, (if s < ‖f x‖ then 0 else ‖f x‖ₑ ^ r) := by
          rw [lintegral_enorm_rpow_cutBelow f s hr, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hs2.le _), hreal]
  exact h1.trans (add_le_add h2 h3)

/-- Measurability in `s` of the weak part. -/
private theorem marcinkiewicz_weak11_strong_lintegral_aux {f : En n → ℂ}
    (hf : AEStronglyMeasurable f volume) (γ q : ℝ) :
    AEMeasurable (fun s : ℝ ↦ (∫⁻ x, (if γ * s < ‖f x‖ then ‖f x‖ₑ else 0)) *
      ENNReal.ofReal (s ^ q)) (volume.restrict (Ioi (0 : ℝ))) := by
  have hG : Measurable (fun z : ℝ × ℝ ↦ if γ * z.1 < z.2 then ENNReal.ofReal z.2 else 0) :=
    Measurable.ite (measurableSet_lt (measurable_fst.const_mul γ) measurable_snd)
      measurable_snd.ennreal_ofReal measurable_const
  have h1 := (aemeasurable_prod_norm hf hG (volume.restrict (Ioi (0 : ℝ)))).lintegral_prod_right'
  refine (h1.congr (ae_of_all _ fun s ↦ ?_)).mul
    (Measurable.ennreal_ofReal (measurable_id.pow_const q)).aemeasurable
  change (∫⁻ x, if γ * s < ‖f x‖ then ENNReal.ofReal ‖f x‖ else 0) =
    ∫⁻ x, if γ * s < ‖f x‖ then ‖f x‖ₑ else 0
  simp_rw [ofReal_norm]

/-- The Marcinkiewicz bound in integral form:
`∫ |T f|^p ≤ p (2 A₁ / (p - 1) + (2 A_r)^r / (r - p)) ∫ |f|^p` for `1 < p < r`. -/
private theorem marcinkiewicz_weak11_strong_lintegral {p r A₁ Ar : ℝ} (hp : 1 < p) (hpr : p < r)
    (hA₁ : 0 ≤ A₁) (hAr : 0 ≤ Ar)
    (T : (En n → ℂ) → (En n → ℂ))
    (hT : ∀ f, BoundedCompactSupport f → AEStronglyMeasurable (T f) volume)
    (hsub : ∀ f g, BoundedCompactSupport f → BoundedCompactSupport g →
      ∀ᵐ x ∂volume, ‖T (f + g) x‖ ≤ ‖T f x‖ + ‖T g x‖)
    (hweak : ∀ f, BoundedCompactSupport f → ∀ t : ℝ, 0 < t →
      volume {x | t < ‖T f x‖} ≤ ENNReal.ofReal (A₁ / t) * eLpNorm f 1 volume)
    (hstrong : ∀ f, BoundedCompactSupport f → eLpNorm (T f) (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal Ar * eLpNorm f (ENNReal.ofReal r) volume)
    {f : En n → ℂ} (hf : BoundedCompactSupport f) :
    ∫⁻ x, ‖T f x‖ₑ ^ p ≤
      ENNReal.ofReal (p * (2 * A₁ / (p - 1) + (2 * Ar) ^ r / (r - p))) * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have hr : 0 < r := by linarith
  rw [lintegral_enorm_rpow_eq_layercake (hT f hf) hp0]
  set Ia : ℝ → ℝ≥0∞ := fun s ↦ (∫⁻ x, (if 1 * s < ‖f x‖ then ‖f x‖ₑ else 0)) *
    ENNReal.ofReal (s ^ (p - 2)) with hIa
  set Ib : ℝ → ℝ≥0∞ := fun s ↦ (∫⁻ x, (if s < ‖f x‖ then 0 else ‖f x‖ₑ ^ r)) *
    ENNReal.ofReal (s ^ (p - 1 - r)) with hIb
  have hbound : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      volume {x | s < ‖T f x‖} * ENNReal.ofReal (s ^ (p - 1)) ≤
        ENNReal.ofReal (2 * A₁) * Ia s + ENNReal.ofReal ((2 * Ar) ^ r) * Ib s := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s (hs : 0 < s) ↦ ?_)
    have h := meas_lt_T_le_weak_add_strong hr hAr T hT hsub hweak hstrong hf hs
    have e1 : ENNReal.ofReal (2 * A₁ / s) * ENNReal.ofReal (s ^ (p - 1)) =
        ENNReal.ofReal (2 * A₁) * ENNReal.ofReal (s ^ (p - 2)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hs, Real.rpow_one]
      field_simp
    have e2 : ENNReal.ofReal ((2 * Ar) ^ r * s ^ (-r)) * ENNReal.ofReal (s ^ (p - 1)) =
        ENNReal.ofReal ((2 * Ar) ^ r) * ENNReal.ofReal (s ^ (p - 1 - r)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show p - 1 - r = -r + (p - 1) by ring, Real.rpow_add hs]
      ring
    calc volume {x | s < ‖T f x‖} * ENNReal.ofReal (s ^ (p - 1))
        ≤ (ENNReal.ofReal (2 * A₁ / s) * (∫⁻ x, (if s < ‖f x‖ then ‖f x‖ₑ else 0)) +
            ENNReal.ofReal ((2 * Ar) ^ r * s ^ (-r)) *
              ∫⁻ x, (if s < ‖f x‖ then 0 else ‖f x‖ₑ ^ r)) * ENNReal.ofReal (s ^ (p - 1)) := by
          gcongr
      _ = ENNReal.ofReal (2 * A₁) * Ia s + ENNReal.ofReal ((2 * Ar) ^ r) * Ib s := by
          simp only [hIa, hIb, one_mul]
          rw [add_mul, mul_right_comm (ENNReal.ofReal (2 * A₁ / s)), e1,
            mul_right_comm (ENNReal.ofReal ((2 * Ar) ^ r * s ^ (-r))), e2]
          ring
  have hIa_m : AEMeasurable Ia (volume.restrict (Ioi (0 : ℝ))) :=
    marcinkiewicz_weak11_strong_lintegral_aux hf.aesm 1 (p - 2)
  calc ENNReal.ofReal p * ∫⁻ s in Ioi 0, volume {x | s < ‖T f x‖} * ENNReal.ofReal (s ^ (p - 1))
      ≤ ENNReal.ofReal p * ∫⁻ s in Ioi 0,
          (ENNReal.ofReal (2 * A₁) * Ia s + ENNReal.ofReal ((2 * Ar) ^ r) * Ib s) :=
        mul_le_mul_right (lintegral_mono_ae hbound) _
    _ = ENNReal.ofReal p * (ENNReal.ofReal (2 * A₁) *
          (ENNReal.ofReal (1 ^ (1 - p) / (p - 1)) * ∫⁻ x, ‖f x‖ₑ ^ p) +
          ENNReal.ofReal ((2 * Ar) ^ r) * (ENNReal.ofReal (1 / (r - p)) * ∫⁻ x, ‖f x‖ₑ ^ p)) := by
        rw [lintegral_add_left' (hIa_m.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp only [hIa, hIb]
        rw [lintegral_lintegral_cutAbove hf.aesm hp one_pos,
          lintegral_lintegral_cutBelow hf.aesm hp hpr]
    _ = ENNReal.ofReal (p * (2 * A₁ / (p - 1) + (2 * Ar) ^ r / (r - p))) * ∫⁻ x, ‖f x‖ₑ ^ p := by
        rw [Real.one_rpow, ← mul_assoc (ENNReal.ofReal (2 * A₁)),
          ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * A₁),
          ← mul_assoc (ENNReal.ofReal ((2 * Ar) ^ r)),
          ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 * Ar) ^ r), ← add_mul,
          ← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ 2 * A₁ * (1 / (p - 1)))
            (by positivity : (0 : ℝ) ≤ (2 * Ar) ^ r * (1 / (r - p))),
          ← mul_assoc, ← ENNReal.ofReal_mul hp0.le]
        simp only [mul_one_div]

/-- Marcinkiewicz interpolation between weak type `(1, 1)` and strong type `(r, r)`: there is a
constant `C`, depending on `p`, `r`, `A₁` and `A_r`, such that every such sublinear operator is
bounded on `L^p` with constant `C` for `1 < p < r`. -/
theorem marcinkiewicz_weak11_strong (n : ℕ) (p r A₁ Ar : ℝ) (hp : 1 < p) (hpr : p < r)
    (hA₁ : 0 ≤ A₁) (hAr : 0 ≤ Ar) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : (En n → ℂ) → (En n → ℂ)),
      (∀ f, BoundedCompactSupport f → AEStronglyMeasurable (T f) volume) →
      (∀ f g, BoundedCompactSupport f → BoundedCompactSupport g →
        ∀ᵐ x ∂volume, ‖T (f + g) x‖ ≤ ‖T f x‖ + ‖T g x‖) →
      (∀ f, BoundedCompactSupport f → ∀ t : ℝ, 0 < t →
          volume {x | t < ‖T f x‖} ≤ ENNReal.ofReal (A₁ / t) * eLpNorm f 1 volume) →
      (∀ f, BoundedCompactSupport f → eLpNorm (T f) (ENNReal.ofReal r) volume ≤
        ENNReal.ofReal Ar * eLpNorm f (ENNReal.ofReal r) volume) →
      ∀ f, BoundedCompactSupport f → eLpNorm (T f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  refine ⟨(p * (2 * A₁ / (p - 1) + (2 * Ar) ^ r / (r - p))) ^ (1 / p), by positivity, ?_⟩
  intro T hT hsub hweak hstrong f hf
  exact eLpNorm_le_of_lintegral_rpow_le hp0 (by positivity)
    (marcinkiewicz_weak11_strong_lintegral hp hpr hA₁ hAr T hT hsub hweak hstrong hf)
    (hT f hf) hf.aesm

end BoussinesqBlowup.Lit.CalderonZygmund
