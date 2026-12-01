/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

public import BoussinesqBlowup.Lit.CalderonZygmund.CZCore.Defs

/-!
# Basic facts about convolution operators

Closure properties of the class `BoundedCompactSupport` of bounded compactly supported functions,
integrability, linearity and measurability of the convolution `kop K f`, the bound
`|K * f|_{L^p} ≤ |K|_{L^1} |f|_{L^p}` for an integrable kernel (`kop_Lp_of_integrable`), the adjoint
identity `⟨K * f, g⟩ = ⟨f, kadj K * g⟩` (`kop_adjoint`), and integrability of truncated kernels.
-/

public section

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal Convolution

noncomputable section

namespace BoussinesqBlowup.Lit.CalderonZygmund

variable {n : ℕ}

/-- The sum of two bounded compactly supported functions is one. -/
theorem BoundedCompactSupport.add {f g : En n → ℂ} (hf : BoundedCompactSupport f)
    (hg : BoundedCompactSupport g) : BoundedCompactSupport (f + g) := by
  obtain ⟨Mf, hMf⟩ := hf.bdd
  obtain ⟨Mg, hMg⟩ := hg.bdd
  exact ⟨hf.aesm.add hg.aesm,
    ⟨Mf + Mg, fun x ↦ (norm_add_le _ _).trans (add_le_add (hMf x) (hMg x))⟩, hf.cpt.add hg.cpt⟩

/-- The difference of two bounded compactly supported functions is one. -/
theorem BoundedCompactSupport.sub {f g : En n → ℂ} (hf : BoundedCompactSupport f)
    (hg : BoundedCompactSupport g) : BoundedCompactSupport (f - g) := by
  obtain ⟨Mf, hMf⟩ := hf.bdd
  obtain ⟨Mg, hMg⟩ := hg.bdd
  exact ⟨hf.aesm.sub hg.aesm,
    ⟨Mf + Mg, fun x ↦ (norm_sub_le _ _).trans (add_le_add (hMf x) (hMg x))⟩, hf.cpt.sub hg.cpt⟩

/-- The restriction of a bounded compactly supported function to a measurable set is one. -/
theorem BoundedCompactSupport.indicator {f : En n → ℂ} (hf : BoundedCompactSupport f)
    {S : Set (En n)} (hS : MeasurableSet S) :
    BoundedCompactSupport (S.indicator f) := by
  obtain ⟨M, hM⟩ := hf.bdd
  refine ⟨hf.aesm.indicator hS, ⟨M, fun x ↦ (norm_indicator_le_norm_self f x).trans (hM x)⟩,
    hf.cpt.mono ?_⟩
  rw [Set.support_indicator]
  exact Set.inter_subset_right

/-- A bounded compactly supported function lies in every `L^p`. -/
theorem BoundedCompactSupport.memLp {f : En n → ℂ} (hf : BoundedCompactSupport f) (p : ℝ≥0∞) :
    MemLp f p volume := by
  obtain ⟨M, hM⟩ := hf.bdd
  exact hf.cpt.memLp_of_bound hf.aesm M (Filter.Eventually.of_forall hM)

/-- A bounded compactly supported function is integrable. -/
theorem BoundedCompactSupport.integrable {f : En n → ℂ} (hf : BoundedCompactSupport f) :
    Integrable f volume := by
  exact memLp_one_iff_integrable.mp (hf.memLp 1)

/-- A smooth compactly supported function is bounded and compactly supported. -/
theorem BoundedCompactSupport.of_contDiff {f : En n → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    BoundedCompactSupport f := by
  exact ⟨hf.continuous.aestronglyMeasurable, hc.exists_bound_of_continuous hf.continuous, hc⟩

/-- For a locally integrable kernel and a bounded compactly supported `f`, the integrand of the
convolution is integrable at every point. -/
private theorem kop_integrable {K f : En n → ℂ} (hK : LocallyIntegrable K volume)
    (hf : BoundedCompactSupport f) (x : En n) :
    Integrable (fun z ↦ K z * f (x - z)) volume := by
  obtain ⟨M, hM⟩ := hf.bdd
  have hsc : IsCompact ((fun y : En n ↦ x - y) '' tsupport f) :=
    hf.cpt.isCompact.image (continuous_const.sub continuous_id)
  have hKs : IntegrableOn K ((fun y : En n ↦ x - y) '' tsupport f) volume :=
    hK.integrableOn_isCompact hsc
  have hsupp : Function.support (fun z ↦ K z * f (x - z)) ⊆
      (fun y : En n ↦ x - y) '' tsupport f := by
    intro z hz
    have hfz : f (x - z) ≠ 0 := fun h ↦ hz (by simp [h])
    exact ⟨x - z, subset_tsupport _ hfz, by simp⟩
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  have hfm : AEStronglyMeasurable (fun z : En n ↦ f (x - z)) volume :=
    hf.aesm.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  exact hKs.mul_bdd hfm.restrict (Filter.Eventually.of_forall fun z ↦ hM (x - z))

/-- The convolution with the shift on the kernel: `kop K f x = ∫ K (x - y) f y dy`. -/
theorem kop_apply' (K f : En n → ℂ) (x : En n) :
    kop K f x = ∫ y, K (x - y) * f y := by
  rw [kop_apply, ← integral_sub_left_eq_self (fun z ↦ K z * f (x - z)) volume x]
  simp only [sub_sub_cancel]

/-- The convolution is additive in the function. -/
theorem kop_add {K f g : En n → ℂ} (hK : LocallyIntegrable K volume) (hf : BoundedCompactSupport f)
    (hg : BoundedCompactSupport g)
    (x : En n) : kop K (f + g) x = kop K f x + kop K g x := by
  rw [kop_apply, kop_apply, kop_apply,
      ← integral_add (kop_integrable hK hf x) (kop_integrable hK hg x)]
  simp only [Pi.add_apply, mul_add]

/-- The convolution commutes with scalar multiples of the function. -/
theorem kop_smul {K f : En n → ℂ} (c : ℂ) (x : En n) : kop K (c • f) x = c * kop K f x := by
  rw [kop_apply, kop_apply, ← integral_const_mul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm c]

/-- The convolution is additive in the kernel. -/
theorem kop_add_kernel {K₁ K₂ f : En n → ℂ} (h₁ : LocallyIntegrable K₁ volume)
    (h₂ : LocallyIntegrable K₂ volume) (hf : BoundedCompactSupport f) (x : En n) :
    kop (K₁ + K₂) f x = kop K₁ f x + kop K₂ f x := by
  rw [kop_apply, kop_apply, kop_apply,
      ← integral_add (kop_integrable h₁ hf x) (kop_integrable h₂ hf x)]
  simp only [Pi.add_apply, add_mul]

/-- The convolution of two a.e. strongly measurable functions is a.e. strongly measurable. -/
theorem kop_aestronglyMeasurable_of_aesm {K f : En n → ℂ} (hK : AEStronglyMeasurable K volume)
    (hf : AEStronglyMeasurable f volume) : AEStronglyMeasurable (kop K f) volume := by
  have h := (hK.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hf).integral_prod_right'
  have e : kop K f = fun x ↦ ∫ y, K y * f (x - y) := funext (kop_apply K f)
  rw [e]
  simpa only [ContinuousLinearMap.mul_apply'] using h

/-- The convolution of a locally integrable kernel with a bounded compactly supported function is
a.e. strongly measurable. -/
theorem kop_aestronglyMeasurable {K f : En n → ℂ} (hK : LocallyIntegrable K volume)
    (hf : BoundedCompactSupport f) :
    AEStronglyMeasurable (kop K f) volume :=
  kop_aestronglyMeasurable_of_aesm hK.aestronglyMeasurable hf.aesm

/-- `|K * f (x)| ≤ ∫ |K z| |f (x - z)| dz`. -/
private theorem kop_L2_of_integrable_aux1 {K f : En n → ℂ} (x : En n) :
    ‖kop K f x‖ₑ ≤ ∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ := by
  rw [kop_apply]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  simp only [eNorm_mul]

/-- Hölder's inequality for the convolution at one point:
`|K * f (x)|^r ≤ (∫ |K|)^(r - 1) ∫ |K z| |f (x - z)|^r dz` for `r ≥ 1`. -/
private theorem kop_L2_of_integrable_aux2 {K f : En n → ℂ} (hK : AEStronglyMeasurable K volume)
    (hf : AEStronglyMeasurable f volume) (x : En n) {r : ℝ} (hr : 1 ≤ r) :
    ‖kop K f x‖ₑ ^ r ≤ (∫⁻ z, ‖K z‖ₑ) ^ (r - 1) * ∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ ^ r := by
  have hr0 : 0 < r := by linarith
  have h1 : (0 : ℝ) ≤ 1 - 1 / r := by
    rw [sub_nonneg, div_le_one hr0]; exact hr
  have h2 : (0 : ℝ) ≤ 1 / r := one_div_nonneg.mpr hr0.le
  have hfm : AEStronglyMeasurable (fun z : En n ↦ f (x - z)) volume :=
    hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have hF : AEMeasurable (fun z ↦ ‖K z‖ₑ) volume := hK.eNorm
  have hG : AEMeasurable (fun z ↦ ‖K z‖ₑ * ‖f (x - z)‖ₑ ^ r) volume :=
    hK.eNorm.mul (hfm.eNorm.pow_const r)
  have hH := ENNReal.lintegral_mul_norm_pow_le hF hG h1 h2 (by ring)
  have hint : ∀ z, ‖K z‖ₑ ^ (1 - 1 / r) * (‖K z‖ₑ * ‖f (x - z)‖ₑ ^ r) ^ (1 / r)
      = ‖K z‖ₑ * ‖f (x - z)‖ₑ := by
    intro z
    rw [ENNReal.mul_rpow_of_nonneg _ _ h2, ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne',
      ENNReal.rpow_one, ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ h1 h2, sub_add_cancel,
      ENNReal.rpow_one]
  simp only [hint] at hH
  calc ‖kop K f x‖ₑ ^ r ≤ (∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ) ^ r :=
        ENNReal.rpow_le_rpow (kop_L2_of_integrable_aux1 x) hr0.le
    _ ≤ ((∫⁻ z, ‖K z‖ₑ) ^ (1 - 1 / r) * (∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ ^ r) ^ (1 / r)) ^ r :=
        ENNReal.rpow_le_rpow hH hr0.le
    _ = (∫⁻ z, ‖K z‖ₑ) ^ (r - 1) * ∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ ^ r := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hr0.ne', ENNReal.rpow_one, sub_mul, one_mul,
          one_div_mul_cancel hr0.ne']

/-- Tonelli for the convolution: `∫∫ |K z| |f (x - z)|^r dz dx = (∫ |K|)(∫ |f|^r)`. -/
theorem kop_L2_of_integrable_aux3 {K f : En n → ℂ} (hK : AEStronglyMeasurable K volume)
    (hf : AEStronglyMeasurable f volume) (r : ℝ) :
    ∫⁻ x, ∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ ^ r = (∫⁻ z, ‖K z‖ₑ) * ∫⁻ y, ‖f y‖ₑ ^ r := by
  have hmeas : AEMeasurable (Function.uncurry fun (x z : En n) ↦ ‖K z‖ₑ * ‖f (x - z)‖ₑ ^ r)
      (volume.prod volume) := by
    have h1 : AEMeasurable (fun p : En n × En n ↦ ‖K p.2‖ₑ) (volume.prod volume) :=
      hK.eNorm.comp_snd
    have h2 : AEStronglyMeasurable (fun p : En n × En n ↦ f (p.1 - p.2)) (volume.prod volume) :=
      hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact h1.mul (h2.eNorm.pow_const r)
  rw [lintegral_lintegral_swap hmeas]
  have : ∀ z, ∫⁻ x, ‖K z‖ₑ * ‖f (x - z)‖ₑ ^ r = ‖K z‖ₑ * ∫⁻ y, ‖f y‖ₑ ^ r := by
    intro z
    rw [lintegral_const_mul' _ _ eNorm_ne_top, lintegral_sub_right_eq_self (fun y ↦ ‖f y‖ₑ ^ r) z]
  simp only [this]
  rw [lintegral_mul_const'' _ hK.eNorm]

/-- Young's inequality with an integrable kernel: `|K * f|_{L^p} ≤ |K|_{L^1} |f|_{L^p}` for `p ≥ 1`,
for any a.e. strongly measurable `f`. -/
theorem kop_L2_of_integrable_aux {K : En n → ℂ} (hK : Integrable K volume) {f : En n → ℂ}
    (hf : AEStronglyMeasurable f volume) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    eLpNorm (kop K f) p volume ≤ eLpNorm K 1 volume * eLpNorm f p volume := by
  have hkop := kop_aestronglyMeasurable_of_aesm hK.aestronglyMeasurable hf
  rw [eLpNorm_one_eq_lintegral_eNorm hK.aestronglyMeasurable]
  rcases eq_or_ne p ⊤ with rfl | hptop
  · rw [eLpNorm_exponent_top hkop, eLpNorm_exponent_top hf]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
    calc ‖kop K f x‖ₑ ≤ ∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ := kop_L2_of_integrable_aux1 x
      _ ≤ ∫⁻ z, ‖K z‖ₑ * eLpNormEssSup f volume := by
          refine lintegral_mono_ae ?_
          have h := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
            (ae_le_eLpNormEssSup (f := f) (μ := volume))
          filter_upwards [h] with z hz
          gcongr
      _ = (∫⁻ z, ‖K z‖ₑ) * eLpNormEssSup f volume :=
          lintegral_mul_const'' _ hK.aestronglyMeasurable.eNorm
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hr : 1 ≤ p.toReal := by
      have h := ENNReal.toReal_mono hptop hp
      simpa using h
    have hr0 : 0 < p.toReal := by linarith
    have h2 : (0 : ℝ) ≤ 1 / p.toReal := one_div_nonneg.mpr hr0.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hkop,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf]
    have hAtop : (∫⁻ z, ‖K z‖ₑ) ≠ ⊤ := (hasFiniteIntegral_iff_eNorm.mp hK.hasFiniteIntegral).ne
    have hArA : (∫⁻ z, ‖K z‖ₑ) ^ (p.toReal - 1) * (∫⁻ z, ‖K z‖ₑ) = (∫⁻ z, ‖K z‖ₑ) ^ p.toReal := by
      nth_rw 2 [← ENNReal.rpow_one (∫⁻ z, ‖K z‖ₑ)]
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]
    calc (∫⁻ x, ‖kop K f x‖ₑ ^ p.toReal) ^ (1 / p.toReal)
        ≤ (∫⁻ x, (∫⁻ z, ‖K z‖ₑ) ^ (p.toReal - 1) *
            ∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow (lintegral_mono fun x ↦
            kop_L2_of_integrable_aux2 hK.aestronglyMeasurable hf x hr) h2
      _ = ((∫⁻ z, ‖K z‖ₑ) ^ (p.toReal - 1) * ((∫⁻ z, ‖K z‖ₑ) * ∫⁻ y, ‖f y‖ₑ ^ p.toReal)) ^
            (1 / p.toReal) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hAtop),
            kop_L2_of_integrable_aux3 hK.aestronglyMeasurable hf p.toReal]
      _ = (∫⁻ z, ‖K z‖ₑ) * (∫⁻ y, ‖f y‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← mul_assoc, hArA, ENNReal.mul_rpow_of_nonneg _ _ h2, ← ENNReal.rpow_mul,
            mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

/-- Young's inequality `|K * f|_{L^p} ≤ |K|_{L^1} |f|_{L^p}` for bounded compactly supported `f`. -/
theorem kop_Lp_of_integrable {K : En n → ℂ} (hK : Integrable K volume) {f : En n → ℂ}
    (hf : BoundedCompactSupport f)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    eLpNorm (kop K f) p volume ≤ eLpNorm K 1 volume * eLpNorm f p volume := by
  exact kop_L2_of_integrable_aux hK hf.aesm p hp

/-- The adjoint of a locally integrable kernel is locally integrable. -/
theorem kadj_locallyIntegrable {K : En n → ℂ} (hK : LocallyIntegrable K volume) :
    LocallyIntegrable (kadj K) volume := by
  rw [MeasureTheory.locallyIntegrable_iff]
  intro k hk
  open scoped Pointwise in
  have h1 : IntegrableOn K (-k) volume := hK.integrableOn_isCompact hk.neg
  have h2 : IntegrableOn (fun z ↦ K (-z)) k volume := by
    simpa only [neg_neg] using h1.comp_neg
  refine Integrable.mono h2
    (Complex.continuous_conj.comp_aestronglyMeasurable h2.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun z ↦ by simp [kadj]

/-- Taking the adjoint kernel twice gives the kernel back. -/
theorem kadj_kadj (K : En n → ℂ) : kadj (kadj K) = K := by
  funext z
  simp [kadj]

/-- The integrand of the adjoint identity is integrable on the product. -/
private theorem kop_adjoint_aux {K f g : En n → ℂ} (hK : LocallyIntegrable K volume)
    (hf : BoundedCompactSupport f)
    (hg : BoundedCompactSupport g) :
    Integrable (Function.uncurry fun (x y : En n) ↦ K (x - y) * f y * starRingEnd ℂ (g x))
      (volume.prod volume) := by
  obtain ⟨Mf, hMf⟩ := hf.bdd
  obtain ⟨Mg, hMg⟩ := hg.bdd
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf 0)
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0)
  have hC : IsCompact ((fun p : En n × En n ↦ p.1 - p.2) '' (tsupport g ×ˢ tsupport f)) :=
    (hg.cpt.isCompact.prod hf.cpt.isCompact).image continuous_sub
  have hKC : Integrable
      (((fun p : En n × En n ↦ p.1 - p.2) '' (tsupport g ×ˢ tsupport f)).indicator K) volume :=
    (integrable_indicator_iff hC.measurableSet).mpr (hK.integrableOn_isCompact hC)
  have hS : Integrable ((tsupport f).indicator fun _ ↦ (1 : ℝ)) volume :=
    (integrable_indicator_iff hf.cpt.isCompact.measurableSet).mpr
      (integrableOn_const (hf.cpt.isCompact.measure_lt_top).ne)
  have hdom := hS.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hKC.norm
  refine (hdom.const_mul (Mf * Mg)).mono' ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
  · have h1 : AEStronglyMeasurable (fun p : En n × En n ↦ K (p.1 - p.2)) (volume.prod volume) :=
      hK.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    have h2 : AEStronglyMeasurable (fun p : En n × En n ↦ f p.2) (volume.prod volume) :=
      hf.aesm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have h3 : AEStronglyMeasurable (fun p : En n × En n ↦ starRingEnd ℂ (g p.1))
        (volume.prod volume) :=
      Complex.continuous_conj.comp_aestronglyMeasurable
        (hg.aesm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    exact (h1.mul h2).mul h3
  · obtain ⟨x, y⟩ := p
    simp only [Function.uncurry_apply_pair, ContinuousLinearMap.mul_apply', norm_mul,
      RCLike.norm_conj]
    have hrhs : 0 ≤ Mf * Mg * ((tsupport f).indicator (fun _ ↦ (1 : ℝ)) y *
        ‖((fun p : En n × En n ↦ p.1 - p.2) '' (tsupport g ×ˢ tsupport f)).indicator K
          (x - y)‖) :=
      mul_nonneg (mul_nonneg hMf0 hMg0)
        (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (norm_nonneg _))
    by_cases hy : y ∈ tsupport f
    · by_cases hx : x ∈ tsupport g
      · have hxy : x - y ∈ (fun p : En n × En n ↦ p.1 - p.2) '' (tsupport g ×ˢ tsupport f) :=
          ⟨(x, y), ⟨hx, hy⟩, rfl⟩
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hxy, one_mul]
        calc ‖K (x - y)‖ * ‖f y‖ * ‖g x‖ ≤ ‖K (x - y)‖ * Mf * Mg :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hMf y) (norm_nonneg _)) (hMg x)
                (norm_nonneg _) (mul_nonneg (norm_nonneg _) hMf0)
          _ = Mf * Mg * ‖K (x - y)‖ := by ring
      · have h0 : g x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [h0, norm_zero, mul_zero]
        exact hrhs
    · have h0 : f y = 0 := image_eq_zero_of_notMem_tsupport hy
      rw [h0, norm_zero, mul_zero, zero_mul]
      exact hrhs

/-- The adjoint identity `∫ (K * f) conj g = ∫ f conj (kadj K * g)` for a locally integrable kernel
and bounded compactly supported `f` and `g`. -/
theorem kop_adjoint {K f g : En n → ℂ} (hK : LocallyIntegrable K volume)
    (hf : BoundedCompactSupport f) (hg : BoundedCompactSupport g) :
    ∫ x, kop K f x * starRingEnd ℂ (g x) = ∫ y, f y * starRingEnd ℂ (kop (kadj K) g y) := by
  have hL : ∀ x, kop K f x * starRingEnd ℂ (g x) =
      ∫ y, K (x - y) * f y * starRingEnd ℂ (g x) := by
    intro x
    rw [kop_apply', ← integral_mul_const]
  have hR : ∀ y, f y * starRingEnd ℂ (kop (kadj K) g y) =
      ∫ x, K (x - y) * f y * starRingEnd ℂ (g x) := by
    intro y
    rw [kop_apply', ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [kadj, map_mul, neg_sub, Complex.conj_conj]
    ring
  simp_rw [hL, hR]
  exact integral_integral_swap (kop_adjoint_aux hK hf hg)

/-- A measurable kernel bounded on the shell `ε < |z| < R` has integrable truncation. -/
theorem truncate_integrable {K : En n → ℂ} (hK : AEStronglyMeasurable K volume) {ε R : ℝ}
    (M : ℝ) (hM : ∀ z : En n, ε < ‖z‖ → ‖z‖ < R → ‖K z‖ ≤ M) :
    Integrable (truncate K ε R) volume := by
  have hA : MeasurableSet {z : En n | ε < ‖z‖ ∧ ‖z‖ < R} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have heq : truncate K ε R = {z : En n | ε < ‖z‖ ∧ ‖z‖ < R}.indicator K := by
    funext z
    simp only [truncate, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [heq, integrable_indicator_iff hA]
  have hfin : volume {z : En n | ε < ‖z‖ ∧ ‖z‖ < R} < ⊤ := by
    refine lt_of_le_of_lt (measure_mono ?_) (measure_ball_lt_top (μ := volume)
        (x := (0 : En n)) (r := R))
    intro z hz
    simpa [Metric.mem_ball, dist_zero_right] using hz.2
  refine Measure.integrableOn_of_bounded hfin.ne hK (M := M) ?_
  exact (ae_restrict_iff' hA).mpr (Filter.Eventually.of_forall fun z hz ↦ hM z hz.1 hz.2)

end BoussinesqBlowup.Lit.CalderonZygmund
