/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

public import BoussinesqBlowup.Lit.CalderonZygmund.CZCore.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Convolution with an integrable kernel on `L^2`

For an integrable kernel `K`, convolution is a bounded operator `convL2 K` on `L^2` with norm at
most `|K|_{L^1}`. Its adjoint is convolution with `kadj K` (`adjoint_convL2`), composition is
convolution with `K₁ * K₂` (`convL2_comp`), and sums of kernels give sums of operators. A norm
bound on `convL2` gives the `L2Bound` of the kernel (`l2Bound_of_convL2`), which is how the
Cotlar-Stein lemma reaches the truncated kernels.
-/

public section

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal Convolution

noncomputable section

namespace BoussinesqBlowup.Lit.CalderonZygmund

variable {n : ℕ}

/-- The adjoint of an integrable kernel is integrable. -/
theorem kadj_integrable {K : En n → ℂ} (hK : Integrable K volume) : Integrable (kadj K) volume := by
  have hneg : Integrable (fun z : En n ↦ K (-z)) volume := hK.comp_neg
  refine hneg.norm.mono' ?_ (Eventually.of_forall fun z ↦ ?_)
  · exact Complex.continuous_conj.comp_aestronglyMeasurable hneg.aestronglyMeasurable
  · simp only [kadj, RCLike.norm_conj, le_refl]

/-- The convolution depends only on the a.e. class of the function. -/
private theorem kop_congr_ae {K f f' : En n → ℂ} (h : f =ᵐ[volume] f') :
    kop K f = kop K f' := by
  funext x
  rw [kop_apply, kop_apply]
  refine integral_congr_ae ?_
  have h' := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [h'] with z hz
  simp only [Function.comp] at hz
  rw [hz]

/-- Cauchy-Schwarz for the convolution of `‖f‖ₑ` with a weight `w`. -/
private theorem sq_lintegral_mul_enorm_le {w : En n → ℝ≥0∞} {f : En n → ℂ}
    (hw : AEMeasurable w volume) (hf : AEStronglyMeasurable f volume) (x : En n) :
    (∫⁻ z, w z * ‖f (x - z)‖ₑ) ^ 2 ≤ (∫⁻ z, w z) * ∫⁻ z, w z * ‖f (x - z)‖ₑ ^ 2 := by
  have h1 : (0 : ℝ) ≤ 1 - 1 / 2 := by norm_num
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hfm : AEStronglyMeasurable (fun z : En n ↦ f (x - z)) volume :=
    hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have hG : AEMeasurable (fun z ↦ w z * ‖f (x - z)‖ₑ ^ (2 : ℝ)) volume :=
    hw.mul (hfm.eNorm.pow_const _)
  have hH := ENNReal.lintegral_mul_norm_pow_le hw hG h1 h2 (by ring)
  have hint : ∀ z, w z ^ (1 - 1 / 2 : ℝ) * (w z * ‖f (x - z)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      = w z * ‖f (x - z)‖ₑ := by
    intro z
    rw [ENNReal.mul_rpow_of_nonneg _ _ h2, ← ENNReal.rpow_mul,
        show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.rpow_one, ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ h1 h2,
      show (1 - 1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
  simp only [hint] at hH
  have h3 := ENNReal.rpow_le_rpow hH (le_of_lt (two_pos : (0 : ℝ) < 2))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, show (1 - 1 / 2 : ℝ) * 2 = 1 by norm_num,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one,
      ENNReal.rpow_two] at h3
  simpa only [ENNReal.rpow_two] using h3

/-- `∫ (∫ |K z| |f (x - z)| dz)^2 dx ≤ (∫ |K|)^2 ∫ |f|^2`. -/
private theorem lintegral_lintegral_kop_enorm_sq_le {K f : En n → ℂ}
    (hK : AEStronglyMeasurable K volume) (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x, (∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ) ^ 2 ≤ (∫⁻ z, ‖K z‖ₑ) ^ 2 * ∫⁻ y, ‖f y‖ₑ ^ 2 := by
  have hmeas : AEMeasurable (Function.uncurry fun (x z : En n) ↦ ‖K z‖ₑ * ‖f (x - z)‖ₑ ^ 2)
      (volume.prod volume) := by
    have h1 : AEMeasurable (fun p : En n × En n ↦ ‖K p.2‖ₑ) (volume.prod volume) :=
      hK.eNorm.comp_snd
    have h2 : AEStronglyMeasurable (fun p : En n × En n ↦ f (p.1 - p.2)) (volume.prod volume) :=
      hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact h1.mul (h2.eNorm.pow_const _)
  have hmeas' : AEMeasurable (fun x : En n ↦ ∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ ^ 2) volume :=
    hmeas.lintegral_prod_right'
  calc ∫⁻ x, (∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ) ^ 2
      ≤ ∫⁻ x, (∫⁻ z, ‖K z‖ₑ) * ∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ ^ 2 :=
        lintegral_mono fun x ↦ sq_lintegral_mul_enorm_le hK.eNorm hf x
    _ = (∫⁻ z, ‖K z‖ₑ) * ∫⁻ x, ∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ ^ 2 :=
        lintegral_const_mul'' _ hmeas'
    _ = (∫⁻ z, ‖K z‖ₑ) * ∫⁻ x, ∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ ^ (2 : ℝ) := by norm_num
    _ = (∫⁻ z, ‖K z‖ₑ) ^ 2 * ∫⁻ y, ‖f y‖ₑ ^ 2 := by
        rw [kop_L2_of_integrable_aux3 hK hf 2, ← mul_assoc, sq]
        simp only [ENNReal.rpow_two]

/-- For an integrable kernel and `f ∈ L^2`, the integrand of the convolution is integrable at almost
every point. -/
private theorem ae_integrable_kop_integrand {K f : En n → ℂ} (hK : Integrable K volume)
    (hf : MemLp f 2 volume) :
    ∀ᵐ x ∂volume, Integrable (fun z ↦ K z * f (x - z)) volume := by
  have hKm := hK.aestronglyMeasurable
  have hfm := hf.aestronglyMeasurable
  have hint : ∫⁻ x, (∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ) ^ 2 ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_lintegral_kop_enorm_sq_le hKm hfm)
    refine ENNReal.mul_ne_top
      (ENNReal.pow_ne_top (hasFiniteIntegral_iff_eNorm.mp hK.hasFiniteIntegral).ne) ?_
    have h2 := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := (2 : ℝ≥0∞)) (f := f)
      (μ := volume) (by norm_num) (by norm_num) hf.eLpNorm_lt_top
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h2
    exact h2.ne
  have hmeas : AEMeasurable (fun x ↦ (∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ) ^ 2) volume := by
    have h1 : AEMeasurable (fun p : En n × En n ↦ ‖K p.2‖ₑ) (volume.prod volume) :=
      hKm.eNorm.comp_snd
    have h2 : AEStronglyMeasurable (fun p : En n × En n ↦ f (p.1 - p.2)) (volume.prod volume) :=
      hfm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact (h1.mul h2.eNorm).lintegral_prod_right'.pow_const 2
  filter_upwards [ae_lt_top' hmeas hint] with x hx
  have hlt : ∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ < ⊤ := by
    rw [ENNReal.pow_lt_top_iff] at hx
    exact hx.resolve_right two_ne_zero
  refine ⟨hKm.mul (hfm.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [eNorm_mul]
  exact hlt

/-- For an integrable kernel and `f ∈ L^2`, the convolution is in `L^2` with
`|K * f|_{L^2} ≤ |K|_{L^1} |f|_{L^2}`. -/
theorem memLp_two_kop {K : En n → ℂ} (hK : Integrable K volume) {f : En n → ℂ}
    (hf : MemLp f 2 volume) :
    MemLp (kop K f) 2 volume ∧ eLpNorm (kop K f) 2 volume ≤
      eLpNorm K 1 volume * eLpNorm f 2 volume := by
  have hbd := kop_L2_of_integrable_aux hK hf.aestronglyMeasurable 2 one_le_two
  refine ⟨?_, hbd⟩
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    (lt_of_le_of_lt hbd (ENNReal.mul_lt_top ?_ hf.eLpNorm_lt_top))
  exact (memLp_one_iff_integrable.2 hK).eLpNorm_lt_top

/-- The convolution is additive almost everywhere on `L^2`. -/
private theorem kop_add_ae {K f g : En n → ℂ} (hK : Integrable K volume) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : kop K (f + g) =ᵐ[volume] kop K f + kop K g := by
  filter_upwards [ae_integrable_kop_integrand hK hf,
      ae_integrable_kop_integrand hK hg] with x hfx hgx
  rw [Pi.add_apply, kop_apply, kop_apply, kop_apply, ← integral_add hfx hgx]
  congr 1
  funext z
  simp only [Pi.add_apply, mul_add]

/-- The convolution on `L^2` classes is additive. -/
theorem convL2_map_add {K : En n → ℂ} (hK : Integrable K volume)
    (f g : Lp ℂ 2 (volume : Measure (En n))) :
    (memLp_two_kop hK (Lp.memLp (f + g))).1.toLp (kop K ⇑(f + g)) =
      (memLp_two_kop hK (Lp.memLp f)).1.toLp (kop K f) +
        (memLp_two_kop hK (Lp.memLp g)).1.toLp (kop K g) := by
  rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff, kop_congr_ae (Lp.coeFn_add f g)]
  exact kop_add_ae hK (Lp.memLp f) (Lp.memLp g)

/-- The convolution on `L^2` classes commutes with scalar multiplication. -/
theorem convL2_map_smul {K : En n → ℂ} (hK : Integrable K volume) (c : ℂ)
    (f : Lp ℂ 2 (volume : Measure (En n))) :
    (memLp_two_kop hK (Lp.memLp (c • f))).1.toLp (kop K ⇑(c • f)) =
      c • (memLp_two_kop hK (Lp.memLp f)).1.toLp (kop K f) := by
  rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff, kop_congr_ae (Lp.coeFn_smul c f)]
  have hsm : kop K (c • ⇑f) = c • kop K ⇑f := by
    funext x
    rw [kop_smul, Pi.smul_apply, smul_eq_mul]
  rw [hsm]

/-- The convolution on `L^2` classes is bounded by `|K|_{L^1}`. -/
theorem convL2_bound {K : En n → ℂ} (hK : Integrable K volume)
    (f : Lp ℂ 2 (volume : Measure (En n))) :
    ‖(memLp_two_kop hK (Lp.memLp f)).1.toLp (kop K f)‖ ≤ (eLpNorm K 1 volume).toReal * ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (memLp_one_iff_integrable.2 hK).eLpNorm_ne_top (Lp.eLpNorm_ne_top f))
    (memLp_two_kop hK (Lp.memLp f)).2

/-- Convolution with an integrable kernel as a bounded operator on `L^2`. -/
def convL2 (K : En n → ℂ) (hK : Integrable K volume) :
    Lp ℂ 2 (volume : Measure (En n)) →L[ℂ] Lp ℂ 2 (volume : Measure (En n)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_two_kop hK (Lp.memLp f)).1.toLp (kop K f)
      map_add' := fun f g ↦ convL2_map_add hK f g
      map_smul' := fun c f ↦ convL2_map_smul hK c f }
    (eLpNorm K 1 volume).toReal (fun f ↦ convL2_bound hK f)

/-- `convL2 K f` agrees almost everywhere with the convolution `K * f`. -/
private theorem convL2_apply_ae {K : En n → ℂ} (hK : Integrable K volume)
    (f : Lp ℂ 2 (volume : Measure (En n))) :
    (convL2 K hK f : En n → ℂ) =ᵐ[volume] kop K f := by
  unfold convL2
  rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp (memLp_two_kop hK (Lp.memLp f)).1

/-- `|convL2 K| ≤ |K|_{L^1}`. -/
theorem norm_convL2_le {K : En n → ℂ} (hK : Integrable K volume) :
    ‖convL2 K hK‖ ≤ (eLpNorm K 1 volume).toReal := by
  unfold convL2
  exact LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

/-- An `L^2` function has finite `∫ |f|^2`. -/
private theorem integrable_kop_triple_aux {f : En n → ℂ} (hf : MemLp f 2 volume) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 < ⊤ := by
  have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hf.eLpNorm_lt_top
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using h

/-- The integrand `K (x - y) f y conj (g x)` of the adjoint identity is integrable on the product,
for integrable `K` and `f, g ∈ L^2`. -/
private theorem integrable_kop_triple {K f g : En n → ℂ} (hK : Integrable K volume)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun p : En n × En n ↦ K (p.1 - p.2) * f p.2 * starRingEnd ℂ (g p.1))
      (volume.prod volume) := by
  have hKm := hK.aestronglyMeasurable
  have hfm := hf.aestronglyMeasurable
  have hgm := hg.aestronglyMeasurable
  have hasm : AEStronglyMeasurable
      (fun p : En n × En n ↦ K (p.1 - p.2) * f p.2 * starRingEnd ℂ (g p.1))
        (volume.prod volume) := by
    refine ((hKm.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant volume volume)).mul
      (hfm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).mul ?_
    exact Complex.continuous_conj.comp_aestronglyMeasurable
      (hgm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  refine ⟨hasm, ?_⟩
  have hmeas : AEMeasurable (Function.uncurry fun (x z : En n) ↦ ‖K z‖ₑ * ‖f (x - z)‖ₑ)
      (volume.prod volume) := by
    have h1 : AEMeasurable (fun p : En n × En n ↦ ‖K p.2‖ₑ) (volume.prod volume) :=
      hKm.eNorm.comp_snd
    have h2 : AEStronglyMeasurable (fun p : En n × En n ↦ f (p.1 - p.2)) (volume.prod volume) :=
      hfm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact h1.mul h2.eNorm
  have hF : AEMeasurable (fun x : En n ↦ ∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ) volume :=
    hmeas.lintegral_prod_right'
  have hKfin : (∫⁻ z, ‖K z‖ₑ) < ⊤ := hasFiniteIntegral_iff_eNorm.mp hK.hasFiniteIntegral
  have hFsq : ∫⁻ x, (∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ) ^ 2 < ⊤ :=
    lt_of_le_of_lt (lintegral_lintegral_kop_enorm_sq_le hKm hfm)
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top hKfin) (integrable_kop_triple_aux hf))
  have hg2 : ∫⁻ x, ‖g x‖ₑ ^ 2 < ⊤ := integrable_kop_triple_aux hg
  unfold HasFiniteIntegral
  calc ∫⁻ p, ‖K (p.1 - p.2) * f p.2 * starRingEnd ℂ (g p.1)‖ₑ ∂(volume.prod volume)
      = ∫⁻ x, ∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ * ‖g x‖ₑ := by
        rw [lintegral_prod _ hasm.eNorm]
        simp only [eNorm_mul, RCLike.eNorm_conj]
    _ = ∫⁻ x, ‖g x‖ₑ * ∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ := by
        refine lintegral_congr fun x ↦ ?_
        rw [← lintegral_sub_left_eq_self (fun z ↦ ‖K z‖ₑ * ‖f (x - z)‖ₑ) x,
          ← lintegral_const_mul' _ _ eNorm_ne_top]
        refine lintegral_congr fun y ↦ ?_
        simp only [sub_sub_cancel]
        ring
    _ ≤ (∫⁻ x, ‖g x‖ₑ ^ 2) ^ (1 / (2 : ℝ)) *
          (∫⁻ x, (∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ) ^ 2) ^ (1 / (2 : ℝ)) := by
        have := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hgm.eNorm hF
        simpa only [Pi.mul_apply, ENNReal.rpow_two] using this
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hg2.ne)
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hFsq.ne)

/-- The adjoint identity `∫ (K * f) conj g = ∫ f conj (kadj K * g)` for integrable `K` and
`f, g ∈ L^2`. -/
private theorem integral_kop_mul_conj {K f g : En n → ℂ} (hK : Integrable K volume)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x, kop K f x * starRingEnd ℂ (g x) = ∫ y, f y * starRingEnd ℂ (kop (kadj K) g y) := by
  have htriple := integrable_kop_triple hK hf hg
  have hL : (fun x ↦ kop K f x * starRingEnd ℂ (g x)) =
      fun x ↦ ∫ y, K (x - y) * f y * starRingEnd ℂ (g x) := by
    funext x; rw [kop_apply', ← integral_mul_const]
  have hR : (fun y ↦ f y * starRingEnd ℂ (kop (kadj K) g y)) =
      fun y ↦ ∫ x, K (x - y) * f y * starRingEnd ℂ (g x) := by
    funext y
    rw [kop_apply', ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [kadj, neg_sub, map_mul, starRingEnd_self_apply]
    ring
  rw [hL, hR]
  exact integral_integral_swap htriple

/-- The adjoint of `convL2 K` is `convL2 (kadj K)`. -/
theorem adjoint_convL2 {K : En n → ℂ} (hK : Integrable K volume) :
    ContinuousLinearMap.adjoint (convL2 K hK) = convL2 (kadj K) (kadj_integrable hK) := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun φ ψ ↦ ?_
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply']
  have h1 : ∫ a, starRingEnd ℂ ((convL2 (kadj K) (kadj_integrable hK) φ) a) * ψ a =
      ∫ a, starRingEnd ℂ (kop (kadj K) φ a) * ψ a := by
    refine integral_congr_ae ?_
    filter_upwards [convL2_apply_ae (kadj_integrable hK) φ] with a ha
    rw [ha]
  have h2 : ∫ a, starRingEnd ℂ (φ a) * (convL2 K hK ψ) a =
      ∫ a, starRingEnd ℂ (φ a) * kop K ψ a := by
    refine integral_congr_ae ?_
    filter_upwards [convL2_apply_ae hK ψ] with a ha
    rw [ha]
  rw [h1, h2]
  have h3 := integral_kop_mul_conj hK (Lp.memLp ψ) (Lp.memLp φ)
  calc ∫ a, starRingEnd ℂ (kop (kadj K) φ a) * ψ a
      = ∫ a, ψ a * starRingEnd ℂ (kop (kadj K) φ a) := by cas
    _ = ∫ a, kop K ψ a * starRingEnd ℂ (φ a) := h3.symm
    _ = ∫ a, starRingEnd ℂ (φ a) * kop K ψ a := by cas

/-- Tonelli with a weight: `∫∫ w z |f (x - z)|^r dz dx = (∫ w)(∫ |f|^r)`. -/
private theorem kop_kop_ae_aux2 {w : En n → ℝ≥0∞} {f : En n → ℂ} (hw : AEMeasurable w volume)
    (hf : AEStronglyMeasurable f volume) (r : ℝ) :
    ∫⁻ x, ∫⁻ z, w z * ‖f (x - z)‖ₑ ^ r = (∫⁻ z, w z) * ∫⁻ y, ‖f y‖ₑ ^ r := by
  have hmeas : AEMeasurable (Function.uncurry fun (x z : En n) ↦ w z * ‖f (x - z)‖ₑ ^ r)
      (volume.prod volume) := by
    have h1 : AEMeasurable (fun p : En n × En n ↦ w p.2) (volume.prod volume) := hw.comp_snd
    have h2 : AEStronglyMeasurable (fun p : En n × En n ↦ f (p.1 - p.2)) (volume.prod volume) :=
      hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact h1.mul (h2.eNorm.pow_const r)
  rw [lintegral_lintegral_swap hmeas]
  have : ∀ z, ∫⁻ x, w z * ‖f (x - z)‖ₑ ^ r = w z * ∫⁻ y, ‖f y‖ₑ ^ r := by
    intro z
    have hm : AEMeasurable (fun x : En n ↦ ‖f (x - z)‖ₑ ^ r) volume :=
      (hf.comp_measurePreserving (measurePreserving_sub_right volume z)).eNorm.pow_const r
    rw [lintegral_const_mul'' _ hm, lintegral_sub_right_eq_self (fun y ↦ ‖f y‖ₑ ^ r) z]
  simp only [this]
  rw [lintegral_mul_const'' _ hw]

/-- For a weight of finite integral and `f ∈ L^2`, `∫ w z |f (x - z)| dz` is finite for almost every
`x`. -/
private theorem kop_kop_ae_aux3 {w : En n → ℝ≥0∞} {f : En n → ℂ} (hw : AEMeasurable w volume)
    (hwfin : ∫⁻ z, w z < ⊤) (hf : MemLp f 2 volume) :
    ∀ᵐ x ∂volume, ∫⁻ z, w z * ‖f (x - z)‖ₑ < ⊤ := by
  have hfm := hf.aestronglyMeasurable
  have hmeas : AEMeasurable (Function.uncurry fun (x z : En n) ↦ w z * ‖f (x - z)‖ₑ)
      (volume.prod volume) := by
    have h1 : AEMeasurable (fun p : En n × En n ↦ w p.2) (volume.prod volume) := hw.comp_snd
    have h2 : AEStronglyMeasurable (fun p : En n × En n ↦ f (p.1 - p.2)) (volume.prod volume) :=
      hfm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact h1.mul h2.eNorm
  have hΦ : AEMeasurable (fun x : En n ↦ ∫⁻ z, w z * ‖f (x - z)‖ₑ) volume :=
    hmeas.lintegral_prod_right'
  have hf2 : ∫⁻ x, ‖f x‖ₑ ^ 2 < ⊤ := by
    have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hf.eLpNorm_lt_top
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using h
  have hsq : ∫⁻ x, (∫⁻ z, w z * ‖f (x - z)‖ₑ) ^ 2 < ⊤ := by
    calc ∫⁻ x, (∫⁻ z, w z * ‖f (x - z)‖ₑ) ^ 2
        ≤ ∫⁻ x, (∫⁻ z, w z) * ∫⁻ z, w z * ‖f (x - z)‖ₑ ^ 2 :=
          lintegral_mono fun x ↦ sq_lintegral_mul_enorm_le hw hfm x
      _ = (∫⁻ z, w z) * ∫⁻ x, ∫⁻ z, w z * ‖f (x - z)‖ₑ ^ (2 : ℝ) := by
          rw [lintegral_const_mul' _ _ hwfin.ne]; simp only [ENNReal.rpow_two]
      _ = (∫⁻ z, w z) * ((∫⁻ z, w z) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) := by rw [kop_kop_ae_aux2 hw hfm 2]
      _ < ⊤ := by
          simp only [ENNReal.rpow_two]
          exact ENNReal.mul_lt_top hwfin (ENNReal.mul_lt_top hwfin hf2)
  filter_upwards [ae_lt_top' (hΦ.pow_const 2) hsq.ne] with x hx
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  simp [hc] at hx

/-- Associativity of convolution almost everywhere: `K₁ * (K₂ * f) = (K₁ * K₂) * f` for integrable
kernels and `f ∈ L^2`. -/
private theorem kop_kop_ae {K₁ K₂ f : En n → ℂ} (h₁ : Integrable K₁ volume)
    (h₂ : Integrable K₂ volume)
    (hf : MemLp f 2 volume) : ∀ᵐ x ∂volume, kop K₁ (kop K₂ f) x = kop (kop K₁ K₂) f x := by
  have hK₁m := h₁.aestronglyMeasurable
  have hK₂m := h₂.aestronglyMeasurable
  have hfm := hf.aestronglyMeasurable
  have hHprod : AEMeasurable (Function.uncurry fun (u z : En n) ↦ ‖K₁ z‖ₑ * ‖K₂ (u - z)‖ₑ)
      (volume.prod volume) := by
    have h1 : AEMeasurable (fun p : En n × En n ↦ ‖K₁ p.2‖ₑ) (volume.prod volume) :=
      hK₁m.eNorm.comp_snd
    have h2 : AEStronglyMeasurable (fun p : En n × En n ↦ K₂ (p.1 - p.2)) (volume.prod volume) :=
      hK₂m.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact h1.mul h2.eNorm
  have hH : AEMeasurable (fun u : En n ↦ ∫⁻ z, ‖K₁ z‖ₑ * ‖K₂ (u - z)‖ₑ) volume :=
    hHprod.lintegral_prod_right'
  have hHfin : ∫⁻ u, ∫⁻ z, ‖K₁ z‖ₑ * ‖K₂ (u - z)‖ₑ < ⊤ := by
    have h := kop_kop_ae_aux2 (w := fun z ↦ ‖K₁ z‖ₑ) hK₁m.eNorm hK₂m 1
    simp only [ENNReal.rpow_one] at h
    rw [h]
    exact ENNReal.mul_lt_top (hasFiniteIntegral_iff_eNorm.mp h₁.hasFiniteIntegral)
      (hasFiniteIntegral_iff_eNorm.mp h₂.hasFiniteIntegral)
  filter_upwards [kop_kop_ae_aux3 hH hHfin hf] with x hx
  have hFm : AEStronglyMeasurable
      (Function.uncurry fun (u z : En n) ↦ K₁ z * K₂ (u - z) * f (x - u)) (volume.prod volume) := by
    refine ((hK₁m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (hK₂m.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume))).mul ?_
    exact (hfm.comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have hFint : Integrable (Function.uncurry fun (u z : En n) ↦ K₁ z * K₂ (u - z) * f (x - u))
      (volume.prod volume) := by
    refine ⟨hFm, ?_⟩
    unfold HasFiniteIntegral
    calc ∫⁻ p, ‖Function.uncurry (fun (u z : En n) ↦ K₁ z * K₂ (u - z) * f (x - u)) p‖ₑ
          ∂(volume.prod volume)
        = ∫⁻ u, ∫⁻ z, ‖K₁ z‖ₑ * ‖K₂ (u - z)‖ₑ * ‖f (x - u)‖ₑ := by
          rw [lintegral_prod _ hFm.eNorm]
          simp only [Function.uncurry, eNorm_mul]
      _ = ∫⁻ u, (∫⁻ z, ‖K₁ z‖ₑ * ‖K₂ (u - z)‖ₑ) * ‖f (x - u)‖ₑ := by
          refine lintegral_congr fun u ↦ ?_
          rw [lintegral_mul_const' _ _ eNorm_ne_top]
      _ < ⊤ := hx
  calc kop K₁ (kop K₂ f) x
      = ∫ z, K₁ z * ∫ w, K₂ w * f (x - z - w) := by rfl
    _ = ∫ z, K₁ z * ∫ u, K₂ (u - z) * f (x - u) := by
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [← integral_sub_right_eq_self (fun w ↦ K₂ w * f (x - z - w)) z]
        simp only [sub_sub_sub_cancel_right]
    _ = ∫ z, ∫ u, K₁ z * K₂ (u - z) * f (x - u) := by
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [mul_assoc]
    _ = ∫ u, ∫ z, K₁ z * K₂ (u - z) * f (x - u) := (integral_integral_swap hFint).symm
    _ = ∫ u, (∫ z, K₁ z * K₂ (u - z)) * f (x - u) := by
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [← integral_mul_const]
    _ = kop (kop K₁ K₂) f x := by rfl

/-- The composition of convolution operators on `L^2` is convolution with `K₁ * K₂`. -/
theorem convL2_comp {K₁ K₂ : En n → ℂ} (h₁ : Integrable K₁ volume) (h₂ : Integrable K₂ volume) :
    (convL2 K₁ h₁).comp (convL2 K₂ h₂) =
      convL2 (K₁ ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure (En n))] K₂)
        (h₁.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) h₂) := by
  ext1 f
  rw [ContinuousLinearMap.comp_apply]
  apply Lp.ext
  have h2 := convL2_apply_ae h₂ f
  have hc : kop K₁ ⇑(convL2 K₂ h₂ f) = kop K₁ (kop K₂ f) := kop_congr_ae h2
  filter_upwards [convL2_apply_ae h₁ (convL2 K₂ h₂ f),
    convL2_apply_ae (K := K₁ ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure (En n))] K₂)
      (h₁.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) h₂) f, kop_kop_ae h₁ h₂ (Lp.memLp f)]
    with x hx1 hx12 hxk
  have hxk' : kop K₁ (kop K₂ f) x =
      kop (K₁ ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure (En n))] K₂) f x :=
    hxk
  rw [hx1, hc, hxk', hx12]

/-- A bound `B` on the norm of `convL2 K` is an `L2Bound` for `K`. -/
private theorem l2Bound_of_convL2 {K : En n → ℂ} (hK : Integrable K volume) {B : ℝ} (hB : 0 ≤ B)
    (h : ‖convL2 K hK‖ ≤ B) : L2Bound B K := by
  intro f hf
  have hf2 : MemLp f 2 volume := hf.memLp 2
  have hgf : ((hf2.toLp f : Lp ℂ 2 volume) : En n → ℂ) =ᵐ[volume] f := hf2.coeFn_toLp
  have h1 : eLpNorm (kop K f) 2 volume = eLpNorm (convL2 K hK (hf2.toLp f)) 2 volume := by
    refine eLpNorm_congr_ae ?_
    have h := convL2_apply_ae hK (hf2.toLp f)
    rw [kop_congr_ae hgf] at h
    exact h.symm
  have h2 : eLpNorm (convL2 K hK (hf2.toLp f)) 2 volume =
      ENNReal.ofReal ‖convL2 K hK (hf2.toLp f)‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have h3 : ‖convL2 K hK (hf2.toLp f)‖ ≤ B * ‖hf2.toLp f‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have h4 : ENNReal.ofReal ‖hf2.toLp f‖ = eLpNorm f 2 volume := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae hgf
  calc eLpNorm (kop K f) 2 volume = ENNReal.ofReal ‖convL2 K hK (hf2.toLp f)‖ := by rw [h1, h2]
    _ ≤ ENNReal.ofReal (B * ‖hf2.toLp f‖) := ENNReal.ofReal_le_ofReal h3
    _ = ENNReal.ofReal B * eLpNorm f 2 volume := by rw [ENNReal.ofReal_mul hB, h4]

/-- `convL2` is additive in the kernel. -/
private theorem convL2_add {K₁ K₂ : En n → ℂ} (h₁ : Integrable K₁ volume)
    (h₂ : Integrable K₂ volume) :
    convL2 (K₁ + K₂) (h₁.add h₂) = convL2 K₁ h₁ + convL2 K₂ h₂ := by
  ext1 f
  rw [add_apply]
  apply Lp.ext
  filter_upwards [convL2_apply_ae (h₁.add h₂) f, convL2_apply_ae h₁ f, convL2_apply_ae h₂ f,
    Lp.coeFn_add (convL2 K₁ h₁ f) (convL2 K₂ h₂ f),
    ae_integrable_kop_integrand h₁ (Lp.memLp f), ae_integrable_kop_integrand h₂ (Lp.memLp f)]
    with x hx12 hx1 hx2 hxadd hi1 hi2
  rw [hxadd, Pi.add_apply, hx1, hx2, hx12, kop_apply, kop_apply, kop_apply, ← integral_add hi1 hi2]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.add_apply, add_mul]

/-- `convL2` respects equality of kernels. -/
private theorem convL2_sum_aux {K K' : En n → ℂ} (hK : Integrable K volume)
    (hK' : Integrable K' volume)
    (h : K = K') : convL2 K hK = convL2 K' hK' := by grind

/-- `convL2` of a finite sum of kernels is the sum of the operators. -/
private theorem convL2_sum {ι : Type*} (s : Finset ι) (K : ι → En n → ℂ)
    (hK : ∀ i, Integrable (K i) volume) :
    convL2 (∑ i ∈ s, K i) (integrable_finsetSum' s fun i _ ↦ hK i) = ∑ i ∈ s,
      convL2 (K i) (hK i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty (f := fun i ↦ convL2 (K i) (hK i)),
      convL2_sum_aux _ (integrable_zero (En n) ℂ volume) Finset.sum_empty]
    ext1 f
    rw [zero_apply]
    apply Lp.ext
    filter_upwards [convL2_apply_ae (integrable_zero (En n) ℂ volume) f,
      Lp.coeFn_zero ℂ 2 (volume : Measure (En n))] with x hx h0
    rw [hx, h0, kop_apply]
    simp
  · intro a s ha ih
    rw [Finset.sum_insert (f := fun i ↦ convL2 (K i) (hK i)) ha,
      convL2_sum_aux _ ((hK a).add (integrable_finsetSum' s fun i _ ↦ hK i))
        (Finset.sum_insert (f := K) ha),
          convL2_add (hK a) (integrable_finsetSum' s fun i _ ↦ hK i), ih]

/-- A bound `B` on the norm of a finite sum of convolution operators is an `L2Bound` for the sum of
the kernels. -/
theorem l2Bound_sum_of_convL2 {ι : Type*} (s : Finset ι) (K : ι → En n → ℂ)
    (hK : ∀ i, Integrable (K i) volume) {B : ℝ} (hB : 0 ≤ B)
    (h : ‖∑ i ∈ s, convL2 (K i) (hK i)‖ ≤ B) : L2Bound B (∑ i ∈ s, K i) := by
  rw [← convL2_sum] at h
  exact l2Bound_of_convL2 _ hB h

end BoussinesqBlowup.Lit.CalderonZygmund
