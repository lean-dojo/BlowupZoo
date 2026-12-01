/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion

public import BoussinesqBlowup.Lit.CalderonZygmund.Bogovskii.Operator
public import BoussinesqBlowup.Lit.CalderonZygmund.CZCore.Homogeneous
import BoussinesqBlowup.Lit.CalderonZygmund.CZCore.WeakType
public import BoussinesqBlowup.Lit.CalderonZygmund.CZCore.Cutoff
import PDE.FDeriv.PartialDeriv.Energy
public import Mathlib.Analysis.Fourier.FourierTransform

/-!
# Kernels that vary with the point and their `L^p` bound

`VarKernel L R N` describes a kernel `N x z` that, for each `x`, is homogeneous of degree `-n` in
`z` with mean zero on spheres, depends smoothly on `x` and vanishes for `|x| > R`. Taking the
Fourier transform in `x` (`xFourier`), each frequency `ξ` gives a homogeneous kernel whose angular
part has size `O((1 + |ξ|)^(-(n+1)))` (`VarKernel.angularPart_xFourier`), and the truncated
operator `varTrunc` is an integral over `ξ` of fixed-kernel operators
(`VarKernel.varTrunc_eq_fourierInv`). Minkowski's inequality with `smoothTrunc_Lp_linear` gives the
bound `varKernel_Lp`, uniform in `ε`. Bogovskii's kernel is cut into `rayMoment`, `bogTop`, `bogCZ`
and `bogWeak`, with the truncated operators `bogTruncD`, `bogCZOp`, `bogWeakOp` and `bogBdry`,
whose bounds are proved in
`BoussinesqBlowup.Lit.CalderonZygmund.Bogovskii.VariableKernel.Splitting`.
-/

public section

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal Convolution FourierTransform RealInnerProductSpace

noncomputable section

namespace BoussinesqBlowup.Lit.CalderonZygmund

variable {n : ℕ}

/-- The derivative of a family homogeneous of degree `-d` in `z` is homogeneous of degree `-(d+1)`.
-/
theorem fderiv_of_homogeneous {X 𝔽 : Type*} [NormedAddCommGroup 𝔽] [NormedSpace ℝ 𝔽]
    {F : X → En n → 𝔽} {d : ℕ}
    (hdiff : ∀ x z, z ≠ 0 → DifferentiableAt ℝ (F x) z)
    (hhom : ∀ x z, z ≠ 0 → ∀ t : ℝ, 0 < t → F x (t • z) = (t ^ d)⁻¹ • F x z)
    (x : X) (z : En n) (hz : z ≠ 0) (t : ℝ) (ht : 0 < t) (v : En n) :
    fderiv ℝ (F x) (t • z) v = (t ^ (d + 1))⁻¹ • fderiv ℝ (F x) z v := by
  have htz : t • z ≠ 0 := smul_ne_zero ht.ne' hz
  have h1 : HasFDerivAt (fun w : En n ↦ F x (t • w))
      ((fderiv ℝ (F x) (t • z)).comp (t • ContinuousLinearMap.id ℝ (En n))) z :=
    (hdiff x (t • z) htz).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul t)
  have h2 : (fun w : En n ↦ F x (t • w)) =ᶠ[𝓝 z] fun w ↦ (t ^ d)⁻¹ • F x w := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact hhom x w hw t ht
  have h3 : HasFDerivAt (fun w : En n ↦ (t ^ d)⁻¹ • F x w) ((t ^ d)⁻¹ • fderiv ℝ (F x) z) z :=
    (hdiff x z hz).hasFDerivAt.const_smul _
  have h4 := h1.unique (h3.congr_of_eventuallyEq h2)
  have h5 := congrArg (fun L : En n →L[ℝ] 𝔽 ↦ L v) h4
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul] at h5
  calc fderiv ℝ (F x) (t • z) v = t⁻¹ • (t • fderiv ℝ (F x) (t • z) v) := by
        rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    _ = t⁻¹ • ((t ^ d)⁻¹ • fderiv ℝ (F x) z v) := by rw [h5]
    _ = (t ^ (d + 1))⁻¹ • fderiv ℝ (F x) z v := by rw [smul_smul, pow_succ, mul_inv, mul_comm]

/-- A family homogeneous of degree `-d` in `z` and continuous on `K × {z ≠ 0}`, with `K` compact, is
at most `C |z|^(-d)` there. -/
theorem norm_le_of_homogeneous {𝔽 : Type*} [NormedAddCommGroup 𝔽] [NormedSpace ℝ 𝔽]
    {F : En n → En n → 𝔽} {d : ℕ} {K : Set (En n)} (hK : IsCompact K)
    (hcont : ContinuousOn (Function.uncurry F) (K ×ˢ {z : En n | z ≠ 0}))
    (hhom : ∀ x z, z ≠ 0 → ∀ t : ℝ, 0 < t → F x (t • z) = (t ^ d)⁻¹ • F x z) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ z, z ≠ 0 → ‖F x z‖ ≤ C * (‖z‖ ^ d)⁻¹ := by
  have hsub : K ×ˢ sphere (0 : En n) 1 ⊆ K ×ˢ {z : En n | z ≠ 0} := by
    refine Set.prod_mono le_rfl fun z hz ↦ ?_
    simp only [mem_sphere_iff_norm, sub_zero] at hz
    intro h
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_sphere (0 : En n) 1)).exists_bound_of_continuousOn
    (hcont.mono hsub)
  refine ⟨max C 0, le_max_right _ _, fun x hx z hz ↦ ?_⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  set u : En n := ‖z‖⁻¹ • z with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn.ne']
  have hu0 : u ≠ 0 := by cas
  have hzu : ‖z‖ • u = z := by rw [hu, smul_smul, mul_inv_cancel₀ hzn.ne', one_smul]
  have hF : F x z = (‖z‖ ^ d)⁻¹ • F x u := by grind
  have hCu : ‖F x u‖ ≤ C := hC (x, u) ⟨hx, by simp [mem_sphere_iff_norm, hun]⟩
  rw [hF, norm_smul, norm_inv, norm_pow, norm_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right (hCu.trans (le_max_left _ _)) (by positivity)

/-- Young's inequality for real functions: `|∫ h (x - z) k z dz|_{L^p} ≤ |k|_{L^1} |h|_{L^p}`. -/
theorem eLpNorm_integral_mul_le_real {k h : En n → ℝ} (hk : Integrable k volume)
    (hh : BoundedCompactSupport (fun x ↦ (h x : ℂ))) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫ z, h (x - z) * k z) p volume ≤ eLpNorm k 1 volume * eLpNorm h p volume := by
  have h0 : ∀ x, kop (fun z ↦ (k z : ℂ)) (fun x ↦ (h x : ℂ)) x =
      ((∫ z, h (x - z) * k z : ℝ) : ℂ) := by
    intro x
    rw [kop_apply, ← integral_complex_ofReal]
    congr 1
    funext z
    push_cast
    ring
  have h1 : ∀ x, ‖∫ z, h (x - z) * k z‖ = ‖kop (fun z ↦ (k z : ℂ)) (fun x ↦ (h x : ℂ)) x‖ :=
    fun x ↦ by rw [h0, Complex.norm_real]
  have hkm : AEStronglyMeasurable (kop (fun z ↦ (k z : ℂ)) (fun x ↦ (h x : ℂ))) volume :=
    kop_aestronglyMeasurable hk.ofReal.locallyIntegrable hh
  have hm : AEStronglyMeasurable (fun x ↦ ∫ z, h (x - z) * k z) volume := by
    simpa only [h0, Complex.ofReal_re] using Complex.continuous_re.comp_aestronglyMeasurable hkm
  have hhm : AEStronglyMeasurable h volume :=
    Complex.continuous_re.comp_aestronglyMeasurable hh.aesm
  have h2 : eLpNorm (fun x ↦ ∫ z, h (x - z) * k z) p volume =
      eLpNorm (kop (fun z ↦ (k z : ℂ)) (fun x ↦ (h x : ℂ))) p volume :=
    eLpNorm_congr_norm_ae hm hkm (Eventually.of_forall h1)
  have h3 : eLpNorm (fun z ↦ (k z : ℂ)) 1 volume = eLpNorm k 1 volume :=
    eLpNorm_congr_norm_ae hk.ofReal.aestronglyMeasurable hk.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ Complex.norm_real _)
  have h4 : eLpNorm (fun x ↦ (h x : ℂ)) p volume = eLpNorm h p volume :=
    eLpNorm_congr_norm_ae hh.aesm hhm (Eventually.of_forall fun z ↦ Complex.norm_real _)
  rw [h2, ← h3, ← h4]
  exact kop_Lp_of_integrable hk.ofReal hh p hp

/-- The convolution is linear in the kernel for scalar multiples. -/
private theorem kop_smul_kernel (c : ℂ) (K f : En n → ℂ) (x : En n) :
    kop (c • K) f x = c * kop K f x := by
  rw [kop_apply, kop_apply, ← integral_const_mul]
  congr 1
  funext z
  simp [mul_assoc]

/-- A scalar multiple `c Ω` of an angular part is one with constant `|c| L`, and its homogeneous
kernel is `c homKer Ω`. -/
private theorem angularPart_smul {L : ℝ} {Ω : En n → ℂ} (hΩ : AngularPart L Ω) (c : ℂ) :
    AngularPart (‖c‖ * L) (c • Ω) ∧ homKer (c • Ω) = c • homKer Ω := by
  have hhom : homKer (c • Ω) = c • homKer Ω := by
    funext z
    simp only [homKer, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hS : IsOpen {z : En n | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  refine ⟨⟨hΩ.smooth.const_smul c, fun z hz ↦ ?_, fun z hz ↦ ?_, ?_⟩, hhom⟩
  · rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hΩ.bound z hz) (norm_nonneg _)
  · have hmem : z ∈ {z : En n | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} := by grind
    have hd : DifferentiableAt ℝ Ω z :=
      (hΩ.smooth.differentiableOn one_ne_zero z hmem).differentiableAt (hS.mem_nhds hmem)
    rw [fderiv_const_smul hd, norm_smul]
    exact mul_le_mul_of_nonneg_left (hΩ.dbound z hz) (norm_nonneg _)
  · rw [hhom]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, hΩ.meanZero, mul_zero]

/-- An angular part with constant zero has the zero kernel. -/
private theorem smoothTrunc_Lp_linear_aux_zero {Ω : En n → ℂ} (hΩ : AngularPart 0 Ω) :
    homKer Ω = 0 := by
  funext z
  unfold homKer
  split_ifs with hz
  · rfl
  · have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hun : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn.ne']
    have h0 : Ω (‖z‖⁻¹ • z) = 0 := norm_le_zero_iff.1 (hΩ.bound _ hun)
    rw [h0, zero_mul, Pi.zero_apply]

/-- Smooth truncation commutes with scalar multiples of the kernel. -/
private theorem smoothTrunc_Lp_linear_aux_smul (c : ℂ) (χ : En n → ℝ) (K : En n → ℂ) (ε R : ℝ) :
    smoothTruncate χ (c • K) ε R = c • smoothTruncate χ K ε R := by
  funext z
  simp only [smoothTruncate, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- The smooth truncations with `rcut` have `L^p` bounds linear in the constant `L` of the angular
part: `C₁ L` for every `AngularPart L Ω`. -/
private theorem smoothTrunc_Lp_linear (n : ℕ) (hn : 0 < n) (p : ℝ) (hp : 1 < p) :
    ∃ C₁, 0 ≤ C₁ ∧ ∀ (L : ℝ) (Ω : En n → ℂ), 0 ≤ L → AngularPart L Ω → ∀ ε R : ℝ, 0 < ε → ε < R →
      LpBound (ENNReal.ofReal p) (C₁ * L) (smoothTruncate rcut (homKer Ω) ε R) := by
  obtain ⟨C, hC0, hC⟩ := smoothTruncate_Lp_uniform n hn 1 p zero_le_one hp
  refine ⟨C, hC0, fun L Ω hL hΩ ε R hε hεR f hf ↦ ?_⟩
  rcases eq_or_lt_of_le hL with hL0 | hLpos
  · subst hL0
    rw [smoothTrunc_Lp_linear_aux_zero hΩ]
    have h0 : smoothTruncate rcut (0 : En n → ℂ) ε R = 0 := by
      funext z
      simp [smoothTruncate]
    rw [h0]
    have hk : kop (0 : En n → ℂ) f = 0 := by
      funext x
      simp [kop_apply]
    rw [hk, eLpNorm_zero]
    exact bot_le
  · set c : ℂ := ((L⁻¹ : ℝ) : ℂ) with hc
    have hcn : ‖c‖ * L = 1 := by cas
    obtain ⟨hΩ', hhom'⟩ := angularPart_smul hΩ c
    rw [hcn] at hΩ'
    have hbound := hC (c • Ω) hΩ' rcut rcut_contDiff.continuous (fun z hz ↦ rcut_eq_one_of_le hz)
      (fun z hz ↦ rcut_eq_zero_of_le hz) (fun z ↦ ⟨rcut_nonneg z, rcut_le_one z⟩) ε R hε hεR f hf
    rw [hhom', smoothTrunc_Lp_linear_aux_smul] at hbound
    have hK : smoothTruncate rcut (homKer Ω) ε R =
        (L : ℂ) • (c • smoothTruncate rcut (homKer Ω) ε R) := by
      rw [smul_smul, hc, ← Complex.ofReal_mul, mul_inv_cancel₀ hLpos.ne', Complex.ofReal_one,
        one_smul]
    have hkop : kop (smoothTruncate rcut (homKer Ω) ε R) f =
        (L : ℂ) • kop (c • smoothTruncate rcut (homKer Ω) ε R) f := by
      funext x
      rw [Pi.smul_apply, smul_eq_mul, ← kop_smul_kernel, ← hK]
    rw [hkop, eLpNorm_const_smul, ENNReal.ofReal_mul hC0, mul_comm (ENNReal.ofReal C),
      mul_assoc]
    have hLe : ‖(L : ℂ)‖ₑ = ENNReal.ofReal L := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
    rw [hLe]
    exact mul_le_mul_right hbound _

/-- Minkowski's integral inequality in `L^p`, proved by duality:
`|∫ Φ a dμ(a)|_{L^p} ≤ ∫ |Φ a|_{L^p} dμ(a)`. -/
private theorem eLpNorm_integral_le_lintegral_eLpNorm {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {p q : ℝ} (hpq : p.HolderConjugate q) (Φ : α → En n → ℂ)
    (hΦ : AEStronglyMeasurable (Function.uncurry Φ) (μ.prod volume))
    (hint : ∀ g : En n → ℂ, BoundedCompactSupport g →
      Integrable (fun w : α × En n ↦ Φ w.1 w.2 * starRingEnd ℂ (g w.2)) (μ.prod volume)) :
    eLpNorm (fun x ↦ ∫ a, Φ a x ∂μ) (ENNReal.ofReal p) volume
      ≤ ∫⁻ a, eLpNorm (Φ a) (ENNReal.ofReal p) volume ∂μ := by
  have hΦsw : AEStronglyMeasurable (fun w : En n × α ↦ Φ w.2 w.1)
      ((volume : Measure (En n)).prod μ) :=
    hΦ.prod_swap
  have hh : AEStronglyMeasurable (fun x ↦ ∫ a, Φ a x ∂μ) volume := hΦsw.integral_prod_right'
  have hΦa : ∀ᵐ a ∂μ, AEStronglyMeasurable (Φ a) volume := hΦ.prodMk_left
  refine eLpNorm_le_of_dual_bound hh hpq _ (fun g hg ↦ ?_)
  have hgq : eLpNorm g (ENNReal.ofReal q) volume ≠ ⊤ := (hg.memLp _).eLpNorm_ne_top
  have h1 : (∫ x, (∫ a, Φ a x ∂μ) * starRingEnd ℂ (g x)) = ∫ x, ∫ a,
      Φ a x * starRingEnd ℂ (g x) ∂μ := by
    refine integral_congr_ae (ae_of_all _ (fun x ↦ ?_))
    exact (integral_mul_const _ _).symm
  have hsw : Integrable (Function.uncurry fun (x : En n) (a : α) ↦ Φ a x * starRingEnd ℂ (g x))
      ((volume : Measure (En n)).prod μ) := (hint g hg).swap
  rw [h1, integral_integral_swap hsw]
  calc ‖∫ a, (∫ x, Φ a x * starRingEnd ℂ (g x)) ∂μ‖ₑ
      ≤ ∫⁻ a, ‖∫ x, Φ a x * starRingEnd ℂ (g x)‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ a, eLpNorm (Φ a) (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal q) volume ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hΦa] with a ha
        exact enorm_integral_mul_conj_le hpq ha hg.aesm
    _ = (∫⁻ a, eLpNorm (Φ a) (ENNReal.ofReal p) volume ∂μ) * eLpNorm g (ENNReal.ofReal q) volume :=
        lintegral_mul_const' _ _ hgq

/-- `(1 + t)^m ≤ 2^m (1 + t^m)` for `t ≥ 0`. -/
private theorem fourier_decay_of_smooth_aux_pow (t : ℝ) (ht : 0 ≤ t) (m : ℕ) :
    (1 + t) ^ m ≤ 2 ^ m * (1 + t ^ m) := by
  have h2m : (0 : ℝ) ≤ 2 ^ m := by positivity
  have htm : 0 ≤ t ^ m := by positivity
  rcases le_or_gt t 1 with h | h
  · calc (1 + t) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      _ ≤ 2 ^ m * (1 + t ^ m) := by nlinarith
  · calc (1 + t) ^ m ≤ (2 * t) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      _ = 2 ^ m * t ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (1 + t ^ m) := by nlinarith

/-- The norm of each derivative of a smooth function supported in a closed ball is integrable. -/
private theorem fourier_decay_of_smooth_aux_integrable {n : ℕ} (R : ℝ) (F : En n → ℂ)
    (hF : ContDiff ℝ ∞ F)
    (hsupp : tsupport F ⊆ closedBall 0 R) (q : ℕ) :
    Integrable (fun v ↦ ‖iteratedFDeriv ℝ q F v‖) volume := by
  have hcpt : HasCompactSupport F :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 R) (isClosed_tsupport _) hsupp
  exact ((hF.continuous_iteratedFDeriv (by exact_mod_cast le_top)).integrable_of_hasCompactSupport
    (hcpt.iteratedFDeriv q)).norm

/-- `∫ |D^q F| ≤ A |B_R|` when `|D^q F| ≤ A` and `F` is supported in `B_R`. -/
private theorem fourier_decay_of_smooth_aux_int {n : ℕ} (R : ℝ) (F : En n → ℂ) (A : ℝ)
    (hsupp : tsupport F ⊆ closedBall 0 R) (q : ℕ) (hq : ∀ x, ‖iteratedFDeriv ℝ q F x‖ ≤ A) :
    ∫ v, ‖iteratedFDeriv ℝ q F v‖ ≤ A * (volume : Measure (En n)).real (closedBall (0:En n) R) := by
  have hzero : ∀ v, v ∉ closedBall (0:En n) R → ‖iteratedFDeriv ℝ q F v‖ = 0 := by
    intro v hv
    rw [norm_eq_zero]
    exact image_eq_zero_of_notMem_tsupport (fun h ↦ hv (hsupp (tsupport_iteratedFDeriv_subset q h)))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have h := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure (En n)))
    (s := closedBall (0:En n) R) (f := fun v ↦ ‖iteratedFDeriv ℝ q F v‖) (C := A)
    measure_closedBall_lt_top (fun v _ ↦ by rw [norm_norm]; exact hq v)
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans h)

/-- Fourier decay of smooth functions: for `F` supported in `B_R` with derivatives of order at most
`n + 1` bounded by `A`, `|𝓕 F ξ| ≤ C A (1 + |ξ|)^(-(n+1))`. -/
private theorem fourier_decay_of_smooth (n : ℕ) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (F : En n → ℂ) (A : ℝ), ContDiff ℝ ∞ F → tsupport F ⊆ closedBall 0 R →
      (∀ m ≤ n + 1, ∀ x, ‖iteratedFDeriv ℝ m F x‖ ≤ A) →
      ∀ η : En n, ‖𝓕 F η‖ ≤ C * A * ((1 + ‖η‖) ^ (n + 1))⁻¹ := by
  set V : ℝ := (volume : Measure (En n)).real (closedBall (0:En n) R)
  refine ⟨2 ^ (n + 1) * (1 + 2 ^ (n + 1) * (n + 2)) * V, by positivity, ?_⟩
  intro F A hF hsupp hA η
  have h0 : ‖𝓕 F η‖ ≤ A * V := by
    have h1 : ‖𝓕 F η‖ ≤ ∫ v, ‖F v‖ := by
      rw [Real.fourier_eq]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      refine integral_congr_ae (ae_of_all _ (fun v ↦ ?_))
      change ‖(𝐞 (-⟪v, η⟫) : Circle) • F v‖ = ‖F v‖
      rw [Circle.norm_smul]
    have h2 := fourier_decay_of_smooth_aux_int R F A hsupp 0 (hA 0 (Nat.zero_le _))
    simp only [norm_iteratedFDeriv_zero] at h2
    exact h1.trans h2
  have hint : ∀ (k m : ℕ), k ≤ (0 : ℕ∞) → m ≤ (⊤ : ℕ∞) →
      Integrable (fun v ↦ ‖v‖ ^ k * ‖iteratedFDeriv ℝ m F v‖) volume := by
    intro k m hk _
    have hk0 : k = 0 := by exact_mod_cast Nat.le_zero.mp (by exact_mod_cast hk)
    subst hk0
    simpa using (fourier_decay_of_smooth_aux_integrable R F hF hsupp m).const_mul 1
  have hhigh : ‖η‖ ^ (n + 1) * ‖𝓕 F η‖ ≤ 2 ^ (n + 1) * ((n + 2) * (A * V)) := by
    have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := 0) (N := ⊤) (f := F) hF hint
      (k := 0) (n := n + 1) le_rfl le_top η
    simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add,
      Finset.range_one] at h
    refine h.trans ?_
    have hsum : ∑ p ∈ ({0} : Finset ℕ) ×ˢ Finset.range (n + 1 + 1),
        ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 F v‖ ≤ (n + 2) * (A * V) := by
      rw [Finset.sum_product, Finset.sum_singleton]
      simp only [pow_zero, one_mul]
      calc ∑ q ∈ Finset.range (n + 1 + 1), ∫ v, ‖iteratedFDeriv ℝ q F v‖
          ≤ ∑ _ ∈ Finset.range (n + 1 + 1), A * V :=
            Finset.sum_le_sum (fun q hq ↦ fourier_decay_of_smooth_aux_int R F A hsupp q
              (hA q (by have := Finset.mem_range.mp hq; omega)))
        _ = (n + 2) * (A * V) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
    have h2pos : (0 : ℝ) ≤ 2 ^ (n + 1) := by positivity
    exact mul_le_mul_of_nonneg_left hsum h2pos
  have hP : 0 < (1 + ‖η‖) ^ (n + 1) := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hP]
  calc ‖𝓕 F η‖ * (1 + ‖η‖) ^ (n + 1)
      ≤ ‖𝓕 F η‖ * (2 ^ (n + 1) * (1 + ‖η‖ ^ (n + 1))) :=
        mul_le_mul_of_nonneg_left (fourier_decay_of_smooth_aux_pow _ (norm_nonneg _) _)
          (norm_nonneg _)
    _ = 2 ^ (n + 1) * (‖𝓕 F η‖ + ‖η‖ ^ (n + 1) * ‖𝓕 F η‖) := by ring
    _ ≤ 2 ^ (n + 1) * (A * V + 2 ^ (n + 1) * ((n + 2) * (A * V))) := by gcongr
    _ = 2 ^ (n + 1) * (1 + 2 ^ (n + 1) * (n + 2)) * V * A := by ring

/-- The derivatives in `x` of a family jointly smooth on `ℝ^n × U` are jointly smooth. -/
private theorem continuousOn_iteratedFDeriv_partial_aux {F : En n → En n → ℂ} {U : Set (En n)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ U)) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun q : En n × En n ↦ iteratedFDeriv ℝ m (fun x ↦ F x q.2) q.1)
      (univ ×ˢ U) := by
  have hs : IsOpen (univ ×ˢ U : Set (En n × En n)) := isOpen_univ.prod hU
  induction m with
  | zero =>
    have h0 : (fun q : En n × En n ↦ iteratedFDeriv ℝ 0 (fun x ↦ F x q.2) q.1) =
        (continuousMultilinearCurryFin0 ℝ (En n) ℂ).symm ∘ Function.uncurry F := by rfl
    rw [h0]
    exact (continuousMultilinearCurryFin0 ℝ (En n) ℂ).symm.contDiff.comp_contDiffOn hF
  | succ m ih =>
    set G : En n × En n → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ En n) ℂ :=
      fun q ↦ iteratedFDeriv ℝ m (fun x ↦ F x q.2) q.1
    set T : En n →L[ℝ] En n × En n := ContinuousLinearMap.inl ℝ (En n) (En n)
    have hGd : ∀ q ∈ univ ×ˢ U, HasFDerivAt G (fderiv ℝ G q) q := fun q hq ↦
      ((ih.differentiableOn (by simp) q hq).differentiableAt (hs.mem_nhds hq)).hasFDerivAt
    have hpart : ∀ q ∈ univ ×ˢ U,
        HasFDerivAt (fun x ↦ G (x, q.2)) ((fderiv ℝ G q).comp T) q.1 := by fun_prop
    have hsucc : ∀ q ∈ univ ×ˢ U, iteratedFDeriv ℝ (m + 1) (fun x ↦ F x q.2) q.1 =
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ En n) ℂ).symm
          ((fderiv ℝ G q).comp T) := by
      intro q hq
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ← (hpart q hq).fderiv]
    have hfd : ContDiffOn ℝ ∞ (fun q ↦ fderiv ℝ G q) (univ ×ˢ U) := by
      have h := ((contDiffOn_infty_iff_fderivWithin hs.uniqueDiffOn).1 ih).2
      refine h.congr fun q hq ↦ ?_
      exact (fderivWithin_of_isOpen hs hq).symm
    have hcomp : ContDiffOn ℝ ∞ (fun q ↦ (fderiv ℝ G q).comp T) (univ ×ˢ U) :=
      hfd.clm_comp contDiffOn_const
    exact ((continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) ↦ En n) ℂ).symm.contDiff.comp_contDiffOn
      hcomp).congr hsucc

/-- The derivatives in `x` of a family jointly smooth on `ℝ^n × U` are jointly continuous. -/
theorem continuousOn_iteratedFDeriv_partial {F : En n → En n → ℂ} {U : Set (En n)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ U)) (m : ℕ) :
    ContinuousOn (fun q : En n × En n ↦ iteratedFDeriv ℝ m (fun x ↦ F x q.2) q.1) (univ ×ˢ U) := by
  exact (continuousOn_iteratedFDeriv_partial_aux hU hF m).continuousOn

/-- The Fourier transform of the kernel in its first variable, `ξ ↦ 𝓕 (x ↦ N x z) ξ`. -/
def xFourier (N : En n → En n → ℂ) (ξ z : En n) : ℂ := 𝓕 (fun x ↦ N x z) ξ

/-- A variable kernel: jointly smooth away from `z = 0`, zero for `|x| > R`, homogeneous of degree
`-n` in `z` with mean zero on the shell `1 < |z| < 2`, and with the derivatives of order at most
`n + 1` in `x` of `N` and of its first derivatives in `z` bounded by `L` on the unit sphere. -/
structure VarKernel (L R : ℝ) (N : En n → En n → ℂ) : Prop where
  /-- `N` is jointly smooth away from `z = 0`. -/
  smooth : ContDiffOn ℝ ∞ (Function.uncurry N) (univ ×ˢ {z : En n | z ≠ 0})
  /-- `N x z = 0` for `|x| > R`. -/
  supp : ∀ x z, R < ‖x‖ → N x z = 0
  /-- `N x` is homogeneous of degree `-n`. -/
  hom : ∀ x z, z ≠ 0 → ∀ t : ℝ, 0 < t → N x (t • z) = (((t ^ n)⁻¹ : ℝ) : ℂ) * N x z
  /-- `N x` has mean zero on the shell `1 < |z| < 2`. -/
  meanZero : ∀ x, ∫ z in {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2}, N x z = 0
  /-- The derivatives in `x` of order at most `n + 1` are bounded by `L` on the unit sphere. -/
  bound : ∀ m ≤ n + 1, ∀ x z, ‖z‖ = 1 → ‖iteratedFDeriv ℝ m (fun y ↦ N y z) x‖ ≤ L
  /-- The derivatives in `x` of order at most `n + 1` of the first derivatives in `z` are bounded by
  `L` on the unit sphere. -/
  dbound : ∀ m ≤ n + 1, ∀ x z, ‖z‖ = 1 → ∀ j : Fin n,
    ‖iteratedFDeriv ℝ m (fun y ↦
      fderiv ℝ (fun w ↦ N y w) z (EuclideanSpace.single j (1 : ℝ))) x‖ ≤ L

/-- The truncated operator `x ↦ ∫ N x z (1 - rcut (z / ε)) g (x - z) dz`. -/
@[expose] def varTrunc (N : En n → En n → ℂ) (ε : ℝ) (g : En n → ℂ) (x : En n) : ℂ :=
  ∫ z, N x z * ((1 - rcut (ε⁻¹ • z) : ℝ) : ℂ) * g (x - z)

/-- The smooth truncation of the homogeneous kernel of the frequency `ξ` to `ε ≲ |z| ≲ Rout`. -/
def xFourierTrunc (N : En n → En n → ℂ) (ε Rout : ℝ) (ξ : En n) : En n → ℂ :=
  smoothTruncate rcut (homKer (xFourier N ξ)) ε Rout

/-- For `z ≠ 0`, `x ↦ N x z` is smooth, supported in `B_R` and integrable. -/
private theorem VarKernel.contDiff_left {L R : ℝ} {N : En n → En n → ℂ} (hN : VarKernel L R N)
    (z : En n) (hz : z ≠ 0) :
    ContDiff ℝ ∞ (fun x ↦ N x z) ∧ tsupport (fun x ↦ N x z) ⊆ closedBall 0 R ∧
      Integrable (fun x ↦ N x z) volume := by
  have h1 : ContDiff ℝ ∞ (fun x ↦ N x z) := by
    have hc : ContDiffOn ℝ ∞ (fun x : En n ↦ (x, z)) univ :=
      (contDiff_id.prodMk contDiff_const).contDiffOn
    have h := hN.smooth.comp hc (fun x _ ↦ ⟨mem_univ _, hz⟩)
    exact contDiffOn_univ.mp h
  have h2 : tsupport (fun x ↦ N x z) ⊆ closedBall 0 R := by
    refine closure_minimal ?_ isClosed_closedBall
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    push Not at hlt
    exact hx (hN.supp x z hlt)
  refine ⟨h1, h2, ?_⟩
  exact h1.continuous.integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset (isCompact_closedBall 0 R) (isClosed_tsupport _) h2)

/-- The Fourier transform in `x` keeps homogeneity of degree `-n`, so it is the homogeneous kernel
of its own restriction to the sphere. -/
private theorem VarKernel.xFourier_eq_homKer {L R : ℝ} {N : En n → En n → ℂ} (hN : VarKernel L R N)
    (ξ : En n) :
    (∀ z, z ≠ 0 → ∀ t : ℝ, 0 < t → xFourier N ξ (t • z) = (((t ^ n)⁻¹ : ℝ) : ℂ) * xFourier N ξ z) ∧
      ∀ z, z ≠ 0 → xFourier N ξ z = homKer (xFourier N ξ) z := by
  have h1 : ∀ z, z ≠ 0 → ∀ t : ℝ, 0 < t →
      xFourier N ξ (t • z) = (((t ^ n)⁻¹ : ℝ) : ℂ) * xFourier N ξ z := by
    intro z hz t ht
    unfold xFourier
    rw [Real.fourier_eq, Real.fourier_eq]
    simp_rw [hN.hom _ z hz t ht]
    rw [← integral_const_mul]
    congr 1
    ext v
    rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨h1, fun z hz ↦ ?_⟩
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hpos : 0 < ‖z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz)
  rw [homKer, ite_eq_right hz, h1 z hz _ hpos, inv_pow, inv_inv]
  have hzn : ((‖z‖ : ℂ) ^ n) ≠ 0 := by exact_mod_cast pow_ne_zero n hnz
  push_cast
  field_simp

/-- `N` is bounded on `ℝ^n × Z` for a compact set `Z` away from the origin. -/
private theorem VarKernel.continuousOn_xFourier_aux_bound {L R : ℝ} {N : En n → En n → ℂ}
    (hN : VarKernel L R N)
    (Z : Set (En n)) (hZ : IsCompact Z) (hZ0 : ∀ z ∈ Z, z ≠ 0) :
    ∃ M, 0 ≤ M ∧ ∀ x, ∀ z ∈ Z, ‖N x z‖ ≤ M := by
  have hK : IsCompact (closedBall (0:En n) R ×ˢ Z) := (isCompact_closedBall 0 R).prod hZ
  have hcont : ContinuousOn (Function.uncurry N) (closedBall (0:En n) R ×ˢ Z) :=
    hN.smooth.continuousOn.mono (fun p hp ↦ ⟨mem_univ _, hZ0 p.2 hp.2⟩)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun x z hz ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · exact (hM (x, z) ⟨mem_closedBall_zero_iff.mpr hx, hz⟩).trans (le_max_left _ _)
  · push Not at hx
    rw [hN.supp x z hx, norm_zero]
    exact le_max_right _ _

/-- The Fourier transform in `x` is jointly continuous in `(ξ, z)` away from `z = 0`. -/
private theorem VarKernel.continuousOn_xFourier {L R : ℝ} {N : En n → En n → ℂ}
    (hN : VarKernel L R N) :
    ContinuousOn (Function.uncurry (xFourier N)) (univ ×ˢ {z : En n | z ≠ 0}) := by
  intro q hq
  have hz0 : q.2 ≠ 0 := hq.2
  apply ContinuousAt.continuousWithinAt
  have hqpos : 0 < ‖q.2‖ := norm_pos_iff.mpr hz0
  have hr : 0 < ‖q.2‖ / 2 := by positivity
  have hZc : IsCompact (closedBall q.2 (‖q.2‖ / 2)) := isCompact_closedBall _ _
  have hZ0 : ∀ z ∈ closedBall q.2 (‖q.2‖ / 2), z ≠ 0 := by
    intro z hz h0
    rw [h0, mem_closedBall, dist_comm, dist_zero_right] at hz
    linarith
  obtain ⟨M, _, hM⟩ := VarKernel.continuousOn_xFourier_aux_bound hN _ hZc hZ0
  have hopen : IsOpen ((univ : Set (En n)) ×ˢ {z : En n | z ≠ 0}) := isOpen_univ.prod isOpen_ne
  have key : ContinuousAt (fun p : En n × En n ↦ ∫ x, (𝐞 (-⟪x, p.1⟫) : ℂ) * N x p.2) q := by
    refine continuousAt_of_dominated (bound := (closedBall (0:En n) R).indicator (fun _ ↦ M))
      ?_ ?_ ?_ ?_
    · have hev : ∀ᶠ p : En n × En n in 𝓝 q, p.2 ≠ 0 :=
        (continuous_snd.tendsto q).eventually (isOpen_ne.mem_nhds hz0)
      filter_upwards [hev] with p hp
      exact ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        ((continuous_id.inner continuous_const).neg))).mul
        (hN.contDiff_left p.2 hp).1.continuous).aestronglyMeasurable
    · have hev : ∀ᶠ p : En n × En n in 𝓝 q, p.2 ∈ closedBall q.2 (‖q.2‖ / 2) :=
        (continuous_snd.tendsto q).eventually (Metric.closedBall_mem_nhds _ hr)
      filter_upwards [hev] with p hp
      refine ae_of_all _ (fun x ↦ ?_)
      rw [norm_mul, Circle.norm_coe, one_mul]
      by_cases hx : x ∈ closedBall (0:En n) R
      · rw [indicator_of_mem hx]
        exact hM x p.2 hp
      · rw [indicator_of_notMem hx]
        rw [mem_closedBall_zero_iff, not_le] at hx
        rw [hN.supp x p.2 hx, norm_zero]
    · exact (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
        (integrableOn_const (hs := measure_closedBall_lt_top.ne))
    · refine ae_of_all _ (fun x ↦ ?_)
      refine ContinuousAt.mul ?_ ?_
      · exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          ((continuous_const.inner continuous_fst).neg))).continuousAt
      · have h1 : ContinuousAt (Function.uncurry N) (x, q.2) :=
          hN.smooth.continuousOn.continuousAt (hopen.mem_nhds ⟨mem_univ _, hz0⟩)
        exact h1.comp (f := fun p : En n × En n ↦ (x, p.2))
          (continuousAt_const.prodMk continuous_snd.continuousAt)
  have e : Function.uncurry (xFourier N) = fun p : En n × En n ↦
      ∫ x, (𝐞 (-⟪x, p.1⟫) : ℂ) * N x p.2 := by
    rfl
  rw [e]
  exact key

/-- The derivative of `w ↦ N x w`, read off the joint derivative. -/
private theorem VarKernel.hasFDerivAt_xFourier_aux_pd {L R : ℝ} {N : En n → En n → ℂ}
    (hN : VarKernel L R N)
    (x z : En n) (hz : z ≠ 0) :
    HasFDerivAt (fun w ↦ N x w)
      ((fderiv ℝ (Function.uncurry N) (x, z)).comp
        (ContinuousLinearMap.inr ℝ (En n) (En n))) z := by
  have hopen : IsOpen ((univ : Set (En n)) ×ˢ {z : En n | z ≠ 0}) := isOpen_univ.prod isOpen_ne
  have hd : DifferentiableAt ℝ (Function.uncurry N) (x, z) :=
    (hN.smooth.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds ⟨mem_univ _, hz⟩)
  exact hd.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) x z)

/-- That derivative is jointly continuous away from `z = 0`. -/
private theorem VarKernel.hasFDerivAt_xFourier_aux_dcont {L R : ℝ} {N : En n → En n → ℂ}
    (hN : VarKernel L R N) :
    ContinuousOn (fun p : En n × En n ↦
      (fderiv ℝ (Function.uncurry N) p).comp (ContinuousLinearMap.inr ℝ (En n) (En n)))
      ((univ : Set (En n)) ×ˢ {z : En n | z ≠ 0}) := by
  have hopen : IsOpen ((univ : Set (En n)) ×ˢ {z : En n | z ≠ 0}) := isOpen_univ.prod isOpen_ne
  exact (hN.smooth.continuousOn_fderiv_of_isOpen hopen (by exact_mod_cast le_top)).clm_comp
    continuousOn_const

/-- The derivative in `z` vanishes for `|x| > R`. -/
private theorem VarKernel.hasFDerivAt_xFourier_aux_dzero {L R : ℝ} {N : En n → En n → ℂ}
    (hN : VarKernel L R N)
    (x z : En n) (hx : R < ‖x‖) : fderiv ℝ (fun w ↦ N x w) z = 0 := by
  have h0 : (fun w ↦ N x w) = fun _ ↦ (0 : ℂ) := funext (fun w ↦ hN.supp x w hx)
  rw [h0]
  exact fderiv_const_apply 0

/-- The derivative in `z` is bounded on `ℝ^n × Z` for a compact `Z` away from the origin. -/
private theorem VarKernel.hasFDerivAt_xFourier_aux_dbound {L R : ℝ} {N : En n → En n → ℂ}
    (hN : VarKernel L R N)
    (Z : Set (En n)) (hZ : IsCompact Z) (hZ0 : ∀ z ∈ Z, z ≠ 0) :
    ∃ M, 0 ≤ M ∧ ∀ x, ∀ z ∈ Z, ‖fderiv ℝ (fun w ↦ N x w) z‖ ≤ M := by
  have hK : IsCompact (closedBall (0:En n) R ×ˢ Z) := (isCompact_closedBall 0 R).prod hZ
  have hcont := (VarKernel.hasFDerivAt_xFourier_aux_dcont hN).mono
    (fun p (hp : p ∈ closedBall (0:En n) R ×ˢ Z) ↦ ⟨mem_univ _, hZ0 p.2 hp.2⟩)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun x z hz ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · rw [(VarKernel.hasFDerivAt_xFourier_aux_pd hN x z (hZ0 z hz)).fderiv]
    exact (hM (x, z) ⟨mem_closedBall_zero_iff.mpr hx, hz⟩).trans (le_max_left _ _)
  · push Not at hx
    rw [VarKernel.hasFDerivAt_xFourier_aux_dzero hN x z hx, norm_zero]
    exact le_max_right _ _

/-- The derivative in `z` is continuous in `x` and integrable against characters. -/
private theorem VarKernel.hasFDerivAt_xFourier_aux_dsec {L R : ℝ} {N : En n → En n → ℂ}
    (hN : VarKernel L R N)
    (ξ z : En n) (hz : z ≠ 0) :
    Continuous (fun x ↦ fderiv ℝ (fun w ↦ N x w) z) ∧
      Integrable (fun x ↦ (𝐞 (-⟪x, ξ⟫) : ℂ) • fderiv ℝ (fun w ↦ N x w) z) volume := by
  have hc : Continuous (fun x ↦ fderiv ℝ (fun w ↦ N x w) z) := by
    have h1 := (VarKernel.hasFDerivAt_xFourier_aux_dcont hN).comp_continuous
        (continuous_id.prodMk continuous_const)
      (fun x ↦ ⟨mem_univ _, hz⟩)
    exact h1.congr (fun x ↦ ((VarKernel.hasFDerivAt_xFourier_aux_pd hN x z hz).fderiv).symm)
  have hsupp : HasCompactSupport (fun x ↦ fderiv ℝ (fun w ↦ N x w) z) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0:En n) R) (fun x hx ↦ ?_)
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact VarKernel.hasFDerivAt_xFourier_aux_dzero hN x z hx
  have he : Continuous (fun x : En n ↦ (𝐞 (-⟪x, ξ⟫) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      ((continuous_id.inner continuous_const).neg))
  refine ⟨hc, ?_⟩
  exact (hc.integrable_of_hasCompactSupport hsupp).bdd_smul 1 he.aestronglyMeasurable
    (ae_of_all _ (fun x ↦ by rw [Circle.norm_coe]))

/-- Differentiation under the Fourier integral: `xFourier N ξ` has derivative the Fourier transform
of the derivative in `z`, and that derivative is continuous. -/
private theorem VarKernel.hasFDerivAt_xFourier_aux_key {L R : ℝ} {N : En n → En n → ℂ}
    (hN : VarKernel L R N)
    (ξ z₀ : En n) (hz₀ : z₀ ≠ 0) :
    HasFDerivAt (xFourier N ξ)
      (∫ x, (𝐞 (-⟪x, ξ⟫) : ℂ) • fderiv ℝ (fun w ↦ N x w) z₀) z₀ ∧
    ContinuousAt (fun z ↦ ∫ x, (𝐞 (-⟪x, ξ⟫) : ℂ) • fderiv ℝ (fun w ↦ N x w) z) z₀ := by
  have hpos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  have hr : 0 < ‖z₀‖ / 2 := by positivity
  have hZc : IsCompact (closedBall z₀ (‖z₀‖ / 2)) := isCompact_closedBall _ _
  have hZ0 : ∀ z ∈ closedBall z₀ (‖z₀‖ / 2), z ≠ 0 := by
    intro z hz h0
    rw [h0, mem_closedBall, dist_comm, dist_zero_right] at hz
    linarith
  obtain ⟨M, _, hM⟩ := VarKernel.hasFDerivAt_xFourier_aux_dbound hN _ hZc hZ0
  have he : Continuous (fun x : En n ↦ (𝐞 (-⟪x, ξ⟫) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      ((continuous_id.inner continuous_const).neg))
  have hbdint : Integrable ((closedBall (0:En n) R).indicator (fun _ ↦ M))
      (volume : Measure (En n)) :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  have hbound : ∀ x, ∀ z ∈ closedBall z₀ (‖z₀‖ / 2),
      ‖(𝐞 (-⟪x, ξ⟫) : ℂ) • fderiv ℝ (fun w ↦ N x w) z‖ ≤
        (closedBall (0:En n) R).indicator (fun _ ↦ M) x := by
    intro x z hz
    rw [norm_smul, Circle.norm_coe, one_mul]
    by_cases hx : x ∈ closedBall (0:En n) R
    · rw [indicator_of_mem hx]
      exact hM x z hz
    · rw [indicator_of_notMem hx]
      rw [mem_closedBall_zero_iff, not_le] at hx
      rw [VarKernel.hasFDerivAt_xFourier_aux_dzero hN x z hx, norm_zero]
  have hF : (xFourier N ξ) = fun z ↦ ∫ x, (𝐞 (-⟪x, ξ⟫) : ℂ) * N x z := by rfl
  refine ⟨?_, ?_⟩
  · rw [hF]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
      (F := fun z x ↦ (𝐞 (-⟪x, ξ⟫) : ℂ) * N x z)
      (F' := fun z x ↦ (𝐞 (-⟪x, ξ⟫) : ℂ) • fderiv ℝ (fun w ↦ N x w) z)
      (bound := (closedBall (0:En n) R).indicator (fun _ ↦ M)) (s := closedBall z₀ (‖z₀‖ / 2))
      (Metric.closedBall_mem_nhds _ hr) ?_ ?_ ?_ ?_ hbdint ?_
    · have hev : ∀ᶠ z : En n in 𝓝 z₀, z ≠ 0 := isOpen_ne.mem_nhds hz₀
      filter_upwards [hev] with z hz
      exact (he.mul (hN.contDiff_left z hz).1.continuous).aestronglyMeasurable
    · exact (hN.contDiff_left z₀ hz₀).2.2.bdd_mul he.aestronglyMeasurable
        (ae_of_all _ (fun x ↦ by rw [Circle.norm_coe]))
    · exact (he.smul (VarKernel.hasFDerivAt_xFourier_aux_dsec hN ξ z₀ hz₀).1).aestronglyMeasurable
    · exact ae_of_all _ (fun x z hz ↦ hbound x z hz)
    · refine ae_of_all _ (fun x z hz ↦ ?_)
      exact ((VarKernel.hasFDerivAt_xFourier_aux_pd hN x z
          (hZ0 z hz)).differentiableAt.hasFDerivAt).const_mul _
  · refine continuousAt_of_dominated (bound := (closedBall (0:En n) R).indicator (fun _ ↦ M))
      ?_ ?_ hbdint ?_
    · have hev : ∀ᶠ z : En n in 𝓝 z₀, z ≠ 0 := isOpen_ne.mem_nhds hz₀
      filter_upwards [hev] with z hz
      exact (he.smul (VarKernel.hasFDerivAt_xFourier_aux_dsec hN ξ z hz).1).aestronglyMeasurable
    · have hev : ∀ᶠ z : En n in 𝓝 z₀, z ∈
          closedBall z₀ (‖z₀‖ / 2) := Metric.closedBall_mem_nhds _ hr
      filter_upwards [hev] with z hz
      exact ae_of_all _ (fun x ↦ hbound x z hz)
    · refine ae_of_all _ (fun x ↦ ?_)
      refine ContinuousAt.const_smul ?_ ((𝐞 (-⟪x, ξ⟫) : ℂ))
      have hopen : IsOpen ((univ : Set (En n)) ×ˢ {z : En n | z ≠ 0}) := isOpen_univ.prod isOpen_ne
      have h1 : ContinuousAt (fun p : En n × En n ↦
          (fderiv ℝ (Function.uncurry N) p).comp
            (ContinuousLinearMap.inr ℝ (En n) (En n))) (x, z₀) :=
        (VarKernel.hasFDerivAt_xFourier_aux_dcont hN).continuousAt
          (hopen.mem_nhds ⟨mem_univ _, hz₀⟩)
      have h2 : ContinuousAt (fun z ↦ (fderiv ℝ (Function.uncurry N) (x, z)).comp
          (ContinuousLinearMap.inr ℝ (En n) (En n))) z₀ :=
        h1.comp (f := fun z : En n ↦ (x, z)) (continuousAt_const.prodMk continuousAt_id)
      refine h2.congr_of_eventuallyEq ?_
      have hev : ∀ᶠ z : En n in 𝓝 z₀, z ≠ 0 := isOpen_ne.mem_nhds hz₀
      filter_upwards [hev] with z hz
      exact (VarKernel.hasFDerivAt_xFourier_aux_pd hN x z hz).fderiv

/-- `xFourier N ξ` is differentiable away from the origin with derivative the Fourier transform of
the derivative of `N`, and `C^1` on the shell `1/2 < |z| < 2`. -/
private theorem VarKernel.hasFDerivAt_xFourier {L R : ℝ} {N : En n → En n → ℂ}
    (hN : VarKernel L R N) (ξ : En n) :
    (∀ z, z ≠ 0 → DifferentiableAt ℝ (xFourier N ξ) z ∧ ∀ v : En n,
        fderiv ℝ (xFourier N ξ) z v = 𝓕 (fun x ↦ fderiv ℝ (fun w ↦ N x w) z v) ξ) ∧
      ContDiffOn ℝ 1 (xFourier N ξ) {z : En n | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} := by
  have hshell0 : ∀ z ∈ {z : En n | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2}, z ≠ 0 := by
    intro z hz h0
    simp only [h0, mem_ofPred_eq, norm_zero] at hz
    linarith [hz.1]
  have hso : IsOpen {z : En n | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have part1 : ∀ z, z ≠ 0 → DifferentiableAt ℝ (xFourier N ξ) z ∧ ∀ v : En n,
      fderiv ℝ (xFourier N ξ) z v = 𝓕 (fun x ↦ fderiv ℝ (fun w ↦ N x w) z v) ξ := by
    intro z hz
    have hk := (VarKernel.hasFDerivAt_xFourier_aux_key hN ξ z hz).1
    refine ⟨hk.differentiableAt, fun v ↦ ?_⟩
    rw [hk.fderiv, ContinuousLinearMap.integral_apply
        (VarKernel.hasFDerivAt_xFourier_aux_dsec hN ξ z hz).2 v,
      Real.fourier_eq]
    refine integral_congr_ae (ae_of_all _ (fun x ↦ ?_))
    simp only [smul_apply, Circle.smul_def]
  refine ⟨part1, ?_⟩
  have hd : DifferentiableOn ℝ (xFourier N ξ) {z : En n | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} :=
    fun z hz ↦ (part1 z (hshell0 z hz)).1.differentiableWithinAt
  have hc : ContinuousOn (fderiv ℝ (xFourier N ξ)) {z : En n | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} := by
    intro z hz
    have hz0 := hshell0 z hz
    have h2 := (VarKernel.hasFDerivAt_xFourier_aux_key hN ξ z hz0).2
    refine (h2.congr_of_eventuallyEq ?_).continuousWithinAt
    have hev : ∀ᶠ w : En n in 𝓝 z, w ≠ 0 := isOpen_ne.mem_nhds hz0
    filter_upwards [hev] with w hw
    exact (VarKernel.hasFDerivAt_xFourier_aux_key hN ξ w hw).1.fderiv
  have h : ContDiffOn ℝ (0 + 1) (xFourier N ξ) {z : En n | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hso).mpr ⟨hd, ?_, contDiffOn_zero.mpr hc⟩
    intro h0
    exact absurd h0 (by simp)
  simpa using h

/-- Measurability of the integrand of the shell mean of `xFourier`. -/
private theorem VarKernel.shellMean_xFourier_aux_meas {L R : ℝ} {N : En n → En n → ℂ}
    (hN : VarKernel L R N) (ξ : En n)
    (S : Set (En n)) (hS : MeasurableSet S) (hS0 : ∀ z ∈ S, z ≠ 0) :
    AEStronglyMeasurable ((S ×ˢ (univ : Set (En n))).indicator
      (fun p : En n × En n ↦ (𝐞 (-⟪p.2, ξ⟫) : ℂ) * N p.2 p.1))
      ((volume : Measure (En n)).prod volume) := by
  rw [aestronglyMeasurable_indicator_iff (hS.prod MeasurableSet.univ)]
  refine ContinuousOn.aestronglyMeasurable ?_ (hS.prod MeasurableSet.univ)
  refine ContinuousOn.mul ?_ ?_
  · exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      ((continuous_snd.inner continuous_const).neg))).continuousOn
  · exact hN.smooth.continuousOn.comp continuous_swap.continuousOn
      (fun p hp ↦ ⟨mem_univ _, hS0 p.1 hp.1⟩)

/-- The homogeneous kernel of each frequency has mean zero on the shell `1 < |z| < 2`. -/
private theorem VarKernel.shellMean_xFourier {L R : ℝ} {N : En n → En n → ℂ} (hN : VarKernel L R N)
    (ξ : En n) : ∫ z in {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2}, homKer (xFourier N ξ) z = 0 := by
  have hSmeas : MeasurableSet {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hS0 : ∀ z ∈ {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2}, z ≠ 0 := by
    intro z hz h0
    simp only [h0, mem_ofPred_eq, norm_zero] at hz
    linarith [hz.1]
  rw [setIntegral_congr_fun hSmeas
    (fun z hz ↦ ((hN.xFourier_eq_homKer ξ).2 z (hS0 z hz)).symm)]
  have hZc : IsCompact (closedBall (0:En n) 2 ∩ (ball (0:En n) 1)ᶜ) :=
    (isCompact_closedBall 0 2).inter_right isOpen_ball.isClosed_compl
  have hZ0 : ∀ z ∈ closedBall (0:En n) 2 ∩ (ball (0:En n) 1)ᶜ, z ≠ 0 := by
    intro z hz h0
    apply hz.2
    rw [h0]
    exact mem_ball_self one_pos
  obtain ⟨M, hM0, hM⟩ := VarKernel.continuousOn_xFourier_aux_bound hN _ hZc hZ0
  have hSZ : {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2} ⊆ closedBall (0:En n) 2 ∩ (ball (0:En n) 1)ᶜ :=
    fun z hz ↦ ⟨mem_closedBall_zero_iff.mpr hz.2.le,
      fun hb ↦ by rw [mem_ball_zero_iff] at hb; linarith [hz.1]⟩
  obtain ⟨F, hF⟩ : ∃ F : En n × En n → ℂ, ∀ p, F p =
      ({z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2} ×ˢ (univ : Set (En n))).indicator
        (fun p : En n × En n ↦ (𝐞 (-⟪p.2, ξ⟫) : ℂ) * N p.2 p.1) p := ⟨_, fun p ↦ rfl⟩
  have hFmeas : AEStronglyMeasurable F ((volume : Measure (En n)).prod volume) := by
    have h := VarKernel.shellMean_xFourier_aux_meas hN ξ _ hSmeas hS0
    exact h.congr (ae_of_all _ (fun p ↦ (hF p).symm))
  have hFbd : ∀ p, ‖F p‖ ≤ M := by
    intro p
    rw [hF p]
    by_cases hp : p ∈ {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2} ×ˢ (univ : Set (En n))
    · rw [indicator_of_mem hp, norm_mul, Circle.norm_coe, one_mul]
      exact hM p.2 p.1 (hSZ hp.1)
    · rw [indicator_of_notMem hp, norm_zero]
      exact hM0
  have hFsupp : Function.support F ⊆ closedBall (0:En n) 2 ×ˢ closedBall (0:En n) R := by
    intro p hp
    rw [Function.mem_support, hF p] at hp
    have hp1 : p ∈ {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2} ×ˢ (univ : Set (En n)) := by
      by_contra h
      exact hp (indicator_of_notMem h _)
    refine ⟨mem_closedBall_zero_iff.mpr hp1.1.2.le, mem_closedBall_zero_iff.mpr ?_⟩
    by_contra hx
    push Not at hx
    apply hp
    rw [indicator_of_mem hp1, hN.supp _ _ hx, mul_zero]
  have hint : Integrable F ((volume : Measure (En n)).prod volume) := by
    rw [← integrableOn_iff_integrable_of_support_subset hFsupp]
    refine Measure.integrableOn_of_bounded ?_ hFmeas (ae_of_all _ (fun p ↦ hFbd p))
    rw [Measure.prod_prod]
    exact (ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top).ne
  have h1 : (∫ z in {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2}, xFourier N ξ z)
      = ∫ z, ∫ x, F (z, x) := by
    rw [← integral_indicator hSmeas]
    refine integral_congr_ae (ae_of_all _ (fun z ↦ ?_))
    by_cases hz : z ∈ {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2}
    · rw [indicator_of_mem hz, xFourier, Real.fourier_eq]
      refine integral_congr_ae (ae_of_all _ (fun x ↦ ?_))
      change (𝐞 (-⟪x, ξ⟫) : Circle) • N x z = F (z, x)
      have hzx : (z, x) ∈ {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2} ×ˢ (univ : Set (En n)) := ⟨hz, mem_univ _⟩
      rw [hF, indicator_of_mem hzx, Circle.smul_def, smul_eq_mul]
    · rw [indicator_of_notMem hz]
      have h0 : ∀ x, F (z, x) = 0 := fun x ↦ by cas
      simp only [h0, integral_zero]
  have hint' : Integrable (Function.uncurry fun z x ↦ F (z, x))
      ((volume : Measure (En n)).prod volume) := by
    fun_prop
  rw [h1, integral_integral_swap hint']
  have h2 : ∀ x : En n, (∫ z, F (z, x)) = 0 := by
    intro x
    have e : (fun z ↦ F (z, x)) = fun z ↦ {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2}.indicator
        (fun z ↦ (𝐞 (-⟪x, ξ⟫) : ℂ) * N x z) z := by
      ext z
      rw [hF]
      by_cases hz : z ∈ {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2}
      · have hzx : (z, x) ∈ {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2} ×ˢ
            (univ : Set (En n)) := ⟨hz, mem_univ _⟩
        rw [indicator_of_mem hzx, indicator_of_mem hz]
      · rw [indicator_of_notMem (fun h ↦ hz (And.left h)), indicator_of_notMem hz]
    rw [e, integral_indicator hSmeas, integral_const_mul, hN.meanZero x, mul_zero]
  simp only [h2, integral_zero]

/-- The derivatives in `z` of `N`, as functions of `x`, are smooth and supported in `B_R`. -/
private theorem VarKernel.angularPart_xFourier_aux_dsmooth {L R : ℝ} {N : En n → En n → ℂ}
    (hN : VarKernel L R N)
    (z : En n) (hz : z ≠ 0) (v : En n) :
    ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (fun w ↦ N x w) z v) ∧
      tsupport (fun x ↦ fderiv ℝ (fun w ↦ N x w) z v) ⊆ closedBall 0 R := by
  have hopen : IsOpen ((univ : Set (En n)) ×ˢ {z : En n | z ≠ 0}) := isOpen_univ.prod isOpen_ne
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (Function.uncurry N))
      ((univ : Set (En n)) ×ˢ {z : En n | z ≠ 0}) :=
    hN.smooth.fderiv_of_isOpen hopen (by exact_mod_cast le_top)
  have h2 : ContDiff ℝ ∞ (fun x : En n ↦ fderiv ℝ (Function.uncurry N) (x, z)) := by
    have hc : ContDiffOn ℝ ∞ (fun x : En n ↦ (x, z)) univ :=
      (contDiff_id.prodMk contDiff_const).contDiffOn
    exact contDiffOn_univ.mp (h1.comp hc (fun x _ ↦ ⟨mem_univ _, hz⟩))
  have h3 : ContDiff ℝ ∞ (fun x : En n ↦ (fderiv ℝ (Function.uncurry N) (x, z)) ((0 : En n), v)) :=
    h2.clm_apply contDiff_const
  have e : (fun x ↦ fderiv ℝ (fun w ↦ N x w) z v)
      = fun x : En n ↦ (fderiv ℝ (Function.uncurry N) (x, z)) ((0 : En n), v) := by
    ext x
    rw [(VarKernel.hasFDerivAt_xFourier_aux_pd hN x z hz).fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply]
  refine ⟨by rw [e]; exact h3, ?_⟩
  · refine closure_minimal ?_ isClosed_closedBall
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    push Not at hlt
    apply hx
    have h0 : (fun w ↦ N x w) = fun _ ↦ (0 : ℂ) := funext (fun w ↦ hN.supp x w hlt)
    simp only [h0, fderiv_const_apply, zero_apply]

/-- `|A| ≤ Σⱼ |A eⱼ|` for a linear functional `A`. -/
private theorem VarKernel.angularPart_xFourier_aux_opnorm (A : En n →L[ℝ] ℂ) :
    ‖A‖ ≤ ∑ j, ‖A (EuclideanSpace.single j (1 : ℝ))‖ :=
  A.norm_le_sum_norm_apply_single

/-- The Fourier transform at frequency `ξ` is an angular part with constant
`C L (1 + |ξ|)^(-(n+1))`. -/
private theorem VarKernel.angularPart_xFourier (n : ℕ) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (L : ℝ) (N : En n → En n → ℂ), VarKernel L R N → ∀ ξ : En n,
      AngularPart (C * L * ((1 + ‖ξ‖) ^ (n + 1))⁻¹) (xFourier N ξ) := by
  obtain ⟨C, hC0, hC⟩ := fourier_decay_of_smooth n R
  refine ⟨(n + 1) * C, by positivity, fun L N hN ξ ↦ ?_⟩
  have hw : 0 ≤ ((1 + ‖ξ‖) ^ (n + 1))⁻¹ := by positivity
  have hzne : ∀ z : En n, ‖z‖ = 1 → z ≠ 0 := by
    intro z hz h0
    rw [h0, norm_zero] at hz
    exact zero_ne_one hz
  have hLnn : ∀ z : En n, ‖z‖ = 1 → 0 ≤ L := fun z hz ↦
    (norm_nonneg _).trans (hN.bound 0 (Nat.zero_le _) 0 z hz)
  refine ⟨(hN.hasFDerivAt_xFourier ξ).2, ?_, ?_, hN.shellMean_xFourier ξ⟩
  · intro z hz1
    have hz := hzne z hz1
    have hL := hLnn z hz1
    obtain ⟨hsm, hsupp, -⟩ := hN.contDiff_left z hz
    have h := hC (fun x ↦ N x z) L hsm hsupp (fun m hm x ↦ hN.bound m hm x z hz1) ξ
    calc ‖xFourier N ξ z‖ = ‖𝓕 (fun x ↦ N x z) ξ‖ := rfl
      _ ≤ C * L * ((1 + ‖ξ‖) ^ (n + 1))⁻¹ := h
      _ ≤ (n + 1) * C * L * ((1 + ‖ξ‖) ^ (n + 1))⁻¹ := by
          have h1 : C ≤ (n + 1) * C := le_mul_of_one_le_left hC0 (by norm_cast; omega)
          have h2 : 0 ≤ L * ((1 + ‖ξ‖) ^ (n + 1))⁻¹ := mul_nonneg hL hw
          nlinarith
  · intro z hz1
    have hz := hzne z hz1
    have hL := hLnn z hz1
    obtain ⟨-, hformula⟩ := (hN.hasFDerivAt_xFourier ξ).1 z hz
    have hj : ∀ j : Fin n, ‖fderiv ℝ (xFourier N ξ) z (EuclideanSpace.single j (1 : ℝ))‖
        ≤ C * L * ((1 + ‖ξ‖) ^ (n + 1))⁻¹ := by
      intro j
      rw [hformula]
      obtain ⟨hsm, hsupp⟩ := VarKernel.angularPart_xFourier_aux_dsmooth hN z hz
          (EuclideanSpace.single j (1 : ℝ))
      exact hC _ L hsm hsupp (fun m hm x ↦ hN.dbound m hm x z hz1 j) ξ
    calc ‖fderiv ℝ (xFourier N ξ) z‖
        ≤ ∑ j, ‖fderiv ℝ (xFourier N ξ) z (EuclideanSpace.single j (1 : ℝ))‖ :=
          VarKernel.angularPart_xFourier_aux_opnorm _
      _ ≤ ∑ _ : Fin n, C * L * ((1 + ‖ξ‖) ^ (n + 1))⁻¹ := Finset.sum_le_sum (fun j _ ↦ hj j)
      _ = n * (C * L * ((1 + ‖ξ‖) ^ (n + 1))⁻¹) := by norm_num
      _ ≤ (n + 1) * C * L * ((1 + ‖ξ‖) ^ (n + 1))⁻¹ := by
          have h2 : 0 ≤ C * (L * ((1 + ‖ξ‖) ^ (n + 1))⁻¹) := mul_nonneg hC0 (mul_nonneg hL hw)
          nlinarith

/-- Fourier inversion in `x`: `ξ ↦ xFourier N ξ z` is integrable and `N x z` is its inverse Fourier
transform. -/
private theorem VarKernel.fourier_inversion {L R : ℝ} {N : En n → En n → ℂ} (hN : VarKernel L R N)
    (z : En n) (hz : z ≠ 0) :
    Integrable (fun ξ ↦ xFourier N ξ z) volume ∧
      ∀ x, N x z = 𝓕⁻ (fun ξ ↦ xFourier N ξ z) x := by
  obtain ⟨hsm, hsupp, hint⟩ := hN.contDiff_left z hz
  obtain ⟨C, _, hC⟩ := fourier_decay_of_smooth n R
  have hcpt : HasCompactSupport (fun x ↦ N x z) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 R) (isClosed_tsupport _) hsupp
  have hbd : ∀ m : ℕ, ∃ A, ∀ x, ‖iteratedFDeriv ℝ m (fun x ↦ N x z) x‖ ≤ A := fun m ↦
    (hcpt.iteratedFDeriv m).exists_bound_of_continuous
      (hsm.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose A hA using hbd
  have hAm : ∀ m ≤ n + 1, ∀ x, ‖iteratedFDeriv ℝ m (fun x ↦ N x z) x‖
      ≤ ∑ m ∈ Finset.range (n + 2), |A m| := by
    intro m hm x
    refine (hA m x).trans ((le_abs_self _).trans ?_)
    exact Finset.single_le_sum (f := fun m ↦ |A m|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (by omega))
  have hdecay := hC _ _ hsm hsupp hAm
  have hcontF : Continuous (𝓕 (fun x ↦ N x z)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hint
  have hFint : Integrable (𝓕 (fun x ↦ N x z)) volume := by
    have hlt : (Module.finrank ℝ (En n) : ℝ) < (n + 1 : ℕ) := by norm_num
    have hmaj : Integrable (fun η : En n ↦
        (C * ∑ m ∈ Finset.range (n + 2), |A m|) * (1 + ‖η‖) ^ (-((n + 1 : ℕ) : ℝ))) volume :=
      (integrable_one_add_norm hlt).const_mul _
    refine hmaj.mono' hcontF.aestronglyMeasurable (ae_of_all _ (fun η ↦ ?_))
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    exact hdecay η
  refine ⟨hFint, fun x ↦ ?_⟩
  have hinv := hsm.continuous.fourierInv_fourier_eq hint hFint
  exact (congrFun hinv x).symm

/-- `|xFourier N ξ z| ≤ C L (1 + |ξ|)^(-(n+1)) |z|^(-n)`. -/
private theorem VarKernel.norm_xFourier_le (n : ℕ) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (L : ℝ) (N : En n → En n → ℂ), VarKernel L R N → ∀ ξ z : En n, z ≠ 0 →
      ‖xFourier N ξ z‖ ≤ C * L * ((1 + ‖ξ‖) ^ (n + 1))⁻¹ * (‖z‖ ^ n)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := VarKernel.angularPart_xFourier n R
  refine ⟨C, hC0, fun L N hN ξ z hz ↦ ?_⟩
  have hA := hC L N hN ξ
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hunit : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnz]
  rw [(hN.xFourier_eq_homKer ξ).2 z hz, homKer, ite_eq_right hz, norm_mul]
  have hb := hA.bound (‖z‖⁻¹ • z) hunit
  have hnn : 0 ≤ ((‖z‖ ^ n)⁻¹ : ℝ) := by positivity
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_right hb hnn

/-- Joint measurability of the homogeneous kernels of the frequencies. -/
private theorem VarKernel.varTrunc_eq_fourierInv_aux1 {L R : ℝ} {N : En n → En n → ℂ}
    (hN : VarKernel L R N) :
    AEStronglyMeasurable (fun p : En n × En n ↦ homKer (xFourier N p.1) p.2)
      ((volume : Measure (En n)).prod volume) := by
  have hs : MeasurableSet ((univ : Set (En n)) ×ˢ {z : En n | z ≠ 0}) :=
    MeasurableSet.univ.prod isOpen_ne.measurableSet
  have heq : (fun p : En n × En n ↦ homKer (xFourier N p.1) p.2)
      = ((univ : Set (En n)) ×ˢ {z : En n | z ≠ 0}).indicator (Function.uncurry (xFourier N)) := by
    funext p
    by_cases hp : p.2 = 0
    · rw [indicator_of_notMem (fun h ↦ (And.right h) hp)]
      simp [homKer, hp]
    · rw [indicator_of_mem (show p ∈
          (univ : Set (En n)) ×ˢ {z : En n | z ≠ 0} from ⟨mem_univ _, hp⟩)]
      exact ((hN.xFourier_eq_homKer p.1).2 p.2 hp).symm
  rw [heq, aestronglyMeasurable_indicator_iff hs]
  exact hN.continuousOn_xFourier.aestronglyMeasurable hs

/-- The truncated frequency kernels are bounded by `C |L| (1 + |ξ|)^(-(n+1)) (ε / 2)^(-n)` and
supported in `B_Rout`. -/
private theorem VarKernel.varTrunc_eq_fourierInv_aux2 {L R : ℝ} {N : En n → En n → ℂ}
    (hN : VarKernel L R N)
    {ε Rout : ℝ} (hε : 0 < ε) (hRout : 0 < Rout) :
    ∃ C, 0 ≤ C ∧ ∀ ξ z : En n, ‖xFourierTrunc N ε Rout ξ z‖
      ≤ (closedBall (0 : En n) Rout).indicator
          (fun _ ↦ C * |L| * ((1 + ‖ξ‖) ^ (n + 1))⁻¹ * ((ε / 2) ^ n)⁻¹) z := by
  obtain ⟨C, hC0, hC⟩ := VarKernel.norm_xFourier_le n R
  refine ⟨C, hC0, fun ξ z ↦ ?_⟩
  have hcut : ‖(((1 - rcut (ε⁻¹ • z)) * rcut (Rout⁻¹ • z) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sub_nonneg.2 (rcut_le_one _)), abs_of_nonneg (rcut_nonneg _)]
    have h1 : 1 - rcut (ε⁻¹ • z) ≤ 1 := by linarith [rcut_nonneg (ε⁻¹ • z)]
    exact (mul_le_of_le_one_left (rcut_nonneg _) h1).trans (rcut_le_one _)
  have hnn : 0 ≤ C * |L| * ((1 + ‖ξ‖) ^ (n + 1))⁻¹ * ((ε / 2) ^ n)⁻¹ := by positivity
  by_cases hz : z = 0
  · subst hz
    have h0 : xFourierTrunc N ε Rout ξ 0 = 0 := by simp [xFourierTrunc, smoothTruncate, homKer]
    rw [h0, norm_zero]
    exact indicator_nonneg (fun _ _ ↦ hnn) _
  by_cases hzR : z ∈ closedBall (0 : En n) Rout
  · rw [indicator_of_mem hzR]
    by_cases hsmall : ‖z‖ ≤ ε / 2
    · have h1 : rcut (ε⁻¹ • z) = 1 := by
        refine rcut_eq_one_of_le ?_
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le]
        rw [inv_mul_le_iff₀ hε]
        linarith
      have h0 : xFourierTrunc N ε Rout ξ z = 0 := by simp [xFourierTrunc, smoothTruncate, h1]
      rw [h0, norm_zero]
      exact hnn
    · have hεz : ε / 2 ≤ ‖z‖ := (not_le.1 hsmall).le
      unfold xFourierTrunc smoothTruncate
      rw [norm_mul, ← (hN.xFourier_eq_homKer ξ).2 z hz]
      have hb := hC L N hN ξ z hz
      calc ‖xFourier N ξ z‖ * ‖(((1 - rcut (ε⁻¹ • z)) * rcut (Rout⁻¹ • z) : ℝ) : ℂ)‖
          ≤ (C * L * ((1 + ‖ξ‖) ^ (n + 1))⁻¹ * (‖z‖ ^ n)⁻¹) * 1 :=
            mul_le_mul hb hcut (norm_nonneg _) ((norm_nonneg _).trans hb)
        _ ≤ |C * L * ((1 + ‖ξ‖) ^ (n + 1))⁻¹ * (‖z‖ ^ n)⁻¹| := by grind
        _ = C * |L| * ((1 + ‖ξ‖) ^ (n + 1))⁻¹ * (‖z‖ ^ n)⁻¹ := by
            have hw0 : (0 : ℝ) ≤ ((1 + ‖ξ‖) ^ (n + 1))⁻¹ := by positivity
            have hz0 : (0 : ℝ) ≤ (‖z‖ ^ n)⁻¹ := by positivity
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hC0, abs_of_nonneg hw0, abs_of_nonneg hz0]
        _ ≤ C * |L| * ((1 + ‖ξ‖) ^ (n + 1))⁻¹ * ((ε / 2) ^ n)⁻¹ := by
            gcongr
  · rw [indicator_of_notMem hzR]
    have hbig : Rout < ‖z‖ := by
      rw [mem_closedBall, dist_zero_right, not_le] at hzR
      exact hzR
    have h1 : rcut (Rout⁻¹ • z) = 0 := by
      refine rcut_eq_zero_of_le ?_
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hRout.le, le_inv_mul_iff₀ hRout]
      linarith
    have h0 : xFourierTrunc N ε Rout ξ z = 0 := by simp [xFourierTrunc, smoothTruncate, h1]
    rw [h0, norm_zero]

/-- The Fourier representation of the truncated operator: for `g` supported in `B_R` and
`Rout ≥ 4 (|R| + 1)`, `varTrunc N ε g x = ∫ e^(2πi⟨ξ, x⟩) kop (xFourierTrunc N ε Rout ξ) g x dξ`. -/
private theorem VarKernel.varTrunc_eq_fourierInv {L R : ℝ} {N : En n → En n → ℂ}
    (hN : VarKernel L R N)
    {ε Rout : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hRout : 4 * (|R| + 1) ≤ Rout) {g : En n → ℂ}
    (hg : BoundedCompactSupport g) (hgR : tsupport g ⊆ closedBall 0 R) (x : En n) :
    Integrable (fun ξ ↦ (𝐞 ⟪ξ, x⟫ : ℂ) * kop (xFourierTrunc N ε Rout ξ) g x) volume ∧
      varTrunc N ε g x = ∫ ξ, (𝐞 ⟪ξ, x⟫ : ℂ) * kop (xFourierTrunc N ε Rout ξ) g x := by
  have hRout0 : 0 < Rout := by grind
  obtain ⟨Mg, hMg⟩ := hg.bdd
  obtain ⟨C, hC0, hC⟩ := hN.varTrunc_eq_fourierInv_aux2 hε hRout0 (Rout := Rout)
  have hw_int : Integrable (fun ξ : En n ↦ ((1 + ‖ξ‖) ^ (n + 1))⁻¹) volume := by
    have h := integrable_one_add_norm (E := En n) (μ := volume) (r := (n : ℝ) + 1)
      (by rw [finrank_euclideanSpace_fin]; linarith)
    refine h.congr (Eventually.of_forall fun ξ ↦ ?_)
    change (1 + ‖ξ‖) ^ (-((n : ℝ) + 1)) = ((1 + ‖ξ‖) ^ (n + 1))⁻¹
    rw [Real.rpow_neg (by positivity), show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hFm : AEStronglyMeasurable (Function.uncurry fun ξ z ↦
      (𝐞 ⟪ξ, x⟫ : ℂ) * (xFourierTrunc N ε Rout ξ z * g (x - z)))
        ((volume : Measure (En n)).prod volume) := by
    have h1 : Continuous (fun p : En n × En n ↦ (𝐞 ⟪p.1, x⟫ : ℂ)) :=
      continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (continuous_fst.inner continuous_const))
    have h2 : AEStronglyMeasurable (fun p : En n × En n ↦ xFourierTrunc N ε Rout p.1 p.2)
        ((volume : Measure (En n)).prod volume) := by
      have hc : Continuous (fun p : En n × En n ↦
          ((((1 - rcut (ε⁻¹ • p.2)) * rcut (Rout⁻¹ • p.2) : ℝ)) : ℂ)) := by
        refine Complex.continuous_ofReal.comp ?_
        refine Continuous.mul ?_ ?_
        · exact continuous_const.sub (rcut_contDiff.continuous.comp (continuous_snd.const_smul ε⁻¹))
        · exact rcut_contDiff.continuous.comp (continuous_snd.const_smul Rout⁻¹)
      exact (hN.varTrunc_eq_fourierInv_aux1).mul hc.aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun p : En n × En n ↦ g (x - p.2))
        ((volume : Measure (En n)).prod volume) :=
      (hg.aesm.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).comp_snd
    change AEStronglyMeasurable (fun p : En n × En n ↦
      (𝐞 ⟪p.1, x⟫ : ℂ) * (xFourierTrunc N ε Rout p.1 p.2 * g (x - p.2))) _
    exact h1.aestronglyMeasurable.mul (h2.mul h3)
  have hFi : Integrable (Function.uncurry fun ξ z ↦
      (𝐞 ⟪ξ, x⟫ : ℂ) * (xFourierTrunc N ε Rout ξ z * g (x - z)))
        ((volume : Measure (En n)).prod volume) := by
    refine Integrable.mono' (g := fun p : En n × En n ↦
        (C * |L| * ((ε / 2) ^ n)⁻¹ * ((1 + ‖p.1‖) ^ (n + 1))⁻¹) *
          (closedBall (0 : En n) Rout).indicator (fun _ ↦ Mg) p.2) ?_ hFm ?_
    · refine Integrable.mul_prod (hw_int.const_mul _) ?_
      exact IntegrableOn.integrable_indicator
        (integrableOn_const (hs := (measure_closedBall_lt_top (x := (0 : En n)) (r := Rout)).ne))
        measurableSet_closedBall
    · refine Eventually.of_forall fun p ↦ ?_
      have hb := hC p.1 p.2
      change ‖(𝐞 ⟪p.1, x⟫ : ℂ) * (xFourierTrunc N ε Rout p.1 p.2 * g (x - p.2))‖ ≤ _
      rw [norm_mul, Circle.norm_coe, one_mul, norm_mul]
      by_cases hzR : p.2 ∈ closedBall (0 : En n) Rout
      · rw [indicator_of_mem hzR] at hb ⊢
        calc ‖xFourierTrunc N ε Rout p.1 p.2‖ * ‖g (x - p.2)‖
            ≤ (C * |L| * ((1 + ‖p.1‖) ^ (n + 1))⁻¹ * ((ε / 2) ^ n)⁻¹) * Mg :=
              mul_le_mul hb (hMg _) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      · rw [indicator_of_notMem hzR] at hb ⊢
        have h0 : ‖xFourierTrunc N ε Rout p.1 p.2‖ = 0 := le_antisymm hb (norm_nonneg _)
        rw [h0, zero_mul, mul_zero]
  have hinner : ∀ ξ : En n, (∫ z, (𝐞 ⟪ξ, x⟫ : ℂ) * (xFourierTrunc N ε Rout ξ z * g (x - z)))
      = (𝐞 ⟪ξ, x⟫ : ℂ) * kop (xFourierTrunc N ε Rout ξ) g x := by
    intro ξ
    rw [kop_apply, integral_const_mul]
  refine ⟨?_, ?_⟩
  · have h := hFi.integral_prod_left
    refine h.congr (Eventually.of_forall fun ξ ↦ ?_)
    exact hinner ξ
  · have hR1 : ∀ z : En n, N x z ≠ 0 → g (x - z) ≠ 0 → rcut (Rout⁻¹ • z) = 1 := by
      intro z hNz hgz
      have hx : ‖x‖ ≤ R := by
        by_contra h
        exact hNz (hN.supp x z (not_le.1 h))
      have hxz : ‖x - z‖ ≤ R := by
        have hmem : x - z ∈ tsupport g := subset_tsupport _ (Function.mem_support.2 hgz)
        have h2 := hgR hmem
        rwa [mem_closedBall, dist_zero_right] at h2
      have hz2 : ‖z‖ ≤ 2 * |R| := by
        calc ‖z‖ = ‖x - (x - z)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le _ _
          _ ≤ R + R := by linarith
          _ ≤ 2 * |R| := by linarith [le_abs_self R]
      refine rcut_eq_one_of_le ?_
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hRout0.le, inv_mul_le_iff₀ hRout0]
      nlinarith [abs_nonneg R]
    have hinv : ∀ z : En n, z ≠ 0 →
        (∫ ξ, (𝐞 ⟪ξ, x⟫ : ℂ) * homKer (xFourier N ξ) z) = N x z := by
      intro z hz
      rw [(hN.fourier_inversion z hz).2 x, Real.fourierInv_eq]
      congr 1
      funext ξ
      rw [Circle.smul_def, smul_eq_mul, (hN.xFourier_eq_homKer ξ).2 z hz]
    have hpt : ∀ z : En n, N x z * (((1 - rcut (ε⁻¹ • z) : ℝ)) : ℂ) * g (x - z)
        = ∫ ξ, (𝐞 ⟪ξ, x⟫ : ℂ) * (xFourierTrunc N ε Rout ξ z * g (x - z)) := by
      intro z
      by_cases hz : z = 0
      · subst hz
        have h1 : rcut (0 : En n) = 1 := rcut_eq_one_of_le (by simp)
        have h0 : ∀ ξ, xFourierTrunc N ε Rout ξ 0 = 0 := fun ξ ↦ by
          simp [xFourierTrunc, smoothTruncate, homKer]
        simp [h1, h0]
      have hfac : ∀ ξ, (𝐞 ⟪ξ, x⟫ : ℂ) * (xFourierTrunc N ε Rout ξ z * g (x - z))
          = ((𝐞 ⟪ξ, x⟫ : ℂ) * homKer (xFourier N ξ) z)
            * ((((1 - rcut (ε⁻¹ • z)) * rcut (Rout⁻¹ • z) : ℝ) : ℂ) * g (x - z)) := by
        intro ξ
        simp only [xFourierTrunc, smoothTruncate]
        ring
      simp_rw [hfac]
      rw [integral_mul_const, hinv z hz]
      by_cases hprod : N x z * g (x - z) = 0
      · calc N x z * (((1 - rcut (ε⁻¹ • z) : ℝ)) : ℂ) * g (x - z)
            = (N x z * g (x - z)) * (((1 - rcut (ε⁻¹ • z) : ℝ)) : ℂ) := by ring
          _ = 0 := by rw [hprod, zero_mul]
          _ = (N x z * g (x - z)) * ((((1 - rcut (ε⁻¹ • z)) * rcut (Rout⁻¹ • z) : ℝ) : ℂ)) := by cas
          _ = _ := by ring
      · have hNz : N x z ≠ 0 := fun h ↦ hprod (by rw [h, zero_mul])
        have hgz : g (x - z) ≠ 0 := fun h ↦ hprod (by rw [h, mul_zero])
        rw [hR1 z hNz hgz, mul_one]
        ring
    calc varTrunc N ε g x
        = ∫ z, ∫ ξ, (𝐞 ⟪ξ, x⟫ : ℂ) * (xFourierTrunc N ε Rout ξ z * g (x - z)) := by
          unfold varTrunc
          exact integral_congr_ae (Eventually.of_forall hpt)
      _ = ∫ ξ, ∫ z, (𝐞 ⟪ξ, x⟫ : ℂ) * (xFourierTrunc N ε Rout ξ z * g (x - z)) :=
          (integral_integral_swap hFi).symm
      _ = ∫ ξ, (𝐞 ⟪ξ, x⟫ : ℂ) * kop (xFourierTrunc N ε Rout ξ) g x := by grind

/-- Joint measurability of the truncated frequency kernels. -/
private theorem VarKernel.minkowski_hyps_aux1 {L R : ℝ} {N : En n → En n → ℂ} (hN : VarKernel L R N)
    (ε Rout : ℝ) :
    AEStronglyMeasurable (fun p : En n × En n ↦ xFourierTrunc N ε Rout p.1 p.2)
      ((volume : Measure (En n)).prod volume) := by
  have hc : Continuous (fun p : En n × En n ↦
      ((((1 - rcut (ε⁻¹ • p.2)) * rcut (Rout⁻¹ • p.2) : ℝ)) : ℂ)) := by
    refine Complex.continuous_ofReal.comp ?_
    refine Continuous.mul ?_ ?_
    · exact continuous_const.sub (rcut_contDiff.continuous.comp (continuous_snd.const_smul ε⁻¹))
    · exact rcut_contDiff.continuous.comp (continuous_snd.const_smul Rout⁻¹)
  exact (hN.varTrunc_eq_fourierInv_aux1).mul hc.aestronglyMeasurable

/-- Joint measurability of the frequency operators applied to `g`. -/
private theorem VarKernel.minkowski_hyps_aux2 {L R : ℝ} {N : En n → En n → ℂ} (hN : VarKernel L R N)
    (ε Rout : ℝ) {g : En n → ℂ} (hg : BoundedCompactSupport g) :
    AEStronglyMeasurable (fun w : En n × En n ↦ kop (xFourierTrunc N ε Rout w.1) g w.2)
      ((volume : Measure (En n)).prod volume) := by
  have hK := hN.minkowski_hyps_aux1 ε Rout
  have hπ : MeasureTheory.QuasiMeasurePreserving
      (Prod.map Prod.fst id : (En n × En n) × En n → En n × En n)
      (((volume : Measure (En n)).prod volume).prod volume)
        ((volume : Measure (En n)).prod volume) :=
    MeasureTheory.QuasiMeasurePreserving.prodMap Measure.quasiMeasurePreserving_fst
      (MeasureTheory.QuasiMeasurePreserving.id _)
  have hσ1 : MeasureTheory.QuasiMeasurePreserving
      (Prod.map Prod.snd id : (En n × En n) × En n → En n × En n)
      (((volume : Measure (En n)).prod volume).prod volume)
        ((volume : Measure (En n)).prod volume) :=
    MeasureTheory.QuasiMeasurePreserving.prodMap Measure.quasiMeasurePreserving_snd
      (MeasureTheory.QuasiMeasurePreserving.id _)
  have hσ : MeasureTheory.QuasiMeasurePreserving (fun q : (En n × En n) × En n ↦ q.1.2 - q.2)
      (((volume : Measure (En n)).prod volume).prod volume) volume :=
    (quasiMeasurePreserving_sub (μ := (volume : Measure (En n)))
      (ν := (volume : Measure (En n)))).comp hσ1
  have hG : AEStronglyMeasurable (fun q : (En n × En n) × En n ↦
      xFourierTrunc N ε Rout q.1.1 q.2 * g (q.1.2 - q.2))
      ((((volume : Measure (En n)).prod volume)).prod volume) :=
    (hK.comp_quasiMeasurePreserving hπ).mul (hg.aesm.comp_quasiMeasurePreserving hσ)
  have h := hG.integral_prod_right'
  have heq : (fun w : En n × En n ↦ kop (xFourierTrunc N ε Rout w.1) g w.2)
      = fun w ↦ ∫ z, xFourierTrunc N ε Rout w.1 z * g (w.2 - z) :=
    funext fun w ↦ kop_apply _ _ _
  rw [heq]
  exact h

/-- The measurability and integrability hypotheses of Minkowski's inequality for the Fourier
representation. -/
private theorem VarKernel.minkowski_hyps {L R : ℝ} {N : En n → En n → ℂ} (hN : VarKernel L R N)
    {ε Rout : ℝ} (hε : 0 < ε) (hεR : ε < Rout) {g : En n → ℂ} (hg : BoundedCompactSupport g) :
    AEStronglyMeasurable
        (Function.uncurry fun ξ x ↦ (𝐞 ⟪ξ, x⟫ : ℂ) * kop (xFourierTrunc N ε Rout ξ) g x)
        (volume.prod volume) ∧
      ∀ h : En n → ℂ, BoundedCompactSupport h →
        Integrable (fun w : En n × En n ↦
          ((𝐞 ⟪w.1, w.2⟫ : ℂ) * kop (xFourierTrunc N ε Rout w.1) g w.2) * starRingEnd ℂ (h w.2))
          (volume.prod volume) := by
  obtain ⟨Mg, hMg⟩ := hg.bdd
  have hRout0 : 0 < Rout := hε.trans hεR
  obtain ⟨C, hC0, hC⟩ := hN.varTrunc_eq_fourierInv_aux2 hε hRout0 (Rout := Rout)
  have hw_int : Integrable (fun ξ : En n ↦ ((1 + ‖ξ‖) ^ (n + 1))⁻¹) volume := by
    have h := integrable_one_add_norm (E := En n) (μ := volume) (r := (n : ℝ) + 1)
      (by rw [finrank_euclideanSpace_fin]; linarith)
    refine h.congr (Eventually.of_forall fun ξ ↦ ?_)
    change (1 + ‖ξ‖) ^ (-((n : ℝ) + 1)) = ((1 + ‖ξ‖) ^ (n + 1))⁻¹
    rw [Real.rpow_neg (by positivity), show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have he : Continuous (fun w : En n × En n ↦ (𝐞 ⟪w.1, w.2⟫ : ℂ)) :=
    continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_fst.inner continuous_snd))
  have hkop := hN.minkowski_hyps_aux2 ε Rout hg
  have hΦ : AEStronglyMeasurable
      (Function.uncurry fun ξ x ↦ (𝐞 ⟪ξ, x⟫ : ℂ) * kop (xFourierTrunc N ε Rout ξ) g x)
      (volume.prod volume) := by fun_prop
  refine ⟨hΦ, fun h hh ↦ ?_⟩
  have hkb : ∀ ξ x : En n, ‖kop (xFourierTrunc N ε Rout ξ) g x‖
      ≤ (C * |L| * ((ε / 2) ^ n)⁻¹ * Mg * (volume : Measure (En n)).real
        (closedBall (0 : En n) Rout))
        * ((1 + ‖ξ‖) ^ (n + 1))⁻¹ := by
    intro ξ x
    rw [kop_apply]
    have hbi : Integrable ((closedBall (0 : En n) Rout).indicator
        (fun _ ↦ C * |L| * ((1 + ‖ξ‖) ^ (n + 1))⁻¹ * ((ε / 2) ^ n)⁻¹ * Mg)) volume :=
      IntegrableOn.integrable_indicator
        (integrableOn_const (hs := (measure_closedBall_lt_top (x := (0 : En n)) (r := Rout)).ne))
        measurableSet_closedBall
    refine (norm_integral_le_of_norm_le hbi (Eventually.of_forall fun z ↦ ?_)).trans (le_of_eq ?_)
    · rw [norm_mul]
      have hb := hC ξ z
      by_cases hzR : z ∈ closedBall (0 : En n) Rout
      · rw [indicator_of_mem hzR] at hb ⊢
        exact mul_le_mul hb (hMg _) (norm_nonneg _) (by positivity)
      · rw [indicator_of_notMem hzR] at hb ⊢
        have h0 : ‖xFourierTrunc N ε Rout ξ z‖ = 0 := le_antisymm hb (norm_nonneg _)
        rw [h0, zero_mul]
    · rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
      ring
  refine Integrable.mono' (g := fun w : En n × En n ↦
      ((C * |L| * ((ε / 2) ^ n)⁻¹ * Mg * (volume : Measure (En n)).real
        (closedBall (0 : En n) Rout))
        * ((1 + ‖w.1‖) ^ (n + 1))⁻¹) * ‖h w.2‖) ?_ ?_ ?_
  · exact (hw_int.const_mul _).mul_prod hh.integrable.norm
  · exact hΦ.mul (Complex.continuous_conj.comp_aestronglyMeasurable hh.aesm.comp_snd)
  · refine Eventually.of_forall fun w ↦ ?_
    change ‖(𝐞 ⟪w.1, w.2⟫ : ℂ) * kop (xFourierTrunc N ε Rout w.1) g w.2 * starRingEnd ℂ (h w.2)‖ ≤ _
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hkb w.1 w.2) (norm_nonneg _)

/-- The `L^p` bound for variable kernels: for `1 < p < ∞` there is `C` such that
`|varTrunc N ε g|_{L^p} ≤ C |g|_{L^p}` for every variable kernel with constants `L` and `R`, every
`0 < ε < 1` and every `g` supported in `B_R`. -/
theorem varKernel_Lp (n : ℕ) (hn : 0 < n) (L R p : ℝ) (hp : 1 < p) :
    ∃ C, 0 ≤ C ∧ ∀ N : En n → En n → ℂ, VarKernel L R N → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ g : En n → ℂ, BoundedCompactSupport g → tsupport g ⊆ closedBall 0 R →
        eLpNorm (varTrunc N ε g) (ENNReal.ofReal p) volume
          ≤ ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by
  obtain ⟨CA, hCA0, hCA⟩ := VarKernel.angularPart_xFourier n R
  obtain ⟨C₁, hC₁0, hC₁⟩ := smoothTrunc_Lp_linear n hn p hp
  have hw0 : ∀ ξ : En n, 0 ≤ ((1 + ‖ξ‖) ^ (n + 1))⁻¹ := fun ξ ↦ by positivity
  have hw_int : Integrable (fun ξ : En n ↦ ((1 + ‖ξ‖) ^ (n + 1))⁻¹) volume := by
    have h := integrable_one_add_norm (E := En n) (μ := volume) (r := (n : ℝ) + 1)
      (by rw [finrank_euclideanSpace_fin]; linarith)
    refine h.congr (Eventually.of_forall fun ξ ↦ ?_)
    change (1 + ‖ξ‖) ^ (-((n : ℝ) + 1)) = ((1 + ‖ξ‖) ^ (n + 1))⁻¹
    rw [Real.rpow_neg (by positivity), show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  refine ⟨C₁ * (CA * max L 0) * ∫ ξ : En n, ((1 + ‖ξ‖) ^ (n + 1))⁻¹, by positivity, ?_⟩
  intro N hN ε hε hε1 g hg hgR
  have hL0 : 0 ≤ L := by
    have h := hN.bound 0 (Nat.zero_le _) 0 (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ))
      (by simp)
    exact (norm_nonneg _).trans h
  have hmax : max L 0 = L := max_eq_left hL0
  have hRout : 4 * (|R| + 1) ≤ 4 * (|R| + 1) := le_rfl
  have hεR : ε < 4 * (|R| + 1) := by grind
  have h1 : varTrunc N ε g
      = fun x ↦ ∫ ξ, (𝐞 ⟪ξ, x⟫ : ℂ) * kop (xFourierTrunc N ε (4 * (|R| + 1)) ξ) g x := by
    funext x
    exact (hN.varTrunc_eq_fourierInv hε hε1 hRout hg hgR x).2
  obtain ⟨hΦm, hΦint⟩ := hN.minkowski_hyps hε hεR hg
  have h2 := eLpNorm_integral_le_lintegral_eLpNorm (volume : Measure (En n))
    (Real.HolderConjugate.conjExponent hp)
    (fun ξ x ↦ (𝐞 ⟪ξ, x⟫ : ℂ) * kop (xFourierTrunc N ε (4 * (|R| + 1)) ξ) g x) hΦm hΦint
  rw [h1]
  refine h2.trans ?_
  have h3 : ∀ ξ : En n,
      eLpNorm (fun x ↦ (𝐞 ⟪ξ, x⟫ : ℂ) * kop (xFourierTrunc N ε (4 * (|R| + 1)) ξ) g x)
        (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal (C₁ * (CA * L)) * ENNReal.ofReal (((1 + ‖ξ‖) ^ (n + 1))⁻¹)
        * eLpNorm g (ENNReal.ofReal p) volume := by
    intro ξ
    have hA := hCA L N hN ξ
    have hLp := hC₁ (CA * L * ((1 + ‖ξ‖) ^ (n + 1))⁻¹) (xFourier N ξ) (by positivity) hA
      ε (4 * (|R| + 1)) hε hεR g hg
    have hc : Continuous fun z : En n ↦
        ((((1 - rcut (ε⁻¹ • z)) * rcut ((4 * (|R| + 1))⁻¹ • z) : ℝ)) : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_const.sub (rcut_contDiff.continuous.comp
        (continuous_const_smul ε⁻¹))).mul (rcut_contDiff.continuous.comp
        (continuous_const_smul (4 * (|R| + 1))⁻¹)))
    have hKm : AEStronglyMeasurable (xFourierTrunc N ε (4 * (|R| + 1)) ξ) volume :=
      (aestronglyMeasurable_homKer hA).mul hc.aestronglyMeasurable
    have hkm := kop_aestronglyMeasurable_of_aesm hKm hg.aesm
    have hem : Continuous fun x : En n ↦ (𝐞 ⟪ξ, x⟫ : ℂ) :=
      continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_const.inner continuous_id))
    have hn' : eLpNorm (fun x ↦ (𝐞 ⟪ξ, x⟫ : ℂ) * kop (xFourierTrunc N ε (4 * (|R| + 1)) ξ) g x)
        (ENNReal.ofReal p) volume
        = eLpNorm (kop (xFourierTrunc N ε (4 * (|R| + 1)) ξ) g) (ENNReal.ofReal p) volume :=
      eLpNorm_congr_norm_ae (hem.aestronglyMeasurable.mul hkm) hkm
        (Eventually.of_forall fun x ↦ by rw [norm_mul, Circle.norm_coe, one_mul])
    rw [hn']
    refine hLp.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  have hmeas : Measurable fun ξ : En n ↦ ENNReal.ofReal (((1 + ‖ξ‖) ^ (n + 1))⁻¹) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_const.add continuous_norm).pow _).inv₀
        (fun ξ ↦ (pow_pos (add_pos_of_pos_of_nonneg one_pos (norm_nonneg ξ)) _).ne')).measurable
  calc ∫⁻ ξ, eLpNorm (fun x ↦ (𝐞 ⟪ξ, x⟫ : ℂ) * kop (xFourierTrunc N ε (4 * (|R| + 1)) ξ) g x)
          (ENNReal.ofReal p) volume
      ≤ ∫⁻ ξ : En n, ENNReal.ofReal (C₁ * (CA * L)) * ENNReal.ofReal (((1 + ‖ξ‖) ^ (n + 1))⁻¹)
          * eLpNorm g (ENNReal.ofReal p) volume := lintegral_mono h3
    _ = ENNReal.ofReal (C₁ * (CA * L)) * (∫⁻ ξ : En n, ENNReal.ofReal (((1 + ‖ξ‖) ^ (n + 1))⁻¹))
          * eLpNorm g (ENNReal.ofReal p) volume := by
        rw [lintegral_mul_const _ (hmeas.const_mul _), lintegral_const_mul _ hmeas]
    _ = ENNReal.ofReal (C₁ * (CA * L)) * ENNReal.ofReal (∫ ξ : En n, ((1 + ‖ξ‖) ^ (n + 1))⁻¹)
          * eLpNorm g (ENNReal.ofReal p) volume := by
        rw [← ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall hw0)]
    _ = ENNReal.ofReal (C₁ * (CA * max L 0) * ∫ ξ : En n, ((1 + ‖ξ‖) ^ (n + 1))⁻¹)
          * eLpNorm g (ENNReal.ofReal p) volume := by
        rw [hmax, ← ENNReal.ofReal_mul (by positivity)]

/-- The ray moment `∫_0^∞ η (x + r θ) r^k dr`. -/
@[expose] def rayMoment (η : En n → ℝ) (k : ℕ) (x θ : En n) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), η (x + r • θ) * r ^ k

/-- The top-order part `zᵢ |z|^(-n) rayMoment η (n - 1) x (z / |z|)` of the component `i` of
Bogovskii's kernel, homogeneous of degree `1 - n` in `z`. -/
@[expose] def bogTop (η : En n → ℝ) (i : Fin n) (x z : En n) : ℝ :=
  z i * (‖z‖ ^ n)⁻¹ * rayMoment η (n - 1) x (‖z‖⁻¹ • z)

/-- The Calderón-Zygmund kernel `∂ⱼ bogTop η i x z`, homogeneous of degree `-n` in `z`. -/
@[expose] def bogCZ (η : En n → ℝ) (i j : Fin n) (x z : En n) : ℝ :=
  fderiv ℝ (bogTop η i x) z (EuclideanSpace.single j (1 : ℝ))

/-- The weakly singular remainder `∂ⱼ (bogKer η x z)ᵢ - bogCZ η i j x z`. -/
@[expose] def bogWeak (η : En n → ℝ) (i j : Fin n) (x z : En n) : ℝ :=
  fderiv ℝ (fun w ↦ (bogKer η x w) i) z (EuclideanSpace.single j (1 : ℝ)) - bogCZ η i j x z

/-- A smooth bump equal to one on the ball of radius `|R| + 1` and supported in the ball of radius
`|R| + 2`. -/
@[expose] def plateau (R : ℝ) : ContDiffBump (0 : En n) :=
  ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩

/-- The Calderón-Zygmund kernel localised in `x` by the plateau bump. -/
@[expose] def bogCZloc (η : En n → ℝ) (R₁ : ℝ) (i j : Fin n) (x z : En n) : ℂ :=
  (((plateau R₁ : ContDiffBump (0 : En n)) x * bogCZ η i j x z : ℝ) : ℂ)

/-- The truncated component `i` of `bogOp η (∂ⱼ g)`, with the cutoff `1 - rcut (z / ε)`. -/
@[expose] def bogTruncD (η : En n → ℝ) (i j : Fin n) (ε : ℝ) (g : En n → ℝ) (x : En n) : ℝ :=
  ∫ z, fderiv ℝ g (x - z) (EuclideanSpace.single j (1 : ℝ)) * (bogKer η x z) i *
    (1 - rcut (ε⁻¹ • z))

/-- The truncated operator with the weakly singular kernel. -/
@[expose] def bogWeakOp (η : En n → ℝ) (i j : Fin n) (ε : ℝ) (g : En n → ℝ) (x : En n) : ℝ :=
  ∫ z, g (x - z) * bogWeak η i j x z * (1 - rcut (ε⁻¹ • z))

/-- The truncated operator with the Calderón-Zygmund kernel. -/
@[expose] def bogCZOp (η : En n → ℝ) (i j : Fin n) (ε : ℝ) (g : En n → ℝ) (x : En n) : ℝ :=
  ∫ z, g (x - z) * bogCZ η i j x z * (1 - rcut (ε⁻¹ • z))

/-- The boundary term from moving `∂ⱼ` off `g` onto the cutoff, in the scaled variable `z = ε w`. -/
@[expose] def bogBdry (η : En n → ℝ) (i j : Fin n) (ε : ℝ) (g : En n → ℝ) (x : En n) : ℝ :=
  ∫ w, g (x - ε • w) * (ε ^ (n - 1) * (bogKer η x (ε • w)) i) *
    fderiv ℝ rcut w (EuclideanSpace.single j (1 : ℝ))

end BoussinesqBlowup.Lit.CalderonZygmund
