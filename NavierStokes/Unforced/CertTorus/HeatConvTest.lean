/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.KernelStatementsIntegral
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Complex.Numbers

/-!
# The heat flow of a test field is its convolution with the heat kernel

For a test field `ψ` and `τ > 0`, the convolution `heatConv τ ψ` with the heat kernel is a decay
field, and its embedding in `X` is the heat flow of the embedding of `ψ`:
`heatX τ (embedX ψ) = embedX (heatConv τ ψ)`. `Breakdown.FarField.heatConvTest_of_heat` proves this
proposition, `HeatConvTest`, from the bounds `HeatKernelBounds` of the heat kernel. Its conclusion
is a hypothesis of `Breakdown.FarField.heatVelocity_of_heatConvTest` and of
`Breakdown.FarField.bilinTestKernel_of_kernel`, both used in
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed`.

## Motivation

On the Fourier side the heat flow `heatX τ` is a multiplier. The integral equation of a
profile uses the heat kernel in physical space. This module identifies the two for test
fields: the convolution `heatConv τ ψ` of a test field with the heat kernel is a decay field,
and its embedding is `heatX τ` of the embedding of `ψ`. This is the proposition
`HeatConvTest`. It serves the integral equation of an orbit in the proof that a weak profile
gives a profile, on the way from a cell system to the statement on the torus (question
`unforced`).

## The idea

The convolution of the Gaussian with a smooth field of compact support is smooth, and
derivatives pass to the field, so the divergence stays zero. The bound of the heat kernel by
`C (|x| + √τ)⁻³` gives the decay `K/(1 + |y|)²` of the convolution of any continuous field of
compact support; applied to the field and to its derivative it gives the decay asked of a
decay field. The Fourier transform of the Gaussian is the heat factor `e^{-4π²τ|ξ|²}`, so the
transform of the convolution is the heat factor times the transform of the field. The
embedding into `X` is built from the transforms of the partial derivatives, and these commute
with the convolution.

## Main results

* **all** `Breakdown.FarField.heatConvTest_of_heat`: `HeatKernelBounds` and
  `HeatKernelPartials` imply `HeatConvTest`: for a test field `ψ` and `τ > 0`,
  `heatConv τ ψ` is a decay field and `heatX τ (embedX ψ) = embedX (heatConv τ ψ)`.
* **all** `Breakdown.FarField.Internal.HeatConvolution.isDecayField_heatConv`: under
  `HeatKernelBounds`, `heatConv τ ψ` is a decay field for a test field `ψ` and `τ > 0`.
* **general lemma** `Breakdown.FarField.Internal.HeatConvolution.gaussConv_bound`: under
  `HeatKernelBounds`, for a continuous `g` of compact support and `τ > 0` there is `K ≥ 0`
  with `‖(G_τ ⋆ g)(y)‖ ≤ K/(1 + ‖y‖)²`.
* **general lemma** `Breakdown.FarField.Internal.HeatConvolution.hasFDerivAt_gaussConv`,
  `Breakdown.FarField.Internal.HeatConvolution.contDiff_gaussConv`: for `g` of compact
  support, the derivative of `G_τ ⋆ g` is `G_τ ⋆ ∇g`, and `G_τ ⋆ g` is as smooth as `g`.
* **general lemma** `Breakdown.FarField.Internal.HeatConvolution.fourier_heatKernelC`: for `τ > 0`
  the Fourier transform of the heat kernel at `ξ` is `heatFactor τ ξ`.
* **general lemma** `Breakdown.FarField.Internal.HeatConvolution.fourier_gaussConv`: for a
  continuous `g` of compact support, the Fourier transform of `G_τ ⋆ g` is `heatFactor τ ξ` times
  that of `g`.
* **all** `Breakdown.FarField.Internal.HeatConvolution.ofGrad_heatConv`: under
  `HeatKernelBounds`, `ofGrad (heatConv τ ψ) = heatL2 τ (ofGrad ψ)` for a test field `ψ`.

There are 20 further declarations: the convolution `gaussConv` with values in any normed
space, the complex heat kernel, integrability, and the partial derivatives of a test field.

## Relations

`Breakdown.FarField.HeatConvTest` and `Breakdown.FarField.heatConv` are defined in
`NavierStokes.Unforced.CertTorus.KernelStatementsIdentify`. The hypotheses are proved in
`NavierStokes.Unforced.CertTorus.HeatKernelBounds` and
`NavierStokes.Unforced.CertTorus.HeatKernelPartials`; the proof uses only the first. The
theorem is used in
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed`; its conclusion is a hypothesis of
`Breakdown.FarField.heatVelocity_of_heatConvTest` and of
`Breakdown.FarField.bilinTestKernel_of_kernel`.

## What stays open

Nothing: the implication is proved as stated, for test fields. The passage to all elements of
`X` is made in `NavierStokes.Unforced.CertTorus.HeatVelocity`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter
open scoped ContDiff FourierTransform

noncomputable section

namespace Breakdown.FarField

open Freq

namespace Internal.HeatConvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def gaussConv (τ : ℝ) (g : Space → E) (y : Space) : E := ∫ t, heatKernel τ (y - t) • g t

theorem heatConv_eq (τ : ℝ) (f : Space → Space) : heatConv τ f = gaussConv τ f := rfl

theorem heatKernel_pos {τ : ℝ} (hτ : 0 < τ) (x : Space) : 0 < heatKernel τ x := by
  unfold heatKernel
  have : 0 < 4 * π * τ := by positivity
  exact mul_pos (Real.rpow_pos_of_pos this _) (Real.exp_pos _)

theorem gaussConv_eq_convolution (τ : ℝ) (g : Space → E) :
    gaussConv τ g = convolution (heatKernel τ) g (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  funext y
  rw [convolution_lsmul_swap]
  rfl

theorem contDiff_gaussConv {τ : ℝ} {g : Space → E} (hc : HasCompactSupport g) {n : ℕ∞}
    (hg : ContDiff ℝ n g) : ContDiff ℝ n (gaussConv τ g) := by
  rw [gaussConv_eq_convolution]
  exact hc.contDiff_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    (continuous_heatKernel τ).locallyIntegrable hg

theorem hasFDerivAt_gaussConv {τ : ℝ} {g : Space → E} (hc : HasCompactSupport g)
    (hg : ContDiff ℝ 1 g) (x : Space) :
    HasFDerivAt (gaussConv τ g) (gaussConv τ (fderiv ℝ g) x) x := by
  have h := hc.hasFDerivAt_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    (continuous_heatKernel τ).locallyIntegrable hg x
  have e : convolution (heatKernel τ) (fderiv ℝ g)
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompR Space) volume x = gaussConv τ (fderiv ℝ g) x := by
    rw [convolution_eq_swap]
    rfl
  rw [e, ← gaussConv_eq_convolution] at h
  exact h

theorem integrable_smul {τ : ℝ} {g : Space → E} (hg : Continuous g) (hc : HasCompactSupport g)
    (y : Space) : Integrable (fun t => heatKernel τ (y - t) • g t) := by
  refine Continuous.integrable_of_hasCompactSupport
    (((continuous_heatKernel τ).comp (continuous_const.sub continuous_id)).smul hg) ?_
  exact HasCompactSupport.smul_left (f := fun t => heatKernel τ (y - t)) hc

/-- If `HeatKernelBounds` holds, then for a continuous `g` of compact support and `τ > 0` there is
`K ≥ 0` with `‖gaussConv τ g y‖ ≤ K/(1 + ‖y‖)²` for all `y`. Here `gaussConv τ g` is the convolution
of `g` with the heat kernel at time `τ`. -/
theorem gaussConv_bound (hB : HeatKernelBounds) {τ : ℝ} (hτ : 0 < τ) {g : Space → E}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ K, 0 ≤ K ∧ ∀ y, ‖gaussConv τ g y‖ ≤ K / (1 + ‖y‖) ^ 2 := by
  obtain ⟨C, hC⟩ := hB
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  set s := Real.sqrt τ with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 hτ
  have hC0 : 0 ≤ C := by
    have h0 := (hC τ hτ 0).1
    have hp := heatKernel_pos hτ (0 : Space)
    have : 0 < C / (‖(0 : Space)‖ + s) ^ 3 := lt_of_lt_of_le hp h0
    rw [norm_zero, zero_add] at this
    exact (div_pos_iff_of_pos_right (by positivity)).1 this |>.le
  set B := 1 + (1 + |R|) / s with hB_def
  have hB0 : 0 < B := by positivity
  set A := C * B ^ 2 / s with hA_def
  have hA0 : 0 ≤ A := by positivity
  have hgi : Integrable (fun t => ‖g t‖) := (hg.integrable_of_hasCompactSupport hc).norm
  refine ⟨A * ∫ t, ‖g t‖, mul_nonneg hA0 (integral_nonneg fun t => norm_nonneg _), fun y => ?_⟩
  have hpt : ∀ t, ‖heatKernel τ (y - t) • g t‖ ≤ A / (1 + ‖y‖) ^ 2 * ‖g t‖ := by
    intro t
    by_cases ht : g t = 0
    · rw [ht, smul_zero, norm_zero, mul_zero]
    have htR : ‖t‖ ≤ R := by
      have := hR (subset_tsupport g ht)
      simpa using this
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (heatKernel_pos hτ _)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    set u := ‖y - t‖ + s with hu_def
    have hu : s ≤ u := by simp [hu_def, norm_nonneg]
    have hu0 : 0 < u := lt_of_lt_of_le hs hu
    have hy : ‖y‖ ≤ ‖y - t‖ + R := by
      have := norm_le_norm_sub_add y t
      linarith
    have hyB : 1 + ‖y‖ ≤ B * u := by
      have h1 : (1 + |R|) / s * s ≤ (1 + |R|) / s * u :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      have h2 : (1 + |R|) / s * s = 1 + |R| := by field_simp
      have h3 : R ≤ |R| := le_abs_self R
      have h4 : ‖y - t‖ ≤ u := by simp [hu_def, hs.le]
      rw [hB_def]
      nlinarith
    have h1 := (hC τ hτ (y - t)).1
    calc heatKernel τ (y - t) ≤ C / u ^ 3 := h1
      _ ≤ C / (s * u ^ 2) := by
          apply div_le_div_of_nonneg_left hC0 (by positivity)
          have : s * u ^ 2 ≤ u * u ^ 2 := mul_le_mul_of_nonneg_right hu (by positivity)
          nlinarith
      _ = A / (B * u) ^ 2 := by
          rw [hA_def]
          field_simp
      _ ≤ A / (1 + ‖y‖) ^ 2 := by
          apply div_le_div_of_nonneg_left hA0 (by positivity)
          exact pow_le_pow_left₀ (by positivity) hyB 2
  calc ‖gaussConv τ g y‖ ≤ ∫ t, A / (1 + ‖y‖) ^ 2 * ‖g t‖ :=
        norm_integral_le_of_norm_le (hgi.const_mul _) (Eventually.of_forall hpt)
    _ = A * (∫ t, ‖g t‖) / (1 + ‖y‖) ^ 2 := by
        rw [integral_const_mul]
        ring

def traceCLM : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  ∑ i : Fin 3, (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ Space (unitVector i))

theorem traceCLM_apply (A : Space →L[ℝ] Space) : traceCLM A = ∑ i : Fin 3, A (unitVector i) i := by
  simp [traceCLM]

theorem fderiv_gaussConv {τ : ℝ} {ψ : Space → Space} (hψ : IsTestField ψ) (x : Space) :
    fderiv ℝ (gaussConv τ ψ) x = gaussConv τ (fderiv ℝ ψ) x :=
  (hasFDerivAt_gaussConv hψ.2.1 (hψ.1.of_le (by simp)) x).fderiv

/-- If `HeatKernelBounds` holds, `heatConv τ ψ` is a decay field (`IsDecayField`) for a test field
`ψ` and `τ > 0`. -/
theorem isDecayField_heatConv (hB : HeatKernelBounds) {ψ : Space → Space} (hψ : IsTestField ψ)
    {τ : ℝ} (hτ : 0 < τ) : IsDecayField (heatConv τ ψ) := by
  rw [heatConv_eq]
  have hc1 : Continuous (fderiv ℝ ψ) := hψ.1.continuous_fderiv (by simp)
  have hcs1 : HasCompactSupport (fderiv ℝ ψ) := hψ.2.1.fderiv (𝕜 := ℝ)
  refine ⟨contDiff_gaussConv hψ.2.1 hψ.1, fun y => ?_, ?_⟩
  · have hi := integrable_smul (τ := τ) hc1 hcs1 y
    have e1 : divergenceAt (gaussConv τ ψ) y = traceCLM (fderiv ℝ (gaussConv τ ψ) y) := by
      rw [traceCLM_apply]
      rfl
    have : CompleteSpace (Space →L[ℝ] Space) := complete_of_proper
    rw [e1, fderiv_gaussConv hψ, gaussConv, ← traceCLM.integral_comp_comm hi]
    have e2 : ∀ t, traceCLM (heatKernel τ (y - t) • fderiv ℝ ψ t) = 0 := by
      intro t
      rw [map_smul, traceCLM_apply]
      have := hψ.2.2 t
      unfold divergenceAt at this
      rw [this, smul_zero]
    simp [e2]
  · obtain ⟨K1, hK1, h1⟩ := gaussConv_bound hB hτ (τ := τ) hψ.1.continuous hψ.2.1
    obtain ⟨K2, hK2, h2⟩ := gaussConv_bound hB hτ (τ := τ) hc1 hcs1
    refine ⟨K1 + K2, fun y => ⟨?_, ?_⟩⟩
    · have hy : 1 ≤ 1 + ‖y‖ := by simp
      calc ‖gaussConv τ ψ y‖ ≤ K1 / (1 + ‖y‖) ^ 2 := h1 y
        _ ≤ K1 / (1 + ‖y‖) := by
            apply div_le_div_of_nonneg_left hK1 (by positivity)
            nlinarith
        _ ≤ (K1 + K2) / (1 + ‖y‖) := by
            apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    · rw [fderiv_gaussConv hψ]
      calc ‖gaussConv τ (fderiv ℝ ψ) y‖ ≤ K2 / (1 + ‖y‖) ^ 2 := h2 y
        _ ≤ (K1 + K2) / (1 + ‖y‖) ^ 2 := by
            apply div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem partialField_heatConv {τ : ℝ} {ψ : Space → Space} (hψ : IsTestField ψ) (k : Fin 3) :
    partialField (heatConv τ ψ) k = heatConv τ (partialField ψ k) := by
  funext x
  have hi := integrable_smul (τ := τ) (hψ.1.continuous_fderiv (by simp)) (hψ.2.1.fderiv (𝕜 := ℝ)) x
  unfold partialField
  rw [heatConv_eq, fderiv_gaussConv hψ, gaussConv, ContinuousLinearMap.integral_apply hi]
  rfl

def heatKernelC (τ : ℝ) (x : Space) : ℂ := ((heatKernel τ x : ℝ) : ℂ)

theorem heatKernelC_eq {τ : ℝ} (x : Space) :
    heatKernelC τ x = (((4 * π * τ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (-((1 / (4 * τ) : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2) := by
  unfold heatKernelC heatKernel
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

theorem integrable_heatKernelC {τ : ℝ} (hτ : 0 < τ) : Integrable (heatKernelC τ) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (re_ofReal_one_div_four_mul_pos hτ) 0 (0 : Space)).const_mul
    (((4 * π * τ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [heatKernelC_eq, zero_mul, add_zero]

/-- For `τ > 0` the Fourier transform of the heat kernel at `ξ` is `heatFactor τ ξ`. -/
theorem fourier_heatKernelC {τ : ℝ} (hτ : 0 < τ) (ξ : Space) :
    𝓕 (heatKernelC τ) ξ = ((heatFactor τ ξ : ℝ) : ℂ) := by
  have hG := fourier_gaussian_innerProductSpace (re_ofReal_one_div_four_mul_pos hτ) ξ
  have e : heatKernelC τ = fun x => (((4 * π * τ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (-((1 / (4 * τ) : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2) := funext heatKernelC_eq
  rw [e, Real.fourier_eq']
  rw [Real.fourier_eq'] at hG
  simp_rw [smul_eq_mul] at hG ⊢
  simp_rw [mul_left_comm _ (((4 * π * τ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)]
  rw [integral_const_mul, hG, finrank_euclideanSpace_fin]
  have e1 : (π : ℂ) / ((1 / (4 * τ) : ℝ) : ℂ) = ((4 * π * τ : ℝ) : ℂ) := by
    push_cast
    field_simp
  have e2 : ((3 : ℕ) : ℂ) / 2 = ((3 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  have hp : (0 : ℝ) < 4 * π * τ := by positivity
  rw [e1, e2, ← Complex.ofReal_cpow hp.le, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add hp, heatFactor, max_eq_left hτ.le, Complex.ofReal_exp]
  norm_num
  congr 1
  field_simp

theorem complexify_gaussConv {τ : ℝ} {g : Space → Space} (hg : Continuous g)
    (hc : HasCompactSupport g) :
    (fun y => complexifyVec (gaussConv τ g y)) =
      convolution (heatKernelC τ) (fun y => complexifyVec (g y)) (ContinuousLinearMap.lsmul ℂ ℂ)
        volume := by
  funext y
  rw [convolution_lsmul_swap, gaussConv, ← complexifyVec.integral_comp_comm (integrable_smul hg hc y)]
  congr 1
  funext t
  ext i
  simp [complexifyVec, heatKernelC]

/-- For `τ > 0` and a continuous `g` of compact support, the Fourier transform of `gaussConv τ g` at
`ξ` is `heatFactor τ ξ` times that of `g`. -/
theorem fourier_gaussConv {τ : ℝ} (hτ : 0 < τ) {g : Space → Space} (hg : Continuous g)
    (hc : HasCompactSupport g) (ξ : Space) :
    𝓕 (fun y => complexifyVec (gaussConv τ g y)) ξ =
      heatFactor τ ξ • 𝓕 (fun y => complexifyVec (g y)) ξ := by
  have hgi : Integrable (fun y => complexifyVec (g y)) :=
    (complexifyVec.continuous.comp hg).integrable_of_hasCompactSupport (hc.comp_left (map_zero _))
  rw [complexify_gaussConv hg hc, Real.fourier_smul_convolution_eq (integrable_heatKernelC hτ) hgi,
    fourier_heatKernelC hτ]
  exact (Complex.coe_smul _ _).symm

theorem complexify_toLp {f : Space → Space} (hf : MemLp f 2 volume) :
    complexify (toLpOrZero 2 f) = toLpOrZero 2 (fun y => complexifyVec (f y)) := by
  have hm : MemLp (fun y => complexifyVec (f y)) 2 volume := complexifyVec.comp_memLp' hf
  have e : toLpOrZero 2 (fun y => complexifyVec (f y)) = hm.toLp _ := by
    unfold toLpOrZero
    rw [dite_eq_left hm]
  rw [e]
  apply Lp.ext
  filter_upwards [Freq.ae_complexify f hf, hm.coeFn_toLp] with y e1 e2
  rw [e1, e2]

theorem fourierR_heatConv (hB : HeatKernelBounds) {τ : ℝ} (hτ : 0 < τ) {g : Space → Space}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    freqTrR (complexify (toLpOrZero 2 (heatConv τ g))) =
      heatL2 τ (freqTrR (complexify (toLpOrZero 2 g))) := by
  have hcont : Continuous (heatConv τ g) :=
    (contDiff_gaussConv (n := 0) hc (contDiff_zero.2 hg)).continuous
  have g1 : Integrable g := hg.integrable_of_hasCompactSupport hc
  have g2 : MemLp g 2 volume := hg.memLp_of_hasCompactSupport hc
  have h1 : Integrable (heatConv τ g) := by
    rw [heatConv_eq, gaussConv_eq_convolution]
    exact (integrable_heatKernel hτ).integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) g1
  obtain ⟨K, hK, hKb⟩ := gaussConv_bound hB hτ hg hc
  have hbd : ∀ y, ‖heatConv τ g y‖ ≤ K := fun y =>
    (hKb y).trans (div_le_self hK (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))))
  have h2 : MemLp (heatConv τ g) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
    refine (h1.norm.const_mul K).mono' (hcont.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
    exact mul_le_mul_of_nonneg_right (hbd y) (norm_nonneg _)
  have hG1 : MemLp (fun y => complexifyVec (heatConv τ g y)) 1 volume :=
    complexifyVec.comp_memLp' (memLp_one_iff_integrable.2 h1)
  have hG2 : MemLp (fun y => complexifyVec (heatConv τ g y)) 2 volume := complexifyVec.comp_memLp' h2
  have hg1 : MemLp (fun y => complexifyVec (g y)) 1 volume :=
    complexifyVec.comp_memLp' (memLp_one_iff_integrable.2 g1)
  have hg2 : MemLp (fun y => complexifyVec (g y)) 2 volume := complexifyVec.comp_memLp' g2
  rw [complexify_toLp h2, complexify_toLp g2]
  apply Lp.ext
  filter_upwards [freqTrL1L2.1 _ hG1 hG2,
    Breakdown.Freq.Internal.Heat.heat_ae Breakdown.Freq.fieldOpRealized τ
      (freqTrR (toLpOrZero 2 (fun y => complexifyVec (g y)))),
    freqTrL1L2.1 _ hg1 hg2] with ξ e1 e2 e3
  change (freqTrL2 (toLpOrZero 2 (fun y => complexifyVec (heatConv τ g y))) : Space → Coef) ξ = _
  rw [e1, e2]
  change _ = heatFactor τ ξ • (freqTrL2 (toLpOrZero 2 (fun y => complexifyVec (g y))) :
    Space → Coef) ξ
  rw [e3, heatConv_eq, fourier_gaussConv hτ hg hc]

/-- Under `ofGrad`, the heat convolution of a test field becomes the heat multiplier `heatL2 τ`.
Given `HeatKernelBounds`, `τ > 0` and a test field `ψ`,
`ofGrad (heatConv τ ψ) = heatL2 τ (ofGrad ψ)`. The proof works term by term in the sum that defines
`ofGrad`: a partial derivative commutes with the convolution
(`Breakdown.FarField.Internal.HeatConvolution.partialField_heatConv`), the Fourier transform of a
heat convolution is the heat factor times the transform
(`Breakdown.FarField.Internal.HeatConvolution.fourierR_heatConv`), and `heatL2 τ` commutes with the
multiplier `gradSymbol k` of `ofGrad`. -/
theorem ofGrad_heatConv (hB : HeatKernelBounds) {τ : ℝ} (hτ : 0 < τ) {ψ : Space → Space}
    (hψ : IsTestField ψ) : ofGrad (heatConv τ ψ) = heatL2 τ (ofGrad ψ) := by
  unfold ofGrad
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [partialField_heatConv hψ k, fourierR_heatConv hB hτ (Freq.continuous_partialField hψ k)
    (Freq.Internal.VelocityInjective.partialField_hasCompactSupport _ hψ k)]
  exact Breakdown.Freq.Internal.Heat.heat_comm Breakdown.Freq.fieldOpRealized τ id _
    (QuasiMeasurePreserving.id volume) (fun _ => rfl) _

end Internal.HeatConvolution

open Internal.HeatConvolution in
/-- The heat flow `heatX τ` of an embedded test field is the embedded convolution with the heat
kernel. If `HeatKernelBounds` holds, then for a test field `ψ` and `τ > 0`, `heatConv τ ψ` is a
decay field and `heatX τ (embedX ψ) = embedX (heatConv τ ψ)`, which is `HeatConvTest`; the
hypothesis `HeatKernelPartials` is not used. The proof gets the decay from
`Breakdown.FarField.Internal.HeatConvolution.isDecayField_heatConv` and compares the two sides in
`L²`, where both embeddings are given by `ofGrad`, with
`Breakdown.FarField.Internal.HeatConvolution.ofGrad_heatConv`. -/
theorem heatConvTest_of_heat : HeatKernelBounds → HeatKernelPartials → HeatConvTest := by
  intro hB _ ψ hψ τ hτ
  have hd := isDecayField_heatConv hB hψ hτ
  refine ⟨hd, ?_⟩
  have m1 : ofGrad ψ ∈ Sig :=
    embedMem_holds ψ (isDecayField_of_isTestField hψ)
  have m2 : ofGrad (heatConv τ ψ) ∈ Sig := embedMem_holds _ hd
  have e1 : ((embedX ψ : X) : L2C) = ofGrad ψ := by
    unfold embedX
    rw [dite_eq_left m1]
  have e2 : ((embedX (heatConv τ ψ) : X) : L2C) = ofGrad (heatConv τ ψ) := by
    unfold embedX
    rw [dite_eq_left m2]
  apply Subtype.ext
  rw [Breakdown.Freq.Internal.Heat.heatX_coe Breakdown.Freq.fieldOpRealized, e1, e2, ofGrad_heatConv hB hτ hψ]

end Breakdown.FarField
