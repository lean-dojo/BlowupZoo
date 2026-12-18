/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegCurveAuxMeasure
public import PDE.Analysis.Complex.Coef
public import PDE.Analysis.Complex.Definitions

/-!
# The advection term as a bounded bilinear map between weighted `L¹` spaces

The advection term of two symbols `f` and `g`, with the components `∑ⱼ fⱼ ∗ (2πi ηⱼ gᵢ)`, is a
continuous bilinear map between weighted `L¹` spaces. `Breakdown.SmoothFlow.exists_bilin_advection`
says: for every `k` there is such a map from two copies of `L¹((1 + |ξ|)^{k+1} dξ)` to
`L¹((1 + |ξ|)ᵏ dξ)` whose value on the classes of integrable `f`, `g` is the class of their
advection term. `NavierStokes.Unforced.Uniqueness.RegCurve` uses it for the time derivative of a
solution, and `NavierStokes.Unforced.CertTorus.SymbolCurve` reuses it.

## Motivation

The time derivative of a solution on the Fourier side contains the advection term, a sum of
convolutions. To differentiate it in time one needs it as a continuous bilinear map. This module
constructs that map. It serves the smoothness in time of the regularity step of the chain from a
profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

On the Fourier side the advection term of two symbols `f` and `g` has the components
`∑ⱼ fⱼ ∗ (2πi ηⱼ gᵢ)`. Since `1 + |ξ| ≤ (1 + |η|)(1 + |ξ - η|)`, one has
`(1 + |ξ|)ᵏ |ξ - η| ≤ (1 + |η|)^{k+1} (1 + |ξ - η|)^{k+1}`. The integral of a convolution of
nonnegative functions is the product of their integrals. So the norm of the advection term in
`L¹((1 + |ξ|)ᵏ dξ)` is at most `18π` times the product of the norms of `f` and `g` in
`L¹((1 + |ξ|)^{k+1} dξ)`. The term is additive and homogeneous in each argument, so it defines a
continuous bilinear map on the classes.

## Main results

* **construction** `Breakdown.SmoothFlow.exists_bilin_advection`: for every `k` there is a
  continuous bilinear map from two copies of `L¹((1 + |ξ|)^{k+1} dξ)` to `L¹((1 + |ξ|)ᵏ dξ)`
  whose value on the classes of two integrable symbols `f`, `g` is the class of their advection
  term.

The other 36 declarations of the module are private.

## Relations

Uses the measure `Breakdown.SmoothFlow.weightedVolume` of
`NavierStokes.Unforced.Uniqueness.RegCurveAuxMeasure`. Used by
`NavierStokes.Unforced.Uniqueness.RegCurve`,
`NavierStokes.Unforced.Uniqueness.RegLocalAuxEstPart3`,
`NavierStokes.Unforced.CertTorus.SymbolCurve`, `NavierStokes.Unforced.CertTorus.WienerSolution` and
`NavierStokes.Unforced.Frac.RegPowerWeightCurve`.

## What stays open

Nothing: the map is constructed for every `k`.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

private theorem bilin_weight_ge_one (m : ℕ) (ξ : Space) : 1 ≤ (1 + ‖ξ‖) ^ m :=
  one_le_pow₀ (by linarith [norm_nonneg ξ])

private theorem bilin_memLp_iff (m : ℕ) (f : Space → Coef) :
    MemLp f 1 (weightedVolume m) ↔ AEStronglyMeasurable f volume ∧
      ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ m) * ‖f ξ‖ₑ < ⊤ := by
  constructor
  · intro h
    have h1 := h.aestronglyMeasurable
    have h2 := h.eLpNorm_lt_top
    have h3 : AEStronglyMeasurable f volume := h1.mono_ac (volume_ac m)
    refine ⟨h3, ?_⟩
    rwa [eLpNorm_one_eq_lintegral_eNorm h1, lintegral_weighted (k := m) h3.eNorm] at h2
  · rintro ⟨h1, h2⟩
    refine (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 ?_
    rwa [eLpNorm_one_eq_lintegral_eNorm (h1.mono_ac (weighted_ac m)),
      lintegral_weighted (k := m) h1.eNorm]

private theorem bilin_ofReal_norm (m : ℕ) (F : Lp Coef 1 (weightedVolume m)) :
    ENNReal.ofReal ‖F‖ = ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ m) * ‖(F : Space → Coef) ξ‖ₑ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top F),
    eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable F),
    lintegral_weighted (k := m) ((Lp.aestronglyMeasurable F).mono_ac (volume_ac m)).eNorm]

private theorem bilin_integrable_weight {m : ℕ} {f : Space → Coef} (hf : MemLp f 1 (weightedVolume m)) :
    Integrable (fun η => (1 + ‖η‖) ^ m * ‖f η‖) volume := by
  obtain ⟨h1, h2⟩ := (bilin_memLp_iff m f).1 hf
  refine ⟨(by fun_prop : Continuous fun η : Space => (1 + ‖η‖) ^ m).aestronglyMeasurable.mul h1.norm, ?_⟩
  refine lt_of_le_of_lt (le_of_eq ?_) h2
  refine lintegral_congr fun η => ?_
  rw [eNorm_mul, eNorm_eq_ofReal (by positivity), eNorm_norm]

private theorem bilin_integrable_left {m : ℕ} {f : Space → Coef} (hf : MemLp f 1 (weightedVolume m))
    (j : Fin 3) : Integrable (fun η => f η j) volume := by
  refine (bilin_integrable_weight hf).mono' (Freq.aesm_comp ((bilin_memLp_iff m f).1 hf).1 j)
    (Eventually.of_forall fun η => ?_)
  calc ‖f η j‖ ≤ ‖f η‖ := PiLp.norm_apply_le _ _
    _ = 1 * ‖f η‖ := (one_mul _).symm
    _ ≤ (1 + ‖η‖) ^ m * ‖f η‖ := by gcongr; exact bilin_weight_ge_one m η

private theorem bilin_integrable_right {k : ℕ} {g : Space → Coef} (hg : MemLp g 1 (weightedVolume (k + 1)))
    (i j : Fin 3) :
    Integrable (fun η : Space => 2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) * g η i) volume := by
  refine ((bilin_integrable_weight hg).const_mul (2 * π)).mono'
    (((by fun_prop : Continuous fun η : Space => 2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ))).aestronglyMeasurable.mul
      (Freq.aesm_comp ((bilin_memLp_iff _ g).1 hg).1 i)) (Eventually.of_forall fun η => ?_)
  have h1 : ‖g η i‖ ≤ ‖g η‖ := PiLp.norm_apply_le _ _
  have h2 : |η j| ≤ ‖η‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η j
  have h3 : ‖η‖ ≤ (1 + ‖η‖) ^ (k + 1) :=
    (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by linarith [norm_nonneg η]) (by omega))
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos,
    Complex.norm_ofNat, mul_one]
  calc 2 * π * |η j| * ‖g η i‖ ≤ 2 * π * ‖η‖ * ‖g η‖ := by gcongr
    _ ≤ 2 * π * ((1 + ‖η‖) ^ (k + 1) * ‖g η‖) := by
      rw [← mul_assoc]; gcongr


private theorem bilin_adv_apply (f g : Space → Coef) (ξ : Space) (i : Fin 3) :
    advectionBilin f g ξ i = ∑ j, ∫ η, f η j * (2 * (π : ℂ) * Complex.I * (((ξ - η) j : ℝ) : ℂ) * g (ξ - η) i) := by
  simp only [advectionBilin, convC]

private theorem bilin_adv_enorm_le (f g : Space → Coef) (ξ : Space) :
    ‖advectionBilin f g ξ‖ₑ ≤
      9 * (ENNReal.ofReal (2 * π) * ∫⁻ η, ‖f η‖ₑ * (ENNReal.ofReal ‖ξ - η‖ * ‖g (ξ - η)‖ₑ)) := by
  have hpt : ∀ i j, ‖∫ η, f η j * (2 * (π : ℂ) * Complex.I * (((ξ - η) j : ℝ) : ℂ) * g (ξ - η) i)‖ₑ ≤
      ENNReal.ofReal (2 * π) * ∫⁻ η, ‖f η‖ₑ * (ENNReal.ofReal ‖ξ - η‖ * ‖g (ξ - η)‖ₑ) := by
    intro i j
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun η => ?_
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (Freq.norm_advTerm_le _ _ _ i j)
  calc ‖advectionBilin f g ξ‖ₑ ≤ ∑ i, ‖advectionBilin f g ξ i‖ₑ := enorm_le_sum_enorm_apply_coef _
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3,
        ENNReal.ofReal (2 * π) * ∫⁻ η, ‖f η‖ₑ * (ENNReal.ofReal ‖ξ - η‖ * ‖g (ξ - η)‖ₑ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [bilin_adv_apply]
      exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hpt i j)
    _ = _ := by simp [Finset.sum_const]; ring

private theorem bilin_weight_mul_le (k : ℕ) (ξ η : Space) :
    (1 + ‖ξ‖) ^ k * ‖ξ - η‖ ≤ (1 + ‖η‖) ^ (k + 1) * (1 + ‖ξ - η‖) ^ (k + 1) := by
  have ha : 0 ≤ ‖η‖ := norm_nonneg _
  have hb : 0 ≤ ‖ξ - η‖ := norm_nonneg _
  have h1 : 1 + ‖ξ‖ ≤ (1 + ‖η‖) * (1 + ‖ξ - η‖) := by
    have : ‖ξ‖ ≤ ‖η‖ + ‖ξ - η‖ := by
      calc ‖ξ‖ = ‖η + (ξ - η)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    nlinarith
  have h2 : ‖ξ - η‖ ≤ (1 + ‖η‖) * (1 + ‖ξ - η‖) := by nlinarith
  calc (1 + ‖ξ‖) ^ k * ‖ξ - η‖ ≤ ((1 + ‖η‖) * (1 + ‖ξ - η‖)) ^ k * ((1 + ‖η‖) * (1 + ‖ξ - η‖)) := by
        gcongr
    _ = _ := by rw [← pow_succ, mul_pow]


private theorem bilin_lintegral_adv_le (k : ℕ) {f g : Space → Coef} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) :
    ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * ‖advectionBilin f g ξ‖ₑ ≤
      9 * ENNReal.ofReal (2 * π) *
        ((∫⁻ η, ENNReal.ofReal ((1 + ‖η‖) ^ (k + 1)) * ‖f η‖ₑ) *
          ∫⁻ η, ENNReal.ofReal ((1 + ‖η‖) ^ (k + 1)) * ‖g η‖ₑ) := by
  have ha : AEMeasurable (fun η => ENNReal.ofReal ((1 + ‖η‖) ^ (k + 1)) * ‖f η‖ₑ) volume :=
    (measurable_weight _).aemeasurable.mul hf.eNorm
  have hb : AEMeasurable (fun η => ENNReal.ofReal ((1 + ‖η‖) ^ (k + 1)) * ‖g η‖ₑ) volume :=
    (measurable_weight _).aemeasurable.mul hg.eNorm
  have hpt : ∀ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * ‖advectionBilin f g ξ‖ₑ ≤
      9 * ENNReal.ofReal (2 * π) * ∫⁻ η, (ENNReal.ofReal ((1 + ‖η‖) ^ (k + 1)) * ‖f η‖ₑ) *
        (ENNReal.ofReal ((1 + ‖ξ - η‖) ^ (k + 1)) * ‖g (ξ - η)‖ₑ) := by
    intro ξ
    calc _ ≤ ENNReal.ofReal ((1 + ‖ξ‖) ^ k) *
          (9 * (ENNReal.ofReal (2 * π) * ∫⁻ η, ‖f η‖ₑ * (ENNReal.ofReal ‖ξ - η‖ * ‖g (ξ - η)‖ₑ))) := by
          gcongr; exact bilin_adv_enorm_le f g ξ
      _ = 9 * ENNReal.ofReal (2 * π) * ∫⁻ η, ENNReal.ofReal ((1 + ‖ξ‖) ^ k) *
          (‖f η‖ₑ * (ENNReal.ofReal ‖ξ - η‖ * ‖g (ξ - η)‖ₑ)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
      _ ≤ _ := by
          refine mul_le_mul' le_rfl (lintegral_mono fun η => ?_)
          have hw : ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * ENNReal.ofReal ‖ξ - η‖ ≤
              ENNReal.ofReal ((1 + ‖η‖) ^ (k + 1)) * ENNReal.ofReal ((1 + ‖ξ - η‖) ^ (k + 1)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (bilin_weight_mul_le k ξ η)
          calc ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * (‖f η‖ₑ * (ENNReal.ofReal ‖ξ - η‖ * ‖g (ξ - η)‖ₑ))
              = (ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * ENNReal.ofReal ‖ξ - η‖) * (‖f η‖ₑ * ‖g (ξ - η)‖ₑ) := by
                ring
            _ ≤ (ENNReal.ofReal ((1 + ‖η‖) ^ (k + 1)) * ENNReal.ofReal ((1 + ‖ξ - η‖) ^ (k + 1))) *
                (‖f η‖ₑ * ‖g (ξ - η)‖ₑ) := by gcongr
            _ = _ := by ring
  calc _ ≤ ∫⁻ ξ, 9 * ENNReal.ofReal (2 * π) * ∫⁻ η, (ENNReal.ofReal ((1 + ‖η‖) ^ (k + 1)) * ‖f η‖ₑ) *
        (ENNReal.ofReal ((1 + ‖ξ - η‖) ^ (k + 1)) * ‖g (ξ - η)‖ₑ) := lintegral_mono hpt
    _ = 9 * ENNReal.ofReal (2 * π) * ∫⁻ ξ, ∫⁻ η, (ENNReal.ofReal ((1 + ‖η‖) ^ (k + 1)) * ‖f η‖ₑ) *
        (ENNReal.ofReal ((1 + ‖ξ - η‖) ^ (k + 1)) * ‖g (ξ - η)‖ₑ) :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
    _ = _ := by rw [lintegral_conv _ _ ha hb]

private theorem bilin_convC_aesm {u v : Space → ℂ} (hu : AEStronglyMeasurable u volume)
    (hv : AEStronglyMeasurable v volume) : AEStronglyMeasurable (convC u v) volume :=
  (hu.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hv).integral_prod_right'

private theorem bilin_adv_aesm {f g : Space → Coef} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) : AEStronglyMeasurable (advectionBilin f g) volume := by
  have hc : ∀ i j : Fin 3, AEStronglyMeasurable (convC (fun η => f η j)
      (fun η => 2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) * g η i)) volume := fun i j =>
    bilin_convC_aesm (Freq.aesm_comp hf j)
      ((by fun_prop : Continuous fun η : Space => 2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ)
        ).aestronglyMeasurable.mul (Freq.aesm_comp hg i))
  have hs : ∀ i : Fin 3, AEStronglyMeasurable (fun ξ => ∑ j, convC (fun η => f η j)
      (fun η => 2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) * g η i) ξ) volume := fun i =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => hc i j
  have he : advectionBilin f g = fun ξ => ∑ i, (∑ j, convC (fun η => f η j)
      (fun η => 2 * (π : ℂ) * Complex.I * ((η j : ℝ) : ℂ) * g η i) ξ) •
        EuclideanSpace.single i (1 : ℂ) := by
    funext ξ
    ext l
    simp [advectionBilin, Pi.single_apply, mul_ite]
  rw [he]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hs i).smul_const _

private theorem bilin_memLp (k : ℕ) {f g : Space → Coef} (hf : MemLp f 1 (weightedVolume (k + 1)))
    (hg : MemLp g 1 (weightedVolume (k + 1))) : MemLp (advectionBilin f g) 1 (weightedVolume k) := by
  obtain ⟨hf1, hf2⟩ := (bilin_memLp_iff _ f).1 hf
  obtain ⟨hg1, hg2⟩ := (bilin_memLp_iff _ g).1 hg
  refine (bilin_memLp_iff k _).2 ⟨bilin_adv_aesm hf1 hg1, ?_⟩
  refine lt_of_le_of_lt (bilin_lintegral_adv_le k hf1 hg1) ?_
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
    (ENNReal.mul_lt_top hf2 hg2)


private theorem bilin_integrable_at {u v : Space → ℂ} {ξ : Space}
    (h : ConvolutionExistsAt u v ξ (ContinuousLinearMap.mul ℂ ℂ) volume) :
    Integrable (fun η => u η * v (ξ - η)) volume :=
  h.congr (Eventually.of_forall fun _ => ContinuousLinearMap.mul_apply' _ _ _ _)

private theorem bilin_ae_exists {k : ℕ} {f g : Space → Coef} (hf : MemLp f 1 (weightedVolume (k + 1)))
    (hg : MemLp g 1 (weightedVolume (k + 1))) :
    ∀ᵐ ξ ∂volume, ∀ i j : Fin 3, Integrable (fun η : Space =>
      f η j * (2 * (π : ℂ) * Complex.I * (((ξ - η) j : ℝ) : ℂ) * g (ξ - η) i)) volume := by
  have h : ∀ i j : Fin 3, ∀ᵐ ξ ∂volume, Integrable (fun η : Space =>
      f η j * (2 * (π : ℂ) * Complex.I * (((ξ - η) j : ℝ) : ℂ) * g (ξ - η) i)) volume := fun i j =>
    ((bilin_integrable_left hf j).ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ)
      (bilin_integrable_right hg i j)).mono fun ξ hξ => bilin_integrable_at hξ
  simp only [ae_all_iff]
  exact h

private theorem bilin_adv_add_left {k : ℕ} {f₁ f₂ g : Space → Coef}
    (hf₁ : MemLp f₁ 1 (weightedVolume (k + 1))) (hf₂ : MemLp f₂ 1 (weightedVolume (k + 1)))
    (hg : MemLp g 1 (weightedVolume (k + 1))) :
    advectionBilin (f₁ + f₂) g =ᵐ[volume] advectionBilin f₁ g + advectionBilin f₂ g := by
  filter_upwards [bilin_ae_exists hf₁ hg, bilin_ae_exists hf₂ hg] with ξ h₁ h₂
  ext i
  rw [Pi.add_apply, PiLp.add_apply, bilin_adv_apply, bilin_adv_apply, bilin_adv_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_add (h₁ i j) (h₂ i j)]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  simp only [Pi.add_apply, PiLp.add_apply, add_mul]

private theorem bilin_adv_add_right {k : ℕ} {f g₁ g₂ : Space → Coef}
    (hf : MemLp f 1 (weightedVolume (k + 1))) (hg₁ : MemLp g₁ 1 (weightedVolume (k + 1)))
    (hg₂ : MemLp g₂ 1 (weightedVolume (k + 1))) :
    advectionBilin f (g₁ + g₂) =ᵐ[volume] advectionBilin f g₁ + advectionBilin f g₂ := by
  filter_upwards [bilin_ae_exists hf hg₁, bilin_ae_exists hf hg₂] with ξ h₁ h₂
  ext i
  rw [Pi.add_apply, PiLp.add_apply, bilin_adv_apply, bilin_adv_apply, bilin_adv_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_add (h₁ i j) (h₂ i j)]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  simp only [Pi.add_apply, PiLp.add_apply, mul_add]

private theorem bilin_adv_smul_left (c : ℝ) (f g : Space → Coef) :
    advectionBilin (c • f) g = c • advectionBilin f g := by
  funext ξ
  ext i
  rw [Pi.smul_apply, PiLp.smul_apply, bilin_adv_apply, bilin_adv_apply, Complex.real_smul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  simp only [Pi.smul_apply, PiLp.smul_apply, Complex.real_smul]
  ring

private theorem bilin_adv_smul_right (c : ℝ) (f g : Space → Coef) :
    advectionBilin f (c • g) = c • advectionBilin f g := by
  funext ξ
  ext i
  rw [Pi.smul_apply, PiLp.smul_apply, bilin_adv_apply, bilin_adv_apply, Complex.real_smul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  simp only [Pi.smul_apply, PiLp.smul_apply, Complex.real_smul]
  ring

private def advectionLp (k : ℕ) (F G : Lp Coef 1 (weightedVolume (k + 1))) :
    Lp Coef 1 (weightedVolume k) :=
  (bilin_memLp k (Lp.memLp F) (Lp.memLp G)).toLp _

private theorem advectionLp_coe (k : ℕ) (F G : Lp Coef 1 (weightedVolume (k + 1))) :
    (advectionLp k F G : Space → Coef) =ᵐ[weightedVolume k] advectionBilin F G :=
  MemLp.coeFn_toLp _

private theorem advectionLp_add_left (k : ℕ) (F₁ F₂ G : Lp Coef 1 (weightedVolume (k + 1))) :
    advectionLp k (F₁ + F₂) G = advectionLp k F₁ G + advectionLp k F₂ G := by
  refine Lp.ext_iff.2 ((advectionLp_coe k _ _).trans ?_)
  rw [Breakdown.SmoothFlow.advectionBilin_congr_ae ((volume_ac _).ae_le (Lp.coeFn_add F₁ F₂)) EventuallyEq.rfl]
  filter_upwards [(weighted_ac k).ae_le
      (bilin_adv_add_left (Lp.memLp F₁) (Lp.memLp F₂) (Lp.memLp G)),
    Lp.coeFn_add (advectionLp k F₁ G) (advectionLp k F₂ G), advectionLp_coe k F₁ G,
    advectionLp_coe k F₂ G] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.add_apply, Pi.add_apply, h₃, h₄]

private theorem advectionLp_add_right (k : ℕ) (F G₁ G₂ : Lp Coef 1 (weightedVolume (k + 1))) :
    advectionLp k F (G₁ + G₂) = advectionLp k F G₁ + advectionLp k F G₂ := by
  refine Lp.ext_iff.2 ((advectionLp_coe k _ _).trans ?_)
  rw [Breakdown.SmoothFlow.advectionBilin_congr_ae EventuallyEq.rfl ((volume_ac _).ae_le (Lp.coeFn_add G₁ G₂))]
  filter_upwards [(weighted_ac k).ae_le
      (bilin_adv_add_right (Lp.memLp F) (Lp.memLp G₁) (Lp.memLp G₂)),
    Lp.coeFn_add (advectionLp k F G₁) (advectionLp k F G₂), advectionLp_coe k F G₁,
    advectionLp_coe k F G₂] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.add_apply, Pi.add_apply, h₃, h₄]

private theorem advectionLp_smul_left (k : ℕ) (c : ℝ) (F G : Lp Coef 1 (weightedVolume (k + 1))) :
    advectionLp k (c • F) G = c • advectionLp k F G := by
  refine Lp.ext_iff.2 ((advectionLp_coe k _ _).trans ?_)
  rw [Breakdown.SmoothFlow.advectionBilin_congr_ae ((volume_ac _).ae_le (Lp.coeFn_smul c F)) EventuallyEq.rfl,
    bilin_adv_smul_left]
  filter_upwards [Lp.coeFn_smul c (advectionLp k F G), advectionLp_coe k F G] with ξ h₁ h₂
  rw [h₁, Pi.smul_apply, Pi.smul_apply, h₂]

private theorem advectionLp_smul_right (k : ℕ) (c : ℝ) (F G : Lp Coef 1 (weightedVolume (k + 1))) :
    advectionLp k F (c • G) = c • advectionLp k F G := by
  refine Lp.ext_iff.2 ((advectionLp_coe k _ _).trans ?_)
  rw [Breakdown.SmoothFlow.advectionBilin_congr_ae EventuallyEq.rfl ((volume_ac _).ae_le (Lp.coeFn_smul c G)),
    bilin_adv_smul_right]
  filter_upwards [Lp.coeFn_smul c (advectionLp k F G), advectionLp_coe k F G] with ξ h₁ h₂
  rw [h₁, Pi.smul_apply, Pi.smul_apply, h₂]

private theorem advectionLp_norm_le (k : ℕ) (F G : Lp Coef 1 (weightedVolume (k + 1))) :
    ‖advectionLp k F G‖ ≤ 18 * π * ‖F‖ * ‖G‖ := by
  have hF := (Lp.aestronglyMeasurable F).mono_ac (volume_ac (k + 1))
  have hG := (Lp.aestronglyMeasurable G).mono_ac (volume_ac (k + 1))
  have h : ENNReal.ofReal ‖advectionLp k F G‖ ≤ ENNReal.ofReal (18 * π * ‖F‖ * ‖G‖) := by
    rw [bilin_ofReal_norm]
    have he : ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * ‖(advectionLp k F G : Space → Coef) ξ‖ₑ =
        ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * ‖advectionBilin F G ξ‖ₑ :=
      lintegral_congr_ae (Filter.Eventually.mono ((volume_ac k).ae_le (advectionLp_coe k F G))
        fun ξ hξ => by simp only [hξ])
    rw [he]
    refine (bilin_lintegral_adv_le k hF hG).trans (le_of_eq ?_)
    rw [← bilin_ofReal_norm, ← bilin_ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- The advection term is a continuous bilinear map between weighted `L¹` spaces. For every `k`
there is such a map `B` from two copies of `L¹((1 + |ξ|)^{k+1} dξ)` to `L¹((1 + |ξ|)ᵏ dξ)` that
sends the classes of `f` and `g`, integrable for the weight `k + 1`, to the class of
`advectionBilin f g`. The proof defines the map on classes, checks that it is additive and
homogeneous in each argument with norm at most `18π ‖F‖ ‖G‖`, by
`(1 + |ξ|)ᵏ |ξ - η| ≤ (1 + |η|)^{k+1} (1 + |ξ - η|)^{k+1}`, and applies `LinearMap.mkContinuous₂` of
Mathlib. -/
theorem exists_bilin_advection (k : ℕ) :
    ∃ B : Lp Coef 1 (weightedVolume (k + 1)) →L[ℝ] Lp Coef 1 (weightedVolume (k + 1)) →L[ℝ]
        Lp Coef 1 (weightedVolume k),
      ∀ (f g : Space → Coef) (hf : MemLp f 1 (weightedVolume (k + 1)))
        (hg : MemLp g 1 (weightedVolume (k + 1))),
        ∃ h : MemLp (advectionBilin f g) 1 (weightedVolume k),
          B (hf.toLp f) (hg.toLp g) = h.toLp _ := by
  refine ⟨(LinearMap.mk₂ ℝ (advectionLp k) (advectionLp_add_left k) (advectionLp_smul_left k)
    (advectionLp_add_right k) (advectionLp_smul_right k)).mkContinuous₂ (18 * π)
      (fun F G => by rw [LinearMap.mk₂_apply]; exact advectionLp_norm_le k F G), fun f g hf hg => ⟨bilin_memLp k hf hg, ?_⟩⟩
  rw [LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply]
  refine MemLp.toLp_congr _ _ (Eventually.of_forall fun ξ => congrFun (Breakdown.SmoothFlow.advectionBilin_congr_ae
    ((volume_ac _).ae_le (MemLp.coeFn_toLp hf))
    ((volume_ac _).ae_le (MemLp.coeFn_toLp hg))) ξ)

end Breakdown.SmoothFlow
