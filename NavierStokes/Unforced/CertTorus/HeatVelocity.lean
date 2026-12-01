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

/-!
# The velocity of the heat flow is the heat convolution of the velocity

For every `x` in `X` and `τ > 0`, the velocity of the heat flow `heatX τ x` is almost everywhere the
convolution `heatConv τ` of the velocity of `x` with the heat kernel.
`Breakdown.FarField.heatVelocity_of_heatConvTest` proves this proposition, `HeatVelocity`, from the
identity in `X` for test fields, `HeatConvTest`, by density and the inequality of Hölder with the
heat kernel in `L^{6/5}`. `NavierStokes.Unforced.CertTorus.IntegralEquationClosed` uses it, and its
conclusion is a hypothesis of `Breakdown.FarField.duhamelVelocityAE_holds`.

## Motivation

For a test field the heat flow in `X` is the convolution with the heat kernel. An orbit is a
general element of `X`, whose velocity is only in `L⁶`. This module extends the identity:
for every `x` in `X` and `τ > 0`, the velocity of `heatX τ x` is almost everywhere the
convolution `heatConv τ` of the velocity of `x`. This is the proposition `HeatVelocity`. It
serves the integral equation of an orbit in the proof that a weak profile gives a profile, on
the way from a cell system to the statement on the torus (question `unforced`).

## The idea

Embedded test fields are dense in `X`, and for them the identity holds. Take `aₙ → x`. The
map `velocity ∘ heatX τ : X → L⁶` is continuous, so the left sides converge in `L⁶` and a
subsequence converges almost everywhere. For the right sides, the inequality of Hölder gives
`|heatConv τ u (y) - heatConv τ v (y)| ≤ ‖G_τ(y - ·)‖_{L^{6/5}} ‖u - v‖_{L⁶}`, and the heat
kernel is in `L^{6/5}`. So `heatConv τ (velocity aₙ) (y)` converges at every point `y`. The two
limits agree almost everywhere.

## Main results

* **all** `Breakdown.FarField.heatVelocity_of_heatConvTest`: `HeatKernelBounds` and
  `HeatConvTest` imply `HeatVelocity`: for `τ > 0` and every `x` in `X`,
  `velocity (heatX τ x) = heatConv τ (velocity x)` almost everywhere.

The module has 10 private lemmas: the `L^{6/5}` norm of the heat kernel, the bound of Hölder,
the continuity of `heatConv τ` on `L⁶` at each point, and the case of the span of embedded
test fields.

## Relations

The propositions are defined in `NavierStokes.Unforced.CertTorus.KernelStatementsIdentify`.
The proof uses `Breakdown.Freq.testDense_holds`, `Breakdown.Freq.testSpan_holds` and
`Breakdown.Freq.velocityDecay_holds` of `NavierStokes.Unforced.FreqTr.Realization`. The
second hypothesis is proved in `NavierStokes.Unforced.CertTorus.HeatConvTest`. The theorem is
used in `NavierStokes.Unforced.CertTorus.IntegralEquationClosed`; its conclusion is a
hypothesis of `Breakdown.FarField.duhamelVelocityAE_holds`.

## What stays open

Nothing: the implication is proved as stated, for every element of `X`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

noncomputable section

namespace Breakdown.FarField

open Freq

private theorem heatKernel_rpow {τ : ℝ} (hτ : 0 < τ) (x : Space) :
    heatKernel τ x ^ (6 / 5 : ℝ) =
      ((4 * π * τ) ^ (-(3 / 2 : ℝ))) ^ (6 / 5 : ℝ) * Real.exp (-(3 / (10 * τ)) * ‖x‖ ^ 2) := by
  unfold heatKernel
  rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2
  field_simp
  ring

private theorem lintegral_heatKernel_rpow_lt_top {τ : ℝ} (hτ : 0 < τ) (y : Space) :
    ∫⁻ z, ‖heatKernel τ (y - z)‖ₑ ^ (6 / 5 : ℝ) < ∞ := by
  have hb : 0 < 3 / (10 * τ) := by positivity
  have h0 : Integrable (fun v : Space => Real.exp (-(3 / (10 * τ)) * ‖v‖ ^ 2)) := by
    apply Integrable.of_integral_ne_zero
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
    positivity
  have h1 := (h0.comp_sub_left y).const_mul (((4 * π * τ) ^ (-(3 / 2 : ℝ))) ^ (6 / 5 : ℝ))
  refine lt_of_eq_of_lt (lintegral_congr fun z => ?_) h1.2
  rw [eNorm_eq_ofReal (heatKernel_nonneg_of_pos hτ _),
    ENNReal.ofReal_rpow_of_nonneg (heatKernel_nonneg_of_pos hτ _) (by norm_num), heatKernel_rpow hτ,
    eNorm_eq_ofReal (by positivity)]

private theorem lintegral_heatKernel_smul_le {τ : ℝ} (y : Space) (g : Space → Space)
    (hg : AEMeasurable g) :
    ∫⁻ z, ‖heatKernel τ (y - z) • g z‖ₑ ≤
      (∫⁻ z, ‖heatKernel τ (y - z)‖ₑ ^ (6 / 5 : ℝ)) ^ (1 / (6 / 5 : ℝ)) * eLpNorm g 6 volume := by
  have hpq : (6 / 5 : ℝ).HolderConjugate 6 := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hK : AEMeasurable (fun z => ‖heatKernel τ (y - z)‖ₑ) :=
    ((continuous_heatKernel τ).comp (continuous_const.sub continuous_id)).measurable.eNorm.aemeasurable
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hK hg.eNorm
  have h6 : (6 : ℝ≥0∞).toReal = 6 := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable, h6]
  simp only [eNorm_smul]
  exact h

private theorem integrable_heatKernel_smul {τ : ℝ} (hτ : 0 < τ) (y : Space) (u : L6R) :
    Integrable (fun z => heatKernel τ (y - z) • (u : Space → Space) z) := by
  refine ⟨((continuous_heatKernel τ).comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable u), ?_⟩
  refine lt_of_le_of_lt
    (lintegral_heatKernel_smul_le y (u : Space → Space) (Lp.aestronglyMeasurable u).aemeasurable) ?_
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lintegral_heatKernel_rpow_lt_top hτ y).ne)
    (Lp.eLpNorm_lt_top u)

private theorem heatConv_sub_Lp {τ : ℝ} (hτ : 0 < τ) (y : Space) (u v : L6R) :
    heatConv τ (u : Space → Space) y - heatConv τ (v : Space → Space) y =
      heatConv τ ((u - v : L6R) : Space → Space) y := by
  unfold heatConv
  rw [← integral_sub (integrable_heatKernel_smul hτ y u) (integrable_heatKernel_smul hτ y v)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v] with z hz
  rw [hz, Pi.sub_apply, smul_sub]

private theorem norm_heatConv_sub_le {τ : ℝ} (hτ : 0 < τ) (y : Space) :
    ∃ K : ℝ, ∀ u v : L6R,
      ‖heatConv τ (u : Space → Space) y - heatConv τ (v : Space → Space) y‖ ≤ K * ‖u - v‖ := by
  set A := (∫⁻ z, ‖heatKernel τ (y - z)‖ₑ ^ (6 / 5 : ℝ)) ^ (1 / (6 / 5 : ℝ)) with hA
  have hAt : A ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lintegral_heatKernel_rpow_lt_top hτ y).ne).ne
  refine ⟨A.toReal, fun u v => ?_⟩
  rw [heatConv_sub_Lp hτ y u v]
  unfold heatConv
  have h1 := (eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_heatKernel_smul_le (τ := τ) y _ (Lp.aestronglyMeasurable (u - v)).aemeasurable)
  rw [← Lp.eNorm_def] at h1
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hAt eNorm_ne_top) h1
  rwa [toReal_eNorm, ENNReal.toReal_mul, toReal_eNorm] at h2

private theorem tendsto_heatConv_of_tendsto {τ : ℝ} (hτ : 0 < τ) (y : Space) {w : ℕ → L6R}
    {w₀ : L6R} (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun n => heatConv τ (w n : Space → Space) y) atTop
      (𝓝 (heatConv τ (w₀ : Space → Space) y)) := by
  obtain ⟨K, hK⟩ := norm_heatConv_sub_le hτ y
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun n => K * ‖w n - w₀‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hw).const_mul K
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => hK (w n) w₀) h0

private theorem heatVelocity_on_testSpan (hT : HeatConvTest) {τ : ℝ} (hτ : 0 < τ) (z : X)
    (hz : z ∈ testSpan) :
    (velocity (heatX τ z) : Space → Space) =ᵐ[volume]
      heatConv τ (velocity z : Space → Space) := by
  obtain ⟨φ, hφ, rfl⟩ := testSpan_holds z hz
  obtain ⟨hd, he⟩ := hT φ hφ τ hτ
  have h2 : heatConv τ (velocity (embedX φ) : Space → Space) = heatConv τ φ := by
    funext y
    unfold heatConv
    apply integral_congr_ae
    filter_upwards [Freq.velocity_test velocity_holds hφ] with w hw
    rw [hw]
  rw [he, h2]
  exact velocityDecay_holds _ hd

/-- `HeatKernelBounds` and `HeatConvTest` imply `HeatVelocity`: the velocity of the heat flow is the
heat convolution of the velocity. That is, for `τ > 0` and every `x` in `X`,
`velocity (heatX τ x) = heatConv τ (velocity x)` almost everywhere. `HeatKernelBounds` is a set of
pointwise decay bounds of the heat kernel, and `HeatConvTest` says that `heatConv τ ψ` is a decay
field with `heatX τ (embedX ψ) = embedX (heatConv τ ψ)` for test fields `ψ` and `τ > 0`. -/
theorem heatVelocity_of_heatConvTest : HeatKernelBounds → HeatConvTest → HeatVelocity := by
  intro _ hT τ hτ x
  obtain ⟨a, ha, hax⟩ := mem_closure_iff_seq_limit.1 (testDense_holds.2 x)
  have hL : Tendsto (fun n => velocity (heatX τ (a n))) atTop (𝓝 (velocity (heatX τ x))) :=
    ((velocity.continuous.comp (heatX τ).continuous).tendsto x).comp hax
  have hR : Tendsto (fun n => velocity (a n)) atTop (𝓝 (velocity x)) :=
    (velocity.continuous.tendsto x).comp hax
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have hall : ∀ᵐ y ∂volume, ∀ n, (velocity (heatX τ (a n)) : Space → Space) y =
      heatConv τ (velocity (a n) : Space → Space) y :=
    ae_all_iff.2 fun n => heatVelocity_on_testSpan hT hτ (a n) (ha n)
  filter_upwards [hae, hall] with y hy1 hy2
  have hy3 := tendsto_heatConv_of_tendsto hτ y (hR.comp hns.tendsto_atTop)
  exact tendsto_nhds_unique hy1 (hy3.congr fun k => (hy2 (ns k)).symm)

end Breakdown.FarField
