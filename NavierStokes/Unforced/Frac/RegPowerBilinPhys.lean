/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpaceReg
public import NavierStokes.Unforced.Uniqueness.RegIdentifyAuxBilin
public import NavierStokes.Unforced.Uniqueness.RegUniqueAux3
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Inequalities
public import PDE.Analysis.Scalar.Powers

/-!
# The bilinear term of `Freq.X` on the field of a symbol

## Motivation

The regularity theory solves the fractional equations on the Fourier side, with a nonlinear
term `N` given by convolutions of symbols. The bilinear term of `Freq.X` is defined by
duality. This module shows that, on the field of a smooth symbol, the second is the first
times an explicit multiplier. It serves the identification step in the regularity of mild
solutions on `ℝ³`, in the analogue with fractional dissipation (question `unforced`).

## The idea

Let `f` be a solenoidal symbol in all Sobolev classes and `u = physField f`. Then `u` is a
smooth divergence-free field of class `H¹`, bounded with bounded gradient, so the formula
for such fields gives `fracBilinX α τ (embedX u) (embedX u) = -fracHeatSolenoidal α τ ((u·∇)u)`.
The advection term is the field of the symbol `advectionSymbol f`, and the operator
`fracHeatSolenoidal α τ` multiplies the projected symbol by
`φ_τ(ξ) = 2π|ξ| e^{-τ(2π|ξ|)^{2α}}`. The result is `φ_τ N(f)`. For a curve of symbols the
bound `φ_τ ≤ τ^{-1/(2α)}` and a uniform `L²` bound of `N(F(s))` give the bound of the bilinear
term, and a Gaussian majorant of `φ_τ²` for `τ` away from zero gives its continuity.

## Main results

* **all** `Breakdown.SmoothFlow.powerBilinPhys_of`: for `α > 1`, `FracBilinH1Formula α` and
  `PowerSolenoidalStatement α` imply `PowerBilinPhysStatement α`: for a measurable solenoidal
  symbol `f` with all Sobolev norms finite and `τ > 0`, the symbol of
  `fracBilinX α τ (embedX (physField f)) (embedX (physField f))` is
  `fracPhiFactor α τ ξ • nonlinSymbol f ξ` almost everywhere.
* **all** `Breakdown.SmoothFlow.powerBilinContinuous_of`: for `α > 1`,
  `PowerBilinPhysStatement α` and `PowerSolenoidalStatement α` imply
  `PowerBilinContinuousStatement α`: for a solenoidal curve `F` in all Sobolev classes on
  `[0, T]`, the bilinear term at `(t - s, u(s), u(s))` is continuous in `s` on `[0, t)`, and
  its norm at `(τ, u(s), u(s))` is at most `C τ^{-1/(2α)}` for all `s` in `[0, T]` and `τ > 0`.

The 12 private declarations are bounds of the multiplier (among them `φ_τ ≤ τ^{-1/(2α)}` and
a Gaussian bound of `φ_τ²`), integrability of a Gaussian, and uniform pointwise and `L²`
bounds of the nonlinear term along a curve in the Sobolev class of order three.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StSpaceReg` and
`NavierStokes.Unforced.Frac.StBilinH1`. The module uses
`NavierStokes.Unforced.Uniqueness.RegIdentifyAuxBilin` and
`NavierStokes.Unforced.Uniqueness.RegUniqueAux3`. Both theorems are used in
`NavierStokes.Unforced.Frac.SpaceExports`; the first also in
`NavierStokes.Unforced.FracCert.SmoothMomentStepSymbol`.

## What stays open

The hypotheses are proved by `Breakdown.Freq.fracBilinH1_holds` and
`Breakdown.SmoothFlow.powerSolenoidal`.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

theorem powerBilinPhys_of (α : ℝ) (_hα : 1 < α) (h1 : Freq.FracBilinH1Formula α)
    (h2 : PowerSolenoidalStatement α) : PowerBilinPhysStatement α := by
  intro f hm hs hf τ hτ
  have hH1f := isH1Field_physField hm hs hf
  have hbd : ∃ C, ∀ x, ‖physField f x‖ ≤ C ∧ ‖fderiv ℝ (physField f) x‖ ≤ C :=
    ⟨max (freqL1Norm f).toReal (2 * π * (gradFreqL1Norm f).toReal), fun x =>
      ⟨(norm_physField_le hm (hf 3) x).trans (le_max_left _ _),
        (norm_fderiv_physField_le hm (hf 3) x).trans (le_max_right _ _)⟩⟩
  have hadv := advectionAt_physField_eq hm hs hf
  rw [h1 _ hH1f hbd τ hτ, hadv]
  have hL := h2.2.2.2 (advectionSymbol f) (memLp_one_advectionSymbol hm hs hf)
    (memLp_two_advectionSymbol hm hs hf) (advectionSymbol_neg hm hs hf) τ hτ
  have hn := Lp.coeFn_neg
    ((fracHeatSolenoidal α τ (toLpOrZero 2 (physField (advectionSymbol f))) : X) : L2C)
  filter_upwards [hL, hn] with ξ e1 e2
  have e3 : (((-fracHeatSolenoidal α τ (toLpOrZero 2 (physField (advectionSymbol f))) : X) : L2C) :
      Space → Coef) ξ =
      -(((fracHeatSolenoidal α τ (toLpOrZero 2 (physField (advectionSymbol f))) : X) : L2C) :
        Space → Coef) ξ := e2
  rw [e3, e1, nonlinSymbol, smul_neg]

private theorem phi_le_rpow {α τ : ℝ} (hα : 1 < α) (hτ : 0 < τ) (ξ : Space) :
    fracPhiFactor α τ ξ ≤ τ ^ (-(1 / (2 * α))) := by
  have hα0 : 0 < 2 * α := by linarith
  set c := τ ^ (1 / (2 * α)) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hτ _
  have hcp : c ^ (2 * α) = τ := by
    rw [hc, ← Real.rpow_mul hτ.le, one_div, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  set y := c * (2 * π * ‖ξ‖) with hy
  have hy0 : 0 ≤ y := by positivity
  have hyp : y ^ (2 * α) = τ * (2 * π * ‖ξ‖) ^ (2 * α) := by
    rw [hy, Real.mul_rpow hc0.le (by positivity), hcp]
  have hinv : τ ^ (-(1 / (2 * α))) = c⁻¹ := by rw [hc, Real.rpow_neg hτ.le]
  have key : fracPhiFactor α τ ξ = c⁻¹ * (y * Real.exp (-(y ^ (2 * α)))) := by
    rw [fracPhiFactor, hyp, hy, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul]
  have hb : y * Real.exp (-(y ^ (2 * α))) ≤ 1 := by
    have he : Real.exp (y ^ (2 * α)) * Real.exp (-(y ^ (2 * α))) = 1 := by
      rw [← Real.exp_add]
      simp
    have hp := Real.exp_pos (-(y ^ (2 * α)))
    have := le_exp_rpow_two_mul hα hy0
    nlinarith
  rw [key, hinv]
  calc c⁻¹ * (y * Real.exp (-(y ^ (2 * α)))) ≤ c⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hc0.le)
    _ = c⁻¹ := mul_one _

private theorem phi_sq_le {α τ₀ τ : ℝ} (hα : 1 < α) (h0 : 0 < τ₀) (h : τ₀ ≤ τ) (ξ : Space) :
    fracPhiFactor α τ ξ ^ 2 ≤
      Real.exp (2 * τ₀) * τ₀⁻¹ * Real.exp (-(4 * π ^ 2 * τ₀ * ‖ξ‖ ^ 2)) := by
  have hφ : fracPhiFactor α τ ξ =
      (2 * π * ‖ξ‖) * Real.exp (-(τ * (2 * π * ‖ξ‖) ^ (2 * α))) := rfl
  have hxdef : 4 * π ^ 2 * τ₀ * ‖ξ‖ ^ 2 = τ₀ * (2 * π * ‖ξ‖) ^ 2 := by ring
  rw [hφ, hxdef]
  set y := 2 * π * ‖ξ‖ with hy
  have hy0 : 0 ≤ y := by positivity
  have hpow : y ^ 2 - 1 ≤ y ^ (2 * α) := by
    rcases le_total y 1 with h1 | h1
    · have : y ^ 2 ≤ 1 := by nlinarith
      have : 0 ≤ y ^ (2 * α) := Real.rpow_nonneg hy0 _
      linarith
    · have h3 : y ^ (2 : ℝ) ≤ y ^ (2 * α) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      rw [Real.rpow_two] at h3
      linarith
  have hr0 : 0 ≤ y ^ (2 * α) := Real.rpow_nonneg hy0 _
  have hmono : Real.exp (-(τ * y ^ (2 * α))) ≤ Real.exp (-(τ₀ * (y ^ 2 - 1))) := by
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left hpow h0.le, mul_le_mul_of_nonneg_right h hr0]
  set x := τ₀ * y ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hxe : x * Real.exp (-x) ≤ 1 := by
    have he : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add]
      simp
    have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hp : 0 < Real.exp (-x) := Real.exp_pos _
    nlinarith
  have hsq : (y * Real.exp (-(τ * y ^ (2 * α)))) ^ 2 ≤
      (y * Real.exp (-(τ₀ * (y ^ 2 - 1)))) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hy0 (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left hmono hy0) 2
  have e : Real.exp (-(τ₀ * (y ^ 2 - 1))) ^ 2 =
      Real.exp (2 * τ₀) * (Real.exp (-x) * Real.exp (-x)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hx]
    congr 1
    ring
  have e2 : (y * Real.exp (-(τ₀ * (y ^ 2 - 1)))) ^ 2 =
      Real.exp (2 * τ₀) * τ₀⁻¹ * (x * Real.exp (-x)) * Real.exp (-x) := by
    rw [mul_pow, e, hx]
    have := h0.ne'
    field_simp
  have hi : 0 ≤ Real.exp (2 * τ₀) * τ₀⁻¹ := by positivity
  have hp : 0 < Real.exp (-x) := Real.exp_pos _
  calc (y * Real.exp (-(τ * y ^ (2 * α)))) ^ 2 ≤ _ := hsq
    _ = _ := e2
    _ ≤ Real.exp (2 * τ₀) * τ₀⁻¹ * 1 * Real.exp (-x) := by gcongr
    _ = Real.exp (2 * τ₀) * τ₀⁻¹ * Real.exp (-x) := by ring

private theorem continuousOn_power_bilin {α : ℝ} (hα : 1 < α) (h1 : PowerBilinPhysStatement α)
    {T : ℝ} {F : ℝ → Space → Coef} (hF : ∀ m, IsHsCurve m F 0 T)
    (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn
      (fun s => fracBilinX α (t - s) (embedX (physField (F s))) (embedX (physField (F s))))
      (Ico 0 t) := by
  obtain ⟨M, hM0, hM⟩ := nonlinSymbol_bound (hF 3)
  have hsub : Ico 0 t ⊆ Icc 0 T := fun s hs' => ⟨hs'.1, hs'.2.le.trans ht.2⟩
  have hrep : ∀ s ∈ Ico 0 t,
      ((fracBilinX α (t - s) (embedX (physField (F s))) (embedX (physField (F s))) : X) :
        Space → Coef) =ᵐ[volume]
        fun ξ => ((fracPhiFactor α (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ := fun s hs' =>
    h1 (F s) ((hF 0).1 s (hsub hs')).1 (hs s (hsub hs'))
      (fun m => ((hF m).1 s (hsub hs')).2) (t - s) (sub_pos.2 hs'.2)
  intro s₀ hs₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ s ∈ Ico 0 t,
      ‖fracBilinX α (t - s) (embedX (physField (F s))) (embedX (physField (F s))) -
        fracBilinX α (t - s₀) (embedX (physField (F s₀))) (embedX (physField (F s₀)))‖ =
      ((∫⁻ ξ, ‖((fracPhiFactor α (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ -
        ((fracPhiFactor α (t - s₀) ξ : ℝ) : ℂ) • nonlinSymbol (F s₀) ξ‖ₑ ^ (2 : ℝ)) ^
          (1 / 2 : ℝ)).toReal := by
    intro s hs'
    have e : ‖fracBilinX α (t - s) (embedX (physField (F s))) (embedX (physField (F s))) -
        fracBilinX α (t - s₀) (embedX (physField (F s₀))) (embedX (physField (F s₀)))‖ =
        ‖((fracBilinX α (t - s) (embedX (physField (F s))) (embedX (physField (F s))) : X) :
            L2C) -
          ((fracBilinX α (t - s₀) (embedX (physField (F s₀))) (embedX (physField (F s₀))) :
            X) : L2C)‖ :=
      rfl
    rw [e, Lp.norm_def,
      eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans ((hrep s hs').sub (hrep s₀ hs₀))),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (((Lp.aestronglyMeasurable _).congr (hrep s hs')).sub
          ((Lp.aestronglyMeasurable _).congr (hrep s₀ hs₀)))]
    simp only [ENNReal.toReal_ofNat]
    rfl
  have hτ₀ : 0 < (t - s₀) / 2 := by linarith [hs₀.2]
  have hlim : Tendsto (fun s => ∫⁻ ξ, ‖((fracPhiFactor α (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ -
      ((fracPhiFactor α (t - s₀) ξ : ℝ) : ℂ) • nonlinSymbol (F s₀) ξ‖ₑ ^ (2 : ℝ))
      (𝓝[Ico 0 t] s₀) (𝓝 0) := by
    have key := tendsto_lintegral_filter_of_dominated_convergence' (μ := volume)
      (l := 𝓝[Ico 0 t] s₀)
      (F := fun s ξ => ‖((fracPhiFactor α (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ -
        ((fracPhiFactor α (t - s₀) ξ : ℝ) : ℂ) • nonlinSymbol (F s₀) ξ‖ₑ ^ (2 : ℝ))
      (f := fun _ => 0)
      (fun ξ => ENNReal.ofReal (4 * M ^ 2 * (Real.exp (2 * ((t - s₀) / 2)) * ((t - s₀) / 2)⁻¹ *
        Real.exp (-(4 * π ^ 2 * ((t - s₀) / 2) * ‖ξ‖ ^ 2)))))
      ?_ ?_ ?_ ?_
    · simpa using key
    · filter_upwards [self_mem_nhdsWithin] with s hs'
      have e1 : AEStronglyMeasurable
          (fun ξ => ((fracPhiFactor α (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ) volume :=
        (Lp.aestronglyMeasurable _).congr (hrep s hs')
      have e2 : AEStronglyMeasurable
          (fun ξ => ((fracPhiFactor α (t - s₀) ξ : ℝ) : ℂ) • nonlinSymbol (F s₀) ξ) volume :=
        (Lp.aestronglyMeasurable _).congr (hrep s₀ hs₀)
      exact (e1.sub e2).eNorm.pow_const _
    · have hnear : Iio (s₀ + (t - s₀) / 2) ∈ 𝓝[Ico 0 t] s₀ :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
      filter_upwards [self_mem_nhdsWithin, hnear] with s hs' hs''
      refine Eventually.of_forall fun ξ => ?_
      have hτ1 : (t - s₀) / 2 ≤ t - s := by
        simp only [mem_Iio] at hs''
        linarith
      have hτ2 : (t - s₀) / 2 ≤ t - s₀ := by linarith
      have p1 := phi_sq_le hα hτ₀ hτ1 ξ
      have p2 := phi_sq_le hα hτ₀ hτ2 ξ
      have n1 := Freq.fracPhiFactor_nonneg α (t - s) ξ
      have n2 := Freq.fracPhiFactor_nonneg α (t - s₀) ξ
      have m1 := hM s (hsub hs') ξ
      have m2 := hM s₀ (hsub hs₀) ξ
      have hnrm : ‖((fracPhiFactor α (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ -
          ((fracPhiFactor α (t - s₀) ξ : ℝ) : ℂ) • nonlinSymbol (F s₀) ξ‖ ≤
          fracPhiFactor α (t - s) ξ * M + fracPhiFactor α (t - s₀) ξ * M := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg n1]
          exact mul_le_mul_of_nonneg_left m1 n1
        · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg n2]
          exact mul_le_mul_of_nonneg_left m2 n2
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_two]
      have hn0 := norm_nonneg (((fracPhiFactor α (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ -
          ((fracPhiFactor α (t - s₀) ξ : ℝ) : ℂ) • nonlinSymbol (F s₀) ξ)
      exact (pow_le_pow_left₀ hn0 hnrm 2).trans (mul_add_mul_sq_le_four_mul p1 p2)
    · refine (Integrable.lintegral_lt_top ?_).ne
      exact ((integrable_exp_neg_sq (mul_pos (by positivity) hτ₀)).const_mul
        (Real.exp (2 * ((t - s₀) / 2)) * ((t - s₀) / 2)⁻¹)).const_mul (4 * M ^ 2)
    · refine Eventually.of_forall fun ξ => ?_
      have hc : ContinuousWithinAt
          (fun s => ((fracPhiFactor α (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ)
          (Ico 0 t) s₀ := by
        have e1 : Continuous (fun s : ℝ => ((fracPhiFactor α (t - s) ξ : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
            (((continuous_const.sub continuous_id).mul continuous_const).neg)))
        exact e1.continuousWithinAt.smul
          (((continuousOn_nonlinSymbol (hF 3) ξ).mono hsub) s₀ hs₀)
      have e2 : Tendsto (fun s => ((fracPhiFactor α (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ -
          ((fracPhiFactor α (t - s₀) ξ : ℝ) : ℂ) • nonlinSymbol (F s₀) ξ)
          (𝓝[Ico 0 t] s₀) (𝓝 0) := by
        simpa using hc.tendsto.sub_const
          (((fracPhiFactor α (t - s₀) ξ : ℝ) : ℂ) • nonlinSymbol (F s₀) ξ)
      have h3a := (continuous_eNorm.tendsto (0 : Coef)).comp e2
      rw [eNorm_zero] at h3a
      have h3 := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0).comp h3a
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
      exact h3
  have hlim2 : Tendsto (fun s => ((∫⁻ ξ, ‖((fracPhiFactor α (t - s) ξ : ℝ) : ℂ) •
      nonlinSymbol (F s) ξ - ((fracPhiFactor α (t - s₀) ξ : ℝ) : ℂ) • nonlinSymbol (F s₀) ξ‖ₑ ^
        (2 : ℝ)) ^ (1 / 2 : ℝ)).toReal) (𝓝[Ico 0 t] s₀) (𝓝 0) := by
    have e1 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hlim
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at e1
    have e2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp e1
    rw [ENNReal.toReal_zero] at e2
    exact e2
  refine hlim2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs'
  exact (hnorm s hs').symm

private theorem norm_power_bilin_le {α : ℝ} (hα : 1 < α) (h1 : PowerBilinPhysStatement α)
    {T : ℝ} {F : ℝ → Space → Coef} (hF : ∀ m, IsHsCurve m F 0 T)
    (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) :
    ∃ C : ℝ, ∀ s ∈ Icc 0 T, ∀ τ : ℝ, 0 < τ →
      ‖fracBilinX α τ (embedX (physField (F s))) (embedX (physField (F s)))‖ ≤
        C * τ ^ (-(1 / (2 * α))) := by
  obtain ⟨B, hBt, hBb⟩ := nonlin_l2_bound (hF 3)
  refine ⟨B.toReal, fun s hsT τ hτ => ?_⟩
  have hrep := h1 (F s) ((hF 0).1 s hsT).1 (hs s hsT) (fun m => ((hF m).1 s hsT).2) τ hτ
  have e : ‖fracBilinX α τ (embedX (physField (F s))) (embedX (physField (F s)))‖ =
      ‖((fracBilinX α τ (embedX (physField (F s))) (embedX (physField (F s))) : X) : L2C)‖ := rfl
  rw [e, Lp.norm_def, eLpNorm_congr_ae hrep]
  have hle : eLpNorm (fun ξ => ((fracPhiFactor α τ ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ) 2 volume ≤
      ENNReal.ofReal (τ ^ (-(1 / (2 * α)))) * eLpNorm (nonlinSymbol (F s)) 2 volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((Lp.aestronglyMeasurable _).congr hrep)
      (Eventually.of_forall fun ξ => by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Freq.fracPhiFactor_nonneg α τ ξ)]
        exact mul_le_mul_of_nonneg_right (phi_le_rpow hα hτ ξ) (norm_nonneg _)) 2
  have hfin : ENNReal.ofReal (τ ^ (-(1 / (2 * α)))) * B ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt
  calc (eLpNorm (fun ξ => ((fracPhiFactor α τ ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ) 2 volume).toReal
      ≤ (ENNReal.ofReal (τ ^ (-(1 / (2 * α)))) * B).toReal :=
        ENNReal.toReal_mono hfin (hle.trans (by gcongr; exact hBb s hsT))
    _ = B.toReal * τ ^ (-(1 / (2 * α))) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm]

theorem powerBilinContinuous_of (α : ℝ) (hα : 1 < α) (h1 : PowerBilinPhysStatement α)
    (_h2 : PowerSolenoidalStatement α) : PowerBilinContinuousStatement α := by
  intro T hT F hF hs
  exact ⟨fun t ht => continuousOn_power_bilin hα h1 hF hs ht, norm_power_bilin_le hα h1 hF hs⟩

end Breakdown.SmoothFlow
