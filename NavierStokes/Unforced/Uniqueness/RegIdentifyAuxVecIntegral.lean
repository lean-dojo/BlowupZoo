/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegIdentifyAuxBilin
public import NavierStokes.Unforced.Uniqueness.RegUniqueAux3
public import PDE.Analysis.Complex.Definitions

/-!
# Continuity and a bound of the bilinear term along a solution on the Fourier side

Along a curve `F` on the Fourier side, the bilinear term at time lag `τ` of the embedded physical
field of `F(s)` is continuous in `s` and has norm at most `C τ^{-1/2}`. If `FieldOpRealized` and
`BilinH1Formula` hold, `Breakdown.SmoothFlow.continuousOn_bilinX_physField` gives the continuity on
`[0, t)` at time lag `t - s`, and `Breakdown.SmoothFlow.norm_bilinX_physField_le` the bound.
`Breakdown.SmoothFlow.intervalIntegrable_bilinX_physField` uses both.

## Motivation

The integral in time of the bilinear term exists if the integrand is continuous away from the
endpoint and has an integrable bound near it. This module proves both. It serves the
identification of the Fourier solution with the mild solution, in the regularity step of the chain
from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

The bilinear term at time lag `τ` of the embedded physical field of `F(s)` is the function
`φ(τ, ξ) N(F(s))(ξ)` with `φ(τ, ξ) = 2π |ξ| e^{-4π² τ |ξ|²}`. The factor satisfies
`φ(τ, ξ) ≤ τ^{-1/2}`, and the `L²` norm of `N(F(s))` is bounded on `[0, T]` along a curve that is
continuous in `H³`. This gives the bound `C τ^{-1/2}`. For continuity in `s` on `[0, t)`, the
nonlinear term is bounded and continuous in `s` at each frequency, and for `τ ≥ τ₀ > 0` the
square of `φ` is dominated by an integrable Gaussian; dominated convergence gives convergence
in `L²`.

## Main results

* **all** `Breakdown.SmoothFlow.continuousOn_bilinX_physField`: assume `FieldOpRealized` and
  `BilinH1Formula`. For `T > 0`, a curve `F` continuous in every `Hᵐ` on `[0, T]` and solenoidal,
  and `t` in `[0, T]`, the bilinear term at time lag `t - s` of the embedded physical field of
  `F(s)` is continuous in `s` on `[0, t)`, with values in `X`.
* **all** `Breakdown.SmoothFlow.norm_bilinX_physField_le`: under the same hypotheses there is
  `C` such that for every `s` in `[0, T]` and every `τ > 0` the norm of the bilinear term at
  time lag `τ` of the embedded physical field of `F(s)` is at most `C τ^{-1/2}`.

## Relations

Uses `Breakdown.SmoothFlow.coe_bilinX_physField` of
`NavierStokes.Unforced.Uniqueness.RegIdentifyAuxBilin` and the bounds of
`NavierStokes.Unforced.Uniqueness.RegUniqueAux3`. Used by
`Breakdown.SmoothFlow.intervalIntegrable_bilinX_physField` in
`NavierStokes.Unforced.Uniqueness.RegIdentifyAux`.

## What stays open

`FieldOpRealized` and `BilinH1Formula` are hypotheses here; the folder `FreqTr` proves them.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

private theorem phiFactor_le_rpow {τ : ℝ} (hτ : 0 < τ) (ξ : Space) :
    phiFactor τ ξ ≤ τ ^ (-(1 / 2 : ℝ)) := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  have hs' : Real.sqrt τ ≠ 0 := hs.ne'
  set y := 2 * π * Real.sqrt τ * ‖ξ‖ with hy
  have hy2 : y ^ 2 = 4 * π ^ 2 * τ * ‖ξ‖ ^ 2 := by
    rw [hy]
    have := Real.sq_sqrt hτ.le
    ring_nf
    rw [this]
    ring
  have hrp : τ ^ (-(1 / 2 : ℝ)) = (Real.sqrt τ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hτ.le]
  have key : phiFactor τ ξ = (Real.sqrt τ)⁻¹ * (y * Real.exp (-(y ^ 2))) := by
    rw [phiFactor, ← hy2, ← mul_assoc]
    congr 1
    rw [hy]
    field_simp
  have h2 : y * Real.exp (-(y ^ 2)) ≤ 1 := by
    have he : Real.exp (y ^ 2) * Real.exp (-(y ^ 2)) = 1 := by
      rw [← Real.exp_add]
      simp
    have hp : 0 < Real.exp (-(y ^ 2)) := Real.exp_pos _
    have h1 : y ≤ Real.exp (y ^ 2) := by
      have := Real.add_one_le_exp (y ^ 2)
      nlinarith [sq_nonneg (y - 1)]
    nlinarith
  rw [key, hrp]
  have hi : 0 ≤ (Real.sqrt τ)⁻¹ := inv_nonneg.2 hs.le
  calc (Real.sqrt τ)⁻¹ * (y * Real.exp (-(y ^ 2))) ≤ (Real.sqrt τ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h2 hi
    _ = (Real.sqrt τ)⁻¹ := mul_one _

private theorem phiFactor_sq_le {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h : τ₀ ≤ τ) (ξ : Space) :
    phiFactor τ ξ ^ 2 ≤ τ₀⁻¹ * Real.exp (-(4 * π ^ 2 * τ₀ * ‖ξ‖ ^ 2)) := by
  have hmono : phiFactor τ ξ ≤ phiFactor τ₀ ξ := by
    unfold phiFactor
    have : 0 ≤ 2 * π * ‖ξ‖ := by positivity
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) this
    have : 0 ≤ 4 * π ^ 2 * ‖ξ‖ ^ 2 := by positivity
    nlinarith
  have hn : 0 ≤ phiFactor τ ξ := Freq.phiFactor_nonneg τ ξ
  have hsq : phiFactor τ ξ ^ 2 ≤ phiFactor τ₀ ξ ^ 2 := pow_le_pow_left₀ hn hmono 2
  refine hsq.trans ?_
  set x := 4 * π ^ 2 * τ₀ * ‖ξ‖ ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hex : x * Real.exp (-x) ≤ 1 := by
    have he : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add]
      simp
    have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hp : 0 < Real.exp (-x) := Real.exp_pos _
    nlinarith
  have e : phiFactor τ₀ ξ ^ 2 = τ₀⁻¹ * (x * Real.exp (-x)) * Real.exp (-x) := by
    unfold phiFactor
    rw [← hx, hx]
    field_simp
    ring
  rw [e]
  have hi : 0 ≤ τ₀⁻¹ := inv_nonneg.2 h0.le
  have hp : 0 < Real.exp (-x) := Real.exp_pos _
  calc τ₀⁻¹ * (x * Real.exp (-x)) * Real.exp (-x) ≤ τ₀⁻¹ * 1 * Real.exp (-x) := by
        gcongr
    _ = τ₀⁻¹ * Real.exp (-x) := by ring

/-- The bilinear term along a solution on the Fourier side is continuous in `s` on `[0, t)`. If
`FieldOpRealized` and `BilinH1Formula` hold, `T > 0`, `F` is continuous in every `Hᵐ` on `[0, T]`
and solenoidal at each time, and `t` is in `[0, T]`, then `s ↦ bilinX (t - s) (embedX (physField (F
s))) (embedX (physField (F s)))` is continuous on `[0, t)`. The proof writes the term as
`φ(t - s, ξ) N(F(s))(ξ)` with `Breakdown.SmoothFlow.coe_bilinX_physField` and applies dominated
convergence in `L²`: the nonlinear term is bounded and continuous in `s` at each `ξ`, and near `s₀`
the square of `φ` is at most an integrable Gaussian. -/
theorem continuousOn_bilinX_physField (hR : FieldOpRealized) (hB : BilinH1Formula)
    {T : ℝ} (_hT : 0 < T) {F : ℝ → Space → Coef} (hF : ∀ m, IsHsCurve m F 0 T)
    (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn
      (fun s => bilinX (t - s) (embedX (physField (F s))) (embedX (physField (F s)))) (Ico 0 t) := by
  -- Take a bound `M` of the norm of `nonlinSymbol (F s) ξ`, for all `s` in `Icc 0 T` and all `ξ`
  -- (`nonlinSymbol_bound`).
  obtain ⟨M, hM0, hM⟩ := nonlinSymbol_bound (hF 3)
  have hsub : Ico 0 t ⊆ Icc 0 T := fun s hs' => ⟨hs'.1, hs'.2.le.trans ht.2⟩
  -- For `s ∈ Ico 0 t` the bilinear term is `phiFactor (t - s) ξ` times `nonlinSymbol (F s) ξ` for
  -- almost every `ξ` (`coe_bilinX_physField`).
  have hrep : ∀ s ∈ Ico 0 t,
      ((bilinX (t - s) (embedX (physField (F s))) (embedX (physField (F s))) : X) :
        Space → Coef) =ᵐ[volume]
        fun ξ => ((phiFactor (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ := fun s hs' =>
    coe_bilinX_physField hR hB ((hF 0).1 s (hsub hs')).1 (hs s (hsub hs'))
      (fun m => ((hF m).1 s (hsub hs')).2) (sub_pos.2 hs'.2)
  -- Fix `s₀` in `Ico 0 t`. Continuity at `s₀` means that the norm of the difference of the bilinear
  -- terms at `s` and `s₀` tends to zero.
  intro s₀ hs₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  -- By `hrep` this norm is the square root of the integral over `ξ` of the squared difference of
  -- the two functions (`hnorm`).
  have hnorm : ∀ s ∈ Ico 0 t,
      ‖bilinX (t - s) (embedX (physField (F s))) (embedX (physField (F s))) -
        bilinX (t - s₀) (embedX (physField (F s₀))) (embedX (physField (F s₀)))‖ =
      ((∫⁻ ξ, ‖((phiFactor (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ -
        ((phiFactor (t - s₀) ξ : ℝ) : ℂ) • nonlinSymbol (F s₀) ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)).toReal := by
    intro s hs'
    have e : ‖bilinX (t - s) (embedX (physField (F s))) (embedX (physField (F s))) -
        bilinX (t - s₀) (embedX (physField (F s₀))) (embedX (physField (F s₀)))‖ =
        ‖((bilinX (t - s) (embedX (physField (F s))) (embedX (physField (F s))) : X) : L2C) -
          ((bilinX (t - s₀) (embedX (physField (F s₀))) (embedX (physField (F s₀))) : X) : L2C)‖ :=
      rfl
    rw [e, Lp.norm_def, eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans ((hrep s hs').sub (hrep s₀ hs₀))),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (((Lp.aestronglyMeasurable _).congr (hrep s hs')).sub
          ((Lp.aestronglyMeasurable _).congr (hrep s₀ hs₀)))]
    simp only [ENNReal.toReal_ofNat]
    rfl
  have hτ₀ : 0 < (t - s₀) / 2 := by linarith [hs₀.2]
  -- The integral tends to zero as `s` tends to `s₀` in `Ico 0 t` (`hlim`), by dominated convergence
  -- with a Gaussian majorant.
  have hlim : Tendsto (fun s => ∫⁻ ξ, ‖((phiFactor (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ -
      ((phiFactor (t - s₀) ξ : ℝ) : ℂ) • nonlinSymbol (F s₀) ξ‖ₑ ^ (2 : ℝ)) (𝓝[Ico 0 t] s₀) (𝓝 0) := by
    have key := tendsto_lintegral_filter_of_dominated_convergence' (μ := volume)
      (l := 𝓝[Ico 0 t] s₀)
      (F := fun s ξ => ‖((phiFactor (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ -
        ((phiFactor (t - s₀) ξ : ℝ) : ℂ) • nonlinSymbol (F s₀) ξ‖ₑ ^ (2 : ℝ)) (f := fun _ => 0)
      (fun ξ => ENNReal.ofReal (4 * M ^ 2 * (((t - s₀) / 2)⁻¹ *
        Real.exp (-(4 * π ^ 2 * ((t - s₀) / 2) * ‖ξ‖ ^ 2)))))
      ?_ ?_ ?_ ?_
    · simpa using key
    · filter_upwards [self_mem_nhdsWithin] with s hs'
      have h1 : AEStronglyMeasurable
          (fun ξ => ((phiFactor (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ) volume :=
        (Lp.aestronglyMeasurable _).congr (hrep s hs')
      have h2 : AEStronglyMeasurable
          (fun ξ => ((phiFactor (t - s₀) ξ : ℝ) : ℂ) • nonlinSymbol (F s₀) ξ) volume :=
        (Lp.aestronglyMeasurable _).congr (hrep s₀ hs₀)
      exact (h1.sub h2).eNorm.pow_const _
    -- Domination: for `s` below `s₀ + (t - s₀) / 2` both time lags are at least `(t - s₀) / 2`, so
    -- `phiFactor_sq_le` and the bound `M` give the majorant.
    · have hnear : Iio (s₀ + (t - s₀) / 2) ∈ 𝓝[Ico 0 t] s₀ :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
      filter_upwards [self_mem_nhdsWithin, hnear] with s hs' hs''
      refine Eventually.of_forall fun ξ => ?_
      have hτ1 : (t - s₀) / 2 ≤ t - s := by
        simp only [mem_Iio] at hs''
        linarith
      have hτ2 : (t - s₀) / 2 ≤ t - s₀ := by linarith
      have p1 := phiFactor_sq_le hτ₀ hτ1 ξ
      have p2 := phiFactor_sq_le hτ₀ hτ2 ξ
      have n1 := Freq.phiFactor_nonneg (t - s) ξ
      have n2 := Freq.phiFactor_nonneg (t - s₀) ξ
      have m1 := hM s (hsub hs') ξ
      have m2 := hM s₀ (hsub hs₀) ξ
      have hnrm : ‖((phiFactor (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ -
          ((phiFactor (t - s₀) ξ : ℝ) : ℂ) • nonlinSymbol (F s₀) ξ‖ ≤
          phiFactor (t - s) ξ * M + phiFactor (t - s₀) ξ * M := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg n1]
          exact mul_le_mul_of_nonneg_left m1 n1
        · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg n2]
          exact mul_le_mul_of_nonneg_left m2 n2
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_two]
      have hn0 := norm_nonneg (((phiFactor (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ -
          ((phiFactor (t - s₀) ξ : ℝ) : ℂ) • nonlinSymbol (F s₀) ξ)
      calc _ ≤ (phiFactor (t - s) ξ * M + phiFactor (t - s₀) ξ * M) ^ 2 :=
            pow_le_pow_left₀ hn0 hnrm 2
        _ ≤ _ := by
            nlinarith [mul_nonneg (sq_nonneg M) (sq_nonneg (phiFactor (t - s) ξ - phiFactor (t - s₀) ξ)),
              mul_le_mul_of_nonneg_left p1 (sq_nonneg M), mul_le_mul_of_nonneg_left p2 (sq_nonneg M)]
    · refine (Integrable.lintegral_lt_top ?_).ne
      exact ((integrable_exp_neg_sq (mul_pos (by positivity) hτ₀)).const_mul
        (((t - s₀) / 2)⁻¹)).const_mul (4 * M ^ 2)
    -- Pointwise convergence: for each `ξ`, `phiFactor (t - s) ξ` and `nonlinSymbol (F s) ξ` are
    -- continuous in `s` at `s₀`.
    · refine Eventually.of_forall fun ξ => ?_
      have hc : ContinuousWithinAt
          (fun s => ((phiFactor (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ) (Ico 0 t) s₀ := by
        have h1 : Continuous (fun s : ℝ => ((phiFactor (t - s) ξ : ℝ) : ℂ)) := by
          unfold phiFactor
          fun_prop
        exact h1.continuousWithinAt.smul (((continuousOn_nonlinSymbol (hF 3) ξ).mono hsub) s₀ hs₀)
      have h2 : Tendsto (fun s => ((phiFactor (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ -
          ((phiFactor (t - s₀) ξ : ℝ) : ℂ) • nonlinSymbol (F s₀) ξ) (𝓝[Ico 0 t] s₀) (𝓝 0) := by
        simpa using hc.tendsto.sub_const (((phiFactor (t - s₀) ξ : ℝ) : ℂ) • nonlinSymbol (F s₀) ξ)
      have h3a := (continuous_eNorm.tendsto (0 : Coef)).comp h2
      rw [eNorm_zero] at h3a
      have h3 := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0).comp h3a
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
      exact h3
  -- So the square root, as a real number, tends to zero as well (`hlim2`), and `hnorm` turns this
  -- into the claim.
  have hlim2 : Tendsto (fun s => ((∫⁻ ξ, ‖((phiFactor (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ -
      ((phiFactor (t - s₀) ξ : ℝ) : ℂ) • nonlinSymbol (F s₀) ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)).toReal)
      (𝓝[Ico 0 t] s₀) (𝓝 0) := by
    have h1 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hlim
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    rw [ENNReal.toReal_zero] at h2
    exact h2
  refine hlim2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs'
  exact (hnorm s hs').symm

/-- If `FieldOpRealized` and `BilinH1Formula` hold, there is `C` with
`‖bilinX τ (embedX u(s)) (embedX u(s))‖ ≤ C τ^{-1/2}` for all `s` in `[0, T]` and `τ > 0`. Here
`u(s) = physField (F s)`, `T > 0`, and `F` is a curve of symbols that is continuous in every `Hᵐ` on
`[0, T]` and solenoidal at each time. -/
theorem norm_bilinX_physField_le (hR : FieldOpRealized) (hB : BilinH1Formula)
    {T : ℝ} (_hT : 0 < T) {F : ℝ → Space → Coef} (hF : ∀ m, IsHsCurve m F 0 T)
    (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) :
    ∃ C : ℝ, ∀ s ∈ Icc 0 T, ∀ τ : ℝ, 0 < τ →
      ‖bilinX τ (embedX (physField (F s))) (embedX (physField (F s)))‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨B, hBt, hBb⟩ := nonlin_l2_bound (hF 3)
  refine ⟨B.toReal, fun s hsT τ hτ => ?_⟩
  have hrep := coe_bilinX_physField hR hB ((hF 0).1 s hsT).1 (hs s hsT)
    (fun m => ((hF m).1 s hsT).2) hτ
  have e : ‖bilinX τ (embedX (physField (F s))) (embedX (physField (F s)))‖ =
      ‖((bilinX τ (embedX (physField (F s))) (embedX (physField (F s))) : X) : L2C)‖ := rfl
  rw [e, Lp.norm_def, eLpNorm_congr_ae hrep]
  have hle : eLpNorm (fun ξ => ((phiFactor τ ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ) 2 volume ≤
      ENNReal.ofReal (τ ^ (-(1 / 2 : ℝ))) * eLpNorm (nonlinSymbol (F s)) 2 volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((Lp.aestronglyMeasurable _).congr hrep)
      (Eventually.of_forall fun ξ => by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Freq.phiFactor_nonneg τ ξ)]
        exact mul_le_mul_of_nonneg_right (phiFactor_le_rpow hτ ξ) (norm_nonneg _)) 2
  have hfin : ENNReal.ofReal (τ ^ (-(1 / 2 : ℝ))) * B ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt
  calc (eLpNorm (fun ξ => ((phiFactor τ ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ) 2 volume).toReal
      ≤ (ENNReal.ofReal (τ ^ (-(1 / 2 : ℝ))) * B).toReal :=
        ENNReal.toReal_mono hfin (hle.trans (by gcongr; exact hBb s hsT))
    _ = B.toReal * τ ^ (-(1 / 2 : ℝ)) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm]

end Breakdown.SmoothFlow
