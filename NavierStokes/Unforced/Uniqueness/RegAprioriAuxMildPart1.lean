/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegToolkit
import PDE.Analysis.Normed.PiLp.CompareExp
public import PDE.Analysis.Complex.Definitions

/-!
# A bound of the symbol at one frequency from the Duhamel formula

## Motivation

The Duhamel inequality for the Sobolev norm starts from a bound at each frequency. This module
proves that bound. It serves the a priori estimate of the regularity step of the chain from a
profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

In the Duhamel formula the heat factor `e^{-4π²(t-s)|ξ|²}` is at most one, and
`2π |ξ| e^{-4π²τ|ξ|²} ≤ τ^{-1/2}`. For a solenoidal symbol the advection term has the divergence
form `2πi ∑ⱼ ξⱼ (fⱼ ∗ fᵢ)(ξ)`, and the projection onto the plane orthogonal to `ξ` does not
increase the norm. So the nonlinear term at `ξ` is at most `2π |ξ|` times the sum `S(f)(ξ)` of
the absolute values of the convolutions `fⱼ ∗ fᵢ`, and the factor `|ξ|` is absorbed by the heat
factor at the cost of `(t - s)^{-1/2}`.

## Main results

* **definition** `Breakdown.SmoothFlow.convEnormSum`: `S(f)(ξ) = ∑ᵢ ∑ⱼ |(fⱼ ∗ fᵢ)(ξ)|`, the sum of
  the absolute values of the convolutions of the components of a symbol `f`.
* **all** `Breakdown.SmoothFlow.enorm_mild_le`: for `m ≥ 3` there is `c ≥ 0` such that for every
  curve `F` that is continuous in `Hᵐ` on `[0, T]`, satisfies the Duhamel formula and is
  solenoidal at each time, for every `t` in `[0, T]` and every `ξ`,
  `|F(t, ξ)| ≤ |F(0, ξ)| + ∫₀ᵗ c (t - s)^{-1/2} S(F(s))(ξ) ds`.

## Relations

Uses `Breakdown.SmoothFlow.advectionSymbol_eq_div` of
`NavierStokes.Unforced.Uniqueness.RegToolkit`. The definition is used by seven modules, among
them `NavierStokes.Unforced.Uniqueness.RegAprioriAuxMild`,
`NavierStokes.Unforced.Frac.RegPowerMild` and
`NavierStokes.Unforced.FracCert.SmoothMomentStepSymbol`. The bound is used by
`NavierStokes.Unforced.Uniqueness.RegAprioriAuxMild`.

## What stays open

Nothing beyond the hypotheses on the curve. The statement gives the existence of the constant
`c`, not its value.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

/-- `S(f)(ξ) = ∑ᵢ ∑ⱼ |(fⱼ ∗ fᵢ)(ξ)|`, the sum of the absolute values of the convolutions of the
components of a symbol `f`. -/
def convEnormSum (f : Space → Coef) (ξ : Space) : ℝ≥0∞ :=
  ∑ i, ∑ j, ‖convC (fun η => f η j) (fun η => f η i) ξ‖ₑ

private theorem heatSymbol_le_one {τ : ℝ} (hτ : 0 ≤ τ) (ξ : Space) : heatSymbol τ ξ ≤ 1 := by
  unfold heatSymbol
  rw [Real.exp_le_one_iff, neg_nonpos]
  positivity

private theorem heatSymbol_mul_le {τ : ℝ} (hτ : 0 < τ) (ξ : Space) :
    heatSymbol τ ξ * (2 * π * ‖ξ‖) ≤ τ ^ (-(1 / 2 : ℝ)) := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hpow : τ ^ (-(1 / 2 : ℝ)) = (Real.sqrt τ)⁻¹ := by
    rw [Real.rpow_neg hτ.le, Real.sqrt_eq_rpow]
  rw [hpow, inv_eq_one_div, le_div_iff₀ hs]
  have hy : 0 ≤ 2 * π * ‖ξ‖ * Real.sqrt τ := by positivity
  have hexp : heatSymbol τ ξ = Real.exp (-((2 * π * ‖ξ‖ * Real.sqrt τ) ^ 2)) := by
    unfold heatSymbol
    congr 1
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hτ.le]
    ring
  have h1 : 2 * π * ‖ξ‖ * Real.sqrt τ ≤ Real.exp ((2 * π * ‖ξ‖ * Real.sqrt τ) ^ 2) := by
    nlinarith [Real.add_one_le_exp ((2 * π * ‖ξ‖ * Real.sqrt τ) ^ 2),
      sq_nonneg (2 * π * ‖ξ‖ * Real.sqrt τ - 1)]
  calc heatSymbol τ ξ * (2 * π * ‖ξ‖) * Real.sqrt τ =
        Real.exp (-((2 * π * ‖ξ‖ * Real.sqrt τ) ^ 2)) * (2 * π * ‖ξ‖ * Real.sqrt τ) := by
        rw [hexp]
        ring
    _ ≤ Real.exp (-((2 * π * ‖ξ‖ * Real.sqrt τ) ^ 2)) *
        Real.exp ((2 * π * ‖ξ‖ * Real.sqrt τ) ^ 2) := by gcongr
    _ = 1 := by rw [← Real.exp_add]; simp


theorem enorm_advectionSymbol_le {f : Space → Coef} (hf : IsSolenoidalSymbol f)
    (hm : AEStronglyMeasurable f volume) (h1 : freqL1Norm f < ⊤) (h2 : gradFreqL1Norm f < ⊤)
    (h3 : hsNormSq 1 f < ⊤) (ξ : Space) :
    ‖advectionSymbol f ξ‖ₑ ≤ ENNReal.ofReal (2 * π * ‖ξ‖) * convEnormSum f ξ := by
  rw [advectionSymbol_eq_div hf hm h1 h2 h3 ξ, ← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (q := 2 * π * ‖ξ‖ *
    ∑ i, ∑ j, ‖convC (fun η => f η j) (fun η => f η i) ξ‖) ?_).trans (le_of_eq ?_)
  · refine (PiLp.norm_le_sum_norm _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ‖2 * (π : ℂ) * Complex.I * ∑ j, ((ξ j : ℝ) : ℂ) *
            convC (fun η => f η j) (fun η => f η i) ξ‖ =
          2 * π * ‖∑ j, ((ξ j : ℝ) : ℂ) * convC (fun η => f η j) (fun η => f η i) ξ‖ := by
          rw [norm_mul]
          simp [abs_of_pos pi_pos]
      _ ≤ 2 * π * ∑ j, ‖ξ‖ * ‖convC (fun η => f η j) (fun η => f η i) ξ‖ := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul, Complex.norm_real]
          gcongr
          exact PiLp.norm_apply_le ξ j
      _ = 2 * π * ‖ξ‖ * ∑ j, ‖convC (fun η => f η j) (fun η => f η i) ξ‖ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  · rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    simp only [ofReal_norm]

private theorem enorm_varConst_le {F : ℝ → Space → Coef} {T t : ℝ} (hD : IsVarConstSymbol F 0 T)
    (ht : t ∈ Icc 0 T) (ξ : Space) :
    ‖F t ξ‖ₑ ≤ ‖F 0 ξ‖ₑ + ∫⁻ s in Ioo 0 t,
      ENNReal.ofReal (heatSymbol (t - s) ξ) * ‖nonlinSymbol (F s) ξ‖ₑ := by
  rw [hD t ht ξ]
  refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [eNorm_smul]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (heatSymbol_nonneg' _ _)]
    exact ENNReal.ofReal_le_one.mpr (heatSymbol_le_one (by simpa using ht.1) ξ)
  · rw [intervalIntegral.integral_of_le ht.1]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine lintegral_mono fun s => ?_
    rw [eNorm_smul, ← ofReal_norm (((heatSymbol (t - s) ξ : ℝ) : ℂ)), Complex.norm_real,
      Real.norm_of_nonneg (heatSymbol_nonneg' _ _)]

/-- For `m ≥ 3` there is `c ≥ 0` with `|F(t, ξ)| ≤ |F(0, ξ)| + ∫₀ᵗ c (t - s)^{-1/2} S(F(s))(ξ) ds`
for every `t` in `[0, T]` and every `ξ`. Here `F` is any curve that is continuous in `Hᵐ` on
`[0, T]`, satisfies the Duhamel formula there and is solenoidal at each time of `[0, T]`, and `S` is
`convEnormSum`. -/
theorem enorm_mild_le (m : ℕ) (hm : 3 ≤ m) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (T : ℝ) (F : ℝ → Space → Coef) (t : ℝ), IsHsCurve m F 0 T → IsVarConstSymbol F 0 T →
      (∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) → t ∈ Icc 0 T → ∀ ξ,
      ‖F t ξ‖ₑ ≤ ‖F 0 ξ‖ₑ + ∫⁻ s in Ioo 0 t,
        ENNReal.ofReal (c * (t - s) ^ (-(1 / 2 : ℝ))) * convEnormSum (F s) ξ := by
  obtain ⟨C1, hC1⟩ := weightedFreqL1_le 1
  obtain ⟨C0, hC0⟩ := weightedFreqL1_le 0
  refine ⟨1, zero_le_one, fun T F t hF hD hS ht ξ => ?_⟩
  refine (enorm_varConst_le hD ht ξ).trans (add_le_add le_rfl ?_)
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
  obtain ⟨hmeas, hfin⟩ := hF.1 s hsT
  have hτ : 0 < t - s := sub_pos.mpr hs.2
  have hmono : ∀ k, k ≤ m → hsNormSq k (F s) < ⊤ := fun k hk =>
    lt_of_le_of_lt (hsNormSq_le_of_le hk _) hfin
  have hW : freqL1Norm (F s) < ⊤ := by
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C0))
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hmono 2 (by omega)).ne))
    refine le_trans (lintegral_mono fun ξ => ?_) (hC0 (F s))
    simp
  have hG : gradFreqL1Norm (F s) < ⊤ := by
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C1))
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hmono 3 (by omega)).ne))
    refine le_trans (lintegral_mono fun ξ => ?_) (hC1 (F s))
    gcongr
    simp
  rw [one_mul, nonlinSymbol, eNorm_neg]
  calc ENNReal.ofReal (heatSymbol (t - s) ξ) * ‖divFreeC ξ (advectionSymbol (F s) ξ)‖ₑ ≤
        ENNReal.ofReal (heatSymbol (t - s) ξ) * ‖advectionSymbol (F s) ξ‖ₑ := by
        gcongr
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (pm_norm_projC_le _ _)
    _ ≤ ENNReal.ofReal (heatSymbol (t - s) ξ) *
        (ENNReal.ofReal (2 * π * ‖ξ‖) * convEnormSum (F s) ξ) := by
        gcongr
        exact enorm_advectionSymbol_le (hS s hsT) hmeas hW hG (hmono 1 (by omega)) ξ
    _ = ENNReal.ofReal (heatSymbol (t - s) ξ * (2 * π * ‖ξ‖)) * convEnormSum (F s) ξ := by
        rw [ENNReal.ofReal_mul (heatSymbol_nonneg' _ _), ← mul_assoc]
    _ ≤ _ := by
        gcongr
        exact heatSymbol_mul_le hτ ξ

end Breakdown.SmoothFlow
