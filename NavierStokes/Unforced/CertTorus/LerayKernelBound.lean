/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.KernelStatementsIntegral

/-!
# The Leray kernel is bounded by `C (|x| + √τ)⁻⁴`

The Leray kernel satisfies the one pointwise bound through which every convolution with it is
estimated: `|lerayKernel i j k τ x| ≤ C/(‖x‖ + √τ)⁴` for `τ > 0`.
`Breakdown.FarField.lerayKernelBound_of_heatKernelBounds` derives this proposition,
`LerayKernelBound`, from the bounds `HeatKernelBounds` of the heat kernel, with twice their
constant. `NavierStokes.Unforced.CertTorus.IntegralEquationClosed` uses it to state
`Breakdown.FarField.lerayKernelBound_holds`.

## Motivation

The convolution with the Leray kernel is estimated everywhere through one pointwise bound:
`|lerayKernel i j k τ x| ≤ C/(|x| + √τ)⁴`. This is the proposition `LerayKernelBound`. The
module derives it from the bounds of the heat kernel. It serves the integral equation of an
orbit and the decay of the far field in the proof that a weak profile gives a profile, on
the way from a cell system to the statement on the torus (question `unforced`).

## The idea

The kernel has two parts. The first, `-x_k/(2τ) G_τ(x)` for `i = j`, is bounded by
`C/(|x| + √τ)⁴` by the bound of the first derivative of the heat kernel. The second is the
integral over `ρ > τ` of the third derivative, which is bounded by `C/(|x| + √ρ)⁶`, hence by
`C/((|x| + √ρ)⁵ √ρ)`. This function of `ρ` has the antiderivative `-(C/2) (|x| + √ρ)⁻⁴`, so
its integral over `(τ, ∞)` is `(C/2)/(|x| + √τ)⁴`. The sum of the two parts gives the
constant `2C`.

## Main results

* **general lemma** `Breakdown.FarField.lerayKernelBound_of_heatKernelBounds`: `HeatKernelBounds`
  implies `LerayKernelBound`: there is `C` such that for all `i`, `j`, `k`, `τ > 0` and `x`,
  `|lerayKernel i j k τ x| ≤ C/(‖x‖ + √τ)⁴`.

The module has 2 private lemmas, the antiderivative and the integral over `(τ, ∞)`.

## Relations

The propositions are defined in `NavierStokes.Unforced.CertTorus.KernelStatements`. The
hypothesis is proved in `NavierStokes.Unforced.CertTorus.HeatKernelBounds`. The theorem is
used in `NavierStokes.Unforced.CertTorus.IntegralEquationClosed`, which states
`Breakdown.FarField.lerayKernelBound_holds`.

## What stays open

Nothing: the implication is proved as stated.
-/

@[expose] public section

open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.FarField

namespace Internal

private lemma hasDerivAt_neg_inv_pow_add_sqrt (a C ρ : ℝ) (ha : 0 ≤ a) (hρ : 0 < ρ) :
    HasDerivAt (fun r : ℝ => -(C / 2) * ((a + Real.sqrt r) ^ 4)⁻¹)
      (C / ((a + Real.sqrt ρ) ^ 5 * Real.sqrt ρ)) ρ := by
  have hs : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  have hpos : 0 < a + Real.sqrt ρ := by linarith
  have h1 : HasDerivAt (fun r : ℝ => a + Real.sqrt r) (1 / (2 * Real.sqrt ρ)) ρ :=
    (Real.hasDerivAt_sqrt hρ.ne').const_add a
  have h2 := (h1.pow 4).inv (pow_ne_zero 4 hpos.ne')
  have h3 := h2.const_mul (-(C / 2))
  refine h3.congr_deriv ?_
  simp only [Pi.pow_apply]
  rw [show (4 : ℕ) - 1 = 3 from rfl]
  field_simp
  ring

private lemma integral_Ioi_inv_pow_add_sqrt (a C τ : ℝ) (ha : 0 ≤ a) (hτ : 0 < τ) (hC : 0 ≤ C) :
    IntegrableOn (fun ρ => C / ((a + Real.sqrt ρ) ^ 5 * Real.sqrt ρ)) (Ioi τ) ∧
      ∫ ρ in Ioi τ, C / ((a + Real.sqrt ρ) ^ 5 * Real.sqrt ρ) = C / 2 / (a + Real.sqrt τ) ^ 4 := by
  have hderiv : ∀ ρ ∈ Ici τ, HasDerivAt (fun r : ℝ => -(C / 2) * ((a + Real.sqrt r) ^ 4)⁻¹)
      (C / ((a + Real.sqrt ρ) ^ 5 * Real.sqrt ρ)) ρ :=
    fun ρ hρ => hasDerivAt_neg_inv_pow_add_sqrt a C ρ ha (lt_of_lt_of_le hτ hρ)
  have hnn : ∀ ρ ∈ Ioi τ, 0 ≤ C / ((a + Real.sqrt ρ) ^ 5 * Real.sqrt ρ) := fun ρ _ => by
    have : 0 ≤ a + Real.sqrt ρ := add_nonneg ha (Real.sqrt_nonneg ρ)
    positivity
  have hlim : Tendsto (fun r : ℝ => -(C / 2) * ((a + Real.sqrt r) ^ 4)⁻¹) atTop (nhds 0) := by
    have h1 : Tendsto (fun r : ℝ => a + Real.sqrt r) atTop atTop :=
      tendsto_atTop_add_const_left atTop a Real.tendsto_sqrt_atTop
    have h2 : Tendsto (fun r : ℝ => ((a + Real.sqrt r) ^ 4)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num)).comp h1)
    simpa using h2.const_mul (-(C / 2))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim]
  ring

end Internal

/-- `HeatKernelBounds` implies `LerayKernelBound`: there is `C` such that for all `i`, `j`, `k`,
`τ > 0` and `x`, `|lerayKernel i j k τ x| ≤ C/(‖x‖ + √τ)⁴`. -/
theorem lerayKernelBound_of_heatKernelBounds : HeatKernelBounds → LerayKernelBound := by
  rintro ⟨C, hC⟩
  have hC0 : 0 ≤ C := by
    have h := (hC 1 one_pos 0).2.2 0 0 0
    simp only [norm_zero, Real.sqrt_one, zero_add, one_pow, div_one] at h
    exact (abs_nonneg _).trans h
  refine ⟨2 * C, fun i j k τ x hτ => ?_⟩
  have hsτ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hpos : 0 < ‖x‖ + Real.sqrt τ := by linarith [norm_nonneg x]
  have hfirst : |(if i = j then -(x k / (2 * τ)) * heatKernel τ x else 0)| ≤
      C / (‖x‖ + Real.sqrt τ) ^ 4 := by
    split_ifs
    · rw [neg_mul, abs_neg]
      exact (hC τ hτ x).2.1 k
    · rw [abs_zero]
      positivity
  obtain ⟨hint, hval⟩ :=
    Internal.integral_Ioi_inv_pow_add_sqrt ‖x‖ C τ (norm_nonneg x) hτ hC0
  have hsecond : |∫ ρ in Ioi τ, heatKernelThird i j k ρ x| ≤ C / 2 / (‖x‖ + Real.sqrt τ) ^ 4 := by
    rw [← Real.norm_eq_abs, ← hval]
    refine norm_integral_le_of_norm_le hint (ae_restrict_of_forall_mem measurableSet_Ioi ?_)
    intro ρ hρ
    have hρ0 : 0 < ρ := lt_trans hτ hρ
    have hsρ : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ0
    have hq : 0 < ‖x‖ + Real.sqrt ρ := by linarith [norm_nonneg x]
    rw [Real.norm_eq_abs]
    refine ((hC ρ hρ0 x).2.2 i j k).trans (div_le_div_of_nonneg_left hC0 (by positivity) ?_)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg x]) (by positivity)
  have hhalf : 0 ≤ C / 2 / (‖x‖ + Real.sqrt τ) ^ 4 := by positivity
  have hsplit : 2 * C / (‖x‖ + Real.sqrt τ) ^ 4 =
      C / (‖x‖ + Real.sqrt τ) ^ 4 + C / 2 / (‖x‖ + Real.sqrt τ) ^ 4 +
        C / 2 / (‖x‖ + Real.sqrt τ) ^ 4 := by ring
  unfold lerayKernel
  rw [hsplit]
  linarith [abs_add_le (if i = j then -(x k / (2 * τ)) * heatKernel τ x else 0)
    (∫ ρ in Ioi τ, heatKernelThird i j k ρ x)]

end Breakdown.FarField
