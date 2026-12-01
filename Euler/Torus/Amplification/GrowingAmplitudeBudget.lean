/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/GrowingAmplitudeBudget.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.GrowingAmplitudeNorm
public import Euler.Torus.Amplification.ReferenceRatio

/-!
# The error budget for the growing amplitude: (2.9) from the bound on the error matrix

The estimate `|log(|a|/v_g)| ≤ ε` for the growing amplitude has two error terms: the integrated
error matrix, and a correction from the components of the amplitude along `E₁` and `E₃`.
`TorusEuler.ReferenceAmplitude.log_growing_physical_norm_of_raw_matrix` proves the estimate when the
error matrix has norm at most `C T^p δ` and `64 C T^(p+3) δ + 40 T⁴ δ ≤ ε`.
`TorusEuler.ReferenceAmplitude.growing_budget_of_polynomial_smallness` gets this budget from
`C₀ T^C₀ δ ≤ ε` once `C₀` is at least `p + 3`, `4` and `64C + 40`.
`Euler.Torus.Amplification.PhysicalGrowthPropagator` uses both, and
`Euler.Torus.Amplification.Couplings` the budget lemma.

## Motivation

Lemma 2.5 of the paper (Section 2.2) asserts (2.9): the amplitude of the wave started in the
growing direction stays within a factor `exp(±ε)` of the amplitude `v_g = exp ∫ Y` of the
reference solution, on the whole window. The proof has two error terms, the integrated error
matrix of Lemma 2.3 and a correction from the components of the amplitude along `E₁` and `E₃`.
Is the smallness (2.5) enough to absorb both, and with which constants? This module does that
bookkeeping. The estimate (2.9) transfers the gain of the reference solution to every later
wave in the proof of Theorem 1.1.

## The idea

Let `η = C T^p δ` bound the error matrix. The coordinates `h = V/v_g`, `l = (U - YV)/(s v_g)`
relative to the reference solution are a change of variables that depends on time, and it
multiplies the norm of the error matrix by at most `(1 + |Y|)²/s`. On the window `|Y| ≤ 1` and
`1/s ≤ T²`, so this weight is at most `4T²`, and the integral `D` of the weighted bound over the
window is at most `4T³η`. In these coordinates the reference system has a propagator of norm at
most two. So the state `(h, l)`, which starts at `(1, 0)`, moves by at most `4 e^(2D) D ≤ 8D`
when `D ≤ 1/4`. The norm estimate of the growing amplitude then gives
`|log(|a|/v_g)| ≤ 16D + 20T⁴/S²`. With `1/S² ≤ 1/S ≤ 2δ` this is at most
`64 C T^(p+3) δ + 40 T⁴ δ`: a constant times a power of `T` times `δ`. The condition
`C₀ T^C₀ δ ≤ ε` of (2.5) bounds it by `ε` as soon as `C₀` is at least `p + 3`, `4` and
`64C + 40`.

## Main results

* **lemma** `TorusEuler.ReferenceAmplitude.growing_budget_of_polynomial_smallness`: for `T ≥ 2`,
  `C ≥ 0`, `δ ≥ 0` and a natural number `C₀` with `p + 3 ≤ C₀`, `4 ≤ C₀` and `64C + 40 ≤ C₀`,
  the inequality `C₀ T^C₀ δ ≤ ε` implies `64 C T^(p+3) δ + 40 T⁴ δ ≤ ε`.
* **lemma** `TorusEuler.ReferenceAmplitude.integrated_growing_error_le`: for `0 ≤ ε ≤ 1`, `T ≥ 2`,
  `0 ≤ t ≤ T`, `η ≥ 0` and every function `Y` that is continuous on `[0, T]` with `|Y| ≤ 1`
  there: `0 ≤ ∫₀ᵗ ((1 + |Y|)²/s) η ≤ 4T³η`.
* **family** `TorusEuler.ReferenceAmplitude.log_growing_physical_norm_of_raw_matrix`: let
  `0 < ε ≤ 1`, `T ≥ 2`, `S ≥ 1`, `1/S ≤ 2δ` and `64 C T^(p+3) δ + 40 T⁴ δ ≤ ε`. Let `Y` solve the
  Riccati equation (2.7) on `[0, T]` with `Y(0) = 1` and `|Y| ≤ 1`. Let `(k, a)` be a pair whose
  scaled amplitudes `(U, V)` start at `(1, 1)` and solve on `[0, T]` the reference system (2.6)
  plus `R(τ)(U, V)`, with `R` continuous and `‖R(τ)‖ ≤ C T^p δ`. If at a time `t` of `[0, T]`
  the frame is orthonormal, `a` is perpendicular to `k`, `|X| ≤ T²`, `|Q| ≤ T` and `Z ≥ 1/2`,
  then `|log(|a(t)|/v_g(t))| ≤ ε`.

## Relations

The comparison of the state with `(1, 0)` is
`TorusEuler.ReferenceAmplitude.normalized_close_to_growing_of_raw_matrix`
(`Euler.Torus.Amplification.ReferenceAmplitude`), and the norm estimate is
`TorusEuler.ReferenceAmplitude.log_growing_physical_norm_le`
(`Euler.Torus.Amplification.GrowingAmplitudeNorm`). The bound `1/s ≤ T²` is
`TorusEuler.ReferenceRiccati.inv_sq_window_le_s` (`Euler.Torus.Amplification.ReferenceRatio`).

`TorusEuler.MovingWaveVector.AmplificationWindow.exists_growingWave_log_and_coupling_comparison`
(`Euler.Torus.Amplification.Couplings`) uses the first two lemmas for the growing wave of a
window. `TorusEuler.MovingWaveVector.AmplificationWindow.exists_growth_bound_threshold`
(`Euler.Torus.Amplification.PhysicalGrowthPropagator`) uses all three, the third for a growing
wave that was rescaled by a constant. In the same module,
`TorusEuler.ReferenceAmplitude.integrated_growing_error_Icc_le` extends the second lemma to an
interval that does not start at zero.

## What stays open

The equations for `(U, V)`, the bound on `R`, the bounds on the wave vector and the properties
of `Y` are hypotheses here. On a window they are
`TorusEuler.MovingWaveVector.AmplificationWindow.raw_amplitude_equations`,
`TorusEuler.MovingWaveVector.AmplificationWindow.matrixError_polynomial_bound`,
`TorusEuler.MovingWaveVector.AmplificationWindow.wave_geometry`,
`TorusEuler.ReferenceRiccati.riccati_exists_Ici` and
`TorusEuler.ReferenceRiccati.riccati_abs_le_one`. The statement is about the length of the
amplitude only; the couplings of the new frame are treated in
`Euler.Torus.Amplification.GrowingCouplingComparison`.
-/

@[expose] public section

open Set MeasureTheory
open scoped InnerProductSpace

namespace TorusEuler.ReferenceAmplitude

open ReferenceComparison ReferencePropagator MovingWaveVector MovingAmplitude
open ReferenceRiccati (s s_pos rhs damping driving hasDerivAt_s inv_sq_window_le_s referenceV)

/-- The exponent and coefficient in (2.5) can absorb the matrix error and
geometric correction budgets for the logarithmic amplitude estimate.

Let `T ≥ 2`, `C ≥ 0`, `δ ≥ 0`, and let `C₀` be a natural number with `p + 3 ≤ C₀`, `4 ≤ C₀` and
`64 C + 40 ≤ C₀`. Then `C₀ T^C₀ δ ≤ ε` implies `64 C T^(p+3) δ + 40 T⁴ δ ≤ ε`. The left side is the
total error of the estimate (2.9) when the error matrix is at most `C T^p δ`. The window theorems
`AmplificationWindow.exists_growingWave_log_and_coupling_comparison` and
`AmplificationWindow.exists_growth_bound_threshold` use it to choose their thresholds. The proof
raises both powers of `T` to `T^C₀`. -/
theorem growing_budget_of_polynomial_smallness {C T δ ε : ℝ} {p C₀ : ℕ}
    (hT : 2 ≤ T) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hp : p + 3 ≤ C₀) (hfour : 4 ≤ C₀) (hC₀ : 64 * C + 40 ≤ C₀)
    (hsmall : (C₀ : ℝ) * T ^ C₀ * δ ≤ ε) :
    64 * C * T ^ (p + 3) * δ + 40 * T ^ 4 * δ ≤ ε := by
  have hT₁ : 1 ≤ T := by linarith
  calc
    _ ≤ 64 * C * T ^ C₀ * δ + 40 * T ^ C₀ * δ := by
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ hδ) (mul_le_mul_of_nonneg_right ?_ hδ)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT₁ hp) (by positivity)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT₁ hfour) (by norm_num)
    _ = (64 * C + 40) * T ^ C₀ * δ := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₀ (pow_nonneg (by linarith) _)) hδ).trans hsmall

/-- The normalized matrix weight costs at most `4 * T ^ 3` after integration on a
window of length `T`, for a uniform raw error bound `η`.

Let `0 ≤ ε ≤ 1`, `T ≥ 2`, `0 ≤ t ≤ T`, `η ≥ 0`, and let `Y` be continuous on `[0, T]` with
`|Y| ≤ 1` there. Then the integral `D = ∫₀ᵗ ((1 + |Y|)²/s) η` satisfies `0 ≤ D ≤ 4 T³ η`. The
factor `(1 + |Y|)²/s` is the cost of passing to the coordinates `(h, l)` of (2.8), and `D` is
the exponent in the comparison with the reference solution. The proof bounds the factor by
`4 T²`, since `1/s ≤ T²` on the window. -/
theorem integrated_growing_error_le {ε T t η : ℝ} {Y : ℝ → ℝ}
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hT : 2 ≤ T) (ht : t ∈ Icc 0 T) (hη : 0 ≤ η)
    (hYc : ContinuousOn Y (Icc 0 T)) (hYb : ∀ r ∈ Icc 0 T, |Y r| ≤ 1) :
    let D := ∫ r in 0..t, ((1 + |Y r|) ^ 2 / s ε r) * η
    0 ≤ D ∧ D ≤ 4 * T ^ 3 * η := by
  let w (r : ℝ) := ((1 + |Y r|) ^ 2 / s ε r) * η
  change 0 ≤ (∫ r in 0..t, w r) ∧ (∫ r in 0..t, w r) ≤ 4 * T ^ 3 * η
  have hTc : 0 < T := by linarith
  have hw₀ (r : ℝ) : 0 ≤ w r := mul_nonneg (div_nonneg (sq_nonneg _) (s_pos ε r).le) hη
  have hs : Continuous (s ε) :=
    continuous_iff_continuousAt.2 (fun r => (hasDerivAt_s ε r).continuousAt)
  have hwc : ContinuousOn w (Icc 0 T) :=
    ((((continuousOn_const.add hYc.abs).pow 2).div hs.continuousOn
      (fun r _ => (s_pos ε r).ne')).mul continuousOn_const)
  have hw (r : ℝ) (hr : r ∈ Icc 0 t) : w r ≤ 4 * T ^ 2 * η := by
    have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
    have hsq : (1 + |Y r|) ^ 2 ≤ 4 := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |Y r|) (by linarith [hYb r hrT] :
        1 + |Y r| ≤ 2) 2
      norm_num at h
      exact h
    have hinv : (s ε r)⁻¹ ≤ T ^ 2 := by
      simpa only [inv_inv] using inv_anti₀ (by positivity : 0 < (T ^ 2)⁻¹)
        (inv_sq_window_le_s hε hε₁ hT hrT)
    unfold w
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hsq hinv (inv_nonneg.mpr (s_pos ε r).le) (by norm_num)) hη
  refine ⟨intervalIntegral.integral_nonneg_of_forall ht.1 hw₀, ?_⟩
  calc
    _ ≤ ∫ r in 0..t, 4 * T ^ 2 * η := intervalIntegral.integral_mono_on ht.1
      ((hwc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      intervalIntegrable_const hw
    _ = t * (4 * T ^ 2 * η) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ T * (4 * T ^ 2 * η) :=
      mul_le_mul_of_nonneg_right ht.2 (by positivity)
    _ = _ := by ring

/-- A uniform polynomial bound on the raw matrix error and the wave-vector
window imply (2.9) under the displayed error budget.

Let `0 < ε ≤ 1`, `T ≥ 2`, `S ≥ 1`, `1/S ≤ 2 δ`, `C ≥ 0`, `δ ≥ 0`, and let the budget
`64 C T^(p+3) δ + 40 T⁴ δ ≤ ε` hold. Let `Y` solve the Riccati equation (2.7) on `[0, T]` with
`Y(0) = 1` and `|Y| ≤ 1`. Let `(k, a)` be a pair whose scaled amplitudes `U`, `V` in the frame
`e` start at `(1, 1)` and solve on `[0, T]` the reference system (2.6) with the extra term
`R (U, V)`, where `R` is continuous and `‖R‖ ≤ C T^p δ`. If at a time `t` of `[0, T]` the frame
is orthonormal, `a` is perpendicular to `k`, `|X| ≤ T²`, `|Q| ≤ T` and `Z ≥ 1/2`, then
`|log (|a(t)| / v_g(t))| ≤ ε`, where `v_g = referenceV Y`.

This is (2.9) for any pair with these properties.
`AmplificationWindow.exists_growth_bound_threshold` applies it to the growing wave of a window
divided by its scaling constant. The proof bounds the distance of the state `(h, l)` from
`(1, 0)` by `32 C T^(p+3) δ`
(`normalized_close_to_growing_of_raw_matrix` with `integrated_growing_error_le`) and inserts it
into `log_growing_physical_norm_le`. -/
theorem log_growing_physical_norm_of_raw_matrix {e : ℝ → Fin 3 → Space} {k a : ℝ → Space}
    {Y : ℝ → ℝ} {R : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {ε T t scale S C δ : ℝ} {p : ℕ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hT : 2 ≤ T) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hsmall : 64 * C * T ^ (p + 3) * δ + 40 * T ^ 4 * δ ≤ ε)
    (hS : 1 ≤ S) (hSinv : S⁻¹ ≤ 2 * δ) (hscale : scale ≠ 0)
    (hY₀ : Y 0 = 1) (hYb : ∀ r ∈ Icc 0 T, |Y r| ≤ 1)
    (hY : ∀ r ∈ Icc 0 T, HasDerivWithinAt Y (rhs ε r (Y r)) (Icc 0 T) r)
    (hR : ContinuousOn R (Icc 0 T)) (hRη : ∀ r ∈ Icc 0 T, ‖R r‖ ≤ C * T ^ p * δ)
    (hU₀ : U e a S 0 = 1) (hV₀ : V e a 0 = 1)
    (hU : ∀ r ∈ Icc 0 T, HasDerivWithinAt (U e a S)
      (-damping ε r * U e a S r + driving ε r * V e a r + (R r (U e a S r, V e a r)).1) (Icc 0 T) r)
    (hV : ∀ r ∈ Icc 0 T, HasDerivWithinAt (V e a)
      (U e a S r + (R r (U e a S r, V e a r)).2) (Icc 0 T) r)
    (ht : t ∈ Icc 0 T) (he : Orthonormal ℝ (e t)) (hperp : ⟪k t, a t⟫_ℝ = 0)
    (hX : |X e k scale t| ≤ T ^ 2) (hQ : |Q e k scale S t| ≤ T)
    (hZ : 1 / 2 ≤ Z e k scale t) :
    |Real.log (‖a t‖ / referenceV Y t)| ≤ ε := by
  let η := C * T ^ p * δ
  let D := ∫ r in 0..t, ((1 + |Y r|) ^ 2 / s ε r) * η
  have hT₁ : 1 ≤ T := by linarith
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hgeom₀ : 0 ≤ 40 * T ^ 4 * δ := by positivity
  -- the integrated error `D` in the coordinates `(h, l)` is at most `4 C T^(p+3) δ ≤ 1/4`
  obtain ⟨hD₀, hbudgetRaw⟩ :=
    integrated_growing_error_le hε.le hε₁ hT ht hη (HasDerivWithinAt.continuousOn hY) hYb
  have hbudget : D ≤ 4 * C * T ^ (p + 3) * δ := by
    convert hbudgetRaw using 1
    rw [pow_add]
    unfold η
    ring
  change 0 ≤ D at hD₀
  have hD : D ≤ 1 / 4 := by
    nlinarith only [hbudget, hsmall, hgeom₀, hε₁]
  have hexp : Real.exp (2 * D) ≤ 2 := by
    have h := Real.abs_exp_sub_one_le (x := 2 * D)
      (by rw [abs_of_nonneg (by positivity)]; linarith)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * D)] at h
    linarith [(abs_le.mp h).2]
  -- so the state `(h, l)` stays within `d = 32 C T^(p+3) δ` of its reference value `(1, 0)`
  let d := 32 * C * T ^ (p + 3) * δ
  have hd : d ≤ 1 / 2 := by dsimp [d]; nlinarith only [hsmall, hgeom₀, hε₁]
  have hstate := normalized_close_to_growing_of_raw_matrix hε hY₀ hU₀ hV₀ hY hR
    (hη := continuousOn_const) hRη hU hV ht
  change ‖normalizedState ε Y (U e a S) (V e a) t - (1, 0)‖ ≤
    4 * Real.exp (2 * D) * D at hstate
  have hclose : ‖normalizedState ε Y (U e a S) (V e a) t - (1, 0)‖ ≤ d := by
    calc
      _ ≤ 4 * Real.exp (2 * D) * D := hstate
      _ ≤ 8 * D := by nlinarith [mul_nonneg hD₀ (sub_nonneg.mpr hexp)]
      _ ≤ d := by dsimp [d]; nlinarith only [hbudget]
  -- the norm estimate, with `1/S² ≤ 2 δ` for the correction from the other components
  have hS₀ : 0 < S := by linarith
  have hinv : (S ^ 2)⁻¹ ≤ 2 * δ := by
    rw [← inv_pow]
    have hS₁ : S⁻¹ ≤ 1 := by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1) hS
    exact (by nlinarith [mul_nonneg (inv_nonneg.mpr hS₀.le) (sub_nonneg.mpr hS₁)] :
      S⁻¹ ^ 2 ≤ S⁻¹).trans hSinv
  calc
    _ ≤ 2 * d + 20 * T ^ 4 * (S ^ 2)⁻¹ :=
      log_growing_physical_norm_le he hscale hS₀ hperp hT₁ hX hQ hZ (hYb t ht) hd hclose
    _ ≤ 2 * d + 20 * T ^ 4 * (2 * δ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hinv (by positivity))
    _ = 64 * C * T ^ (p + 3) * δ + 40 * T ^ 4 * δ := by unfold d; ring
    _ ≤ ε := hsmall

end TorusEuler.ReferenceAmplitude
