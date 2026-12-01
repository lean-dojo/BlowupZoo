/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/ReferenceRatio.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.ReferenceCouplings
public import Euler.Torus.Amplification.ReferenceLateBounds

/-!
# The couplings of the new frame: reference values and transfer to the wave

The new couplings `ν₊/ν`, `η₊/ν` have reference values `N_ν s`, `N_η s`, bounded here before and
after `τ = √2/ε`. `TorusEuler.ReferenceRiccati.actual_couplings_of_polynomial_error` transfers the
bounds, for small `δ`, to functions `ν`, `η` within `C T^p δ` of these values: `ν ≥ ε/2` on
`[0, T]`, and `|ν - 1| ≤ ε`, `|(η/ν)/s - 1| ≤ 1/2` for `t ≥ √2/ε`. It assumes `C₀ ε ≤ 1`,
`C₀ T^C₀ δ ≤ ε` with `C₀ ≥ max(16, p+2, 8C)`, and the form of `Y` with `0 ≤ e ≤ ε/8`.
`Euler.Torus.Amplification.GrowingCouplingComparison` applies it.

## Motivation

When can the new wave serve as the shear for the wave after it? In the frame of the new wave the
older gradient must again have a positive first coupling `ν₊`, close to `ν`, and a ratio
`η₊/ν₊` that passes through a prescribed small value. This module carries the last part of the
proof of Lemma 2.5 of the paper (Section 2.2): the reference values `N_ν s` and `N_η s` of
`ν₊/ν` and `η₊/ν`, their bounds before and after `τ = √2/ε`, and the transfer of these bounds to
the couplings of the wave. The results are the lower bound `ν₊ ≥ εν/2` on the whole window and
the two estimates (2.10) for `τ ≥ √2/ε`.

## The idea

After the cancellation of `Euler.Torus.Amplification.ReferenceCouplings`,
`N_η = 1 + 4e + 2e² + εxs²` and `N_ν = x - ε + 2εs² + 2ετs(1 + e)`. For `τ ≥ √2/ε` one has
`x ≥ 1/ε`, hence `s ≤ 1/x ≤ ε`, `1 - ε² ≤ xs ≤ 1` and `ετs ≤ 2ε`. With `0 ≤ e ≤ ε/8` this gives
`|N_ν s - 1| ≤ 7ε²` and `|N_η - 1| ≤ 2ε`: the first coupling returns to `ν`, and the ratio of
the couplings follows `s`, the cosine of the turning angle. For `τ ≤ √2/ε` the Riccati solution
is positive, so `N_ν ≥ x + ε`, and `(x + ε)² ≥ ε²(1 + x²)` gives `N_ν s ≥ ε`.

For the wave, suppose that `ν₊/ν` and `η₊/ν` differ from the reference values by at most
`ε/(8T²)`. Then `ν₊/ν ≥ ε/2` everywhere and `|ν₊/ν - 1| ≤ ε` late. For the ratio one divides by
`s`, which is at least `1/T²` on the window, so that the error is at most `ε/8` relative to `s`.
The smallness condition (2.5) pays for the factor `T²`: an error `C T^p δ` is at most `ε/(8T²)`
once `C₀ ≥ 8C` and `C₀ ≥ p + 2`.

## Main results

* **definition** `TorusEuler.ReferenceRiccati.referenceNu` and
  `TorusEuler.ReferenceRiccati.referenceEta`: the reference values `N_ν s` and `N_η s` of the two
  couplings of the new frame, divided by `ν`.
* **lemma** `TorusEuler.ReferenceRiccati.referenceNu_early_lower`: for `0 < ε ≤ 1`,
  `0 ≤ τ ≤ √2/ε` and `Y = s(1 + e) - ετxs²/2` with `e(τ) ≥ 0`, `N_ν s ≥ ε`.
* **lemma** `TorusEuler.ReferenceRiccati.reference_couplings_late_bound`: for `0 < ε ≤ 1`,
  `τ ≥ √2/ε` and `Y` of that form with `0 ≤ e(τ) ≤ ε/8`, `|N_ν s - 1| ≤ 7ε²` and
  `|N_η - 1| ≤ 2ε`.
* **lemma** `TorusEuler.ReferenceRiccati.actual_couplings_of_reference_error`: let
  `0 < ε ≤ 1/16`, `T ≥ 2`, `Y` of that form with `0 ≤ e ≤ ε/8` on `[0, ∞)`, and let `ν`, `η` be
  functions on `[0, T]` within `ε/(8T²)` of the two reference values. Then `ν ≥ ε/2` on
  `[0, T]`, and `|ν - 1| ≤ ε` and `|(η/ν)/s - 1| ≤ 1/2` for `t ≥ √2/ε`.
* **lemma** `TorusEuler.ReferenceRiccati.actual_couplings_of_polynomial_error`: the same
  conclusions when the two errors are at most `C T^p δ`, `ε > 0`, `T ≥ 2`, `δ ≥ 0`, and the
  natural number `C₀` satisfies `C₀ ≥ 16`, `C₀ ≥ p + 2`, `C₀ ≥ 8C`, `C₀ ε ≤ 1` and
  `C₀ T^C₀ δ ≤ ε`.
* **lemma** `TorusEuler.ReferenceRiccati.inv_sq_window_le_s`: for `0 ≤ ε ≤ 1`, `T ≥ 2` and `τ`
  in `[0, T]`, `s(τ) ≥ 1/T²`.

## Relations

The two forms of the numerators are `TorusEuler.referenceCouplingNumerators`
(`Euler.Torus.Amplification.ReferenceCouplings`). The sign of the Riccati solution before `τ = 2/ε`
is `TorusEuler.ReferenceRiccati.referenceY_pos`, and the elementary bounds for `x` and `s` are in
`Euler.Torus.Amplification.ReferenceRiccati` and `Euler.Torus.Amplification.ReferenceLateBounds`.
`TorusEuler.ReferenceRiccati.actual_couplings_of_polynomial_error` is
`TorusEuler.ReferenceRiccati.actual_couplings_of_reference_error` with the error bound of
`TorusEuler.ReferenceRiccati.coupling_error_of_polynomial_smallness`.

`Euler.Torus.Amplification.GrowingCouplingComparison` proves that the normalized couplings of the
growing wave are within a polynomial error of `TorusEuler.ReferenceRiccati.referenceNu` and
`TorusEuler.ReferenceRiccati.referenceEta`
(`TorusEuler.GrowingCoupling.normalized_couplings_sub_reference_le`) and applies
`TorusEuler.ReferenceRiccati.actual_couplings_of_polynomial_error`
(`TorusEuler.GrowingCoupling.coupling_conclusions_of_polynomial_budget`).
`Euler.Torus.Amplification.Couplings` states the result for the wave of a window, and
`Euler.Torus.Amplification.Crossing` finds the crossing from the two-sided bound for the ratio.
`Euler.Torus.Amplification.GrowingAmplitudeBudget` uses
`TorusEuler.ReferenceRiccati.inv_sq_window_le_s`.

## What stays open

The functions `ν` and `η` are arbitrary functions within the stated distance of the reference
values. That the couplings of the wave are such functions is proved in
`Euler.Torus.Amplification.GrowingCouplingComparison`. The form of `Y` and the bounds for `e`
are those of Lemma 2.4 and are hypotheses here. The constants `7`, `2` and `1/16` are not
optimized.
-/

@[expose] public section

open Set

namespace TorusEuler.ReferenceRiccati

noncomputable section

/-- The reference value of the first coupling divided by the parent coupling: the number
`N_ν s` with `N_ν = x + ε + 2 ε τ Y`, which is the value of `ν₊/ν` in the reference calculation
of the proof of Lemma 2.5. The first coupling of the wave is compared with it. -/
def referenceNu (ε τ : ℝ) (Y : ℝ → ℝ) : ℝ :=
  (x ε τ + ε + 2 * ε * τ * Y τ) * s ε τ

/-- The reference value of the second coupling divided by the parent coupling: the number
`N_η s` with `N_η = -1 + ε x + 2 (1 + x²) Y² + 2 ε τ x Y`, which is the value of `η₊/ν` in the
reference calculation of the proof of Lemma 2.5. -/
def referenceEta (ε τ : ℝ) (Y : ℝ → ℝ) : ℝ :=
  (-1 + ε * x ε τ + 2 * (1 + x ε τ ^ 2) * (Y τ) ^ 2
    + 2 * ε * τ * x ε τ * Y τ) * s ε τ

private theorem reference_coupling_forms {ε τ : ℝ} {Y e : ℝ → ℝ}
    (hform : Y = referenceY ε e) :
    referenceNu ε τ Y =
      (x ε τ - ε + 2 * ε * s ε τ ^ 2 + 2 * ε * τ * s ε τ * (1 + e τ)) * s ε τ ∧
    referenceEta ε τ Y / s ε τ =
      1 + 4 * e τ + 2 * (e τ) ^ 2 + ε * x ε τ * s ε τ ^ 2 := by
  have hY : Y τ = s ε τ * (1 + e τ) - ε * τ * x ε τ * s ε τ ^ 2 / 2 := by
    rw [hform, referenceY, damping]
    ring
  obtain ⟨hν, hη⟩ := referenceCouplingNumerators ε τ (x ε τ) (s ε τ) (e τ) (Y τ)
    rfl (by linear_combination s_sq_mul ε τ) hY
  constructor
  · exact congrArg (fun v => v * s ε τ) hν
  · unfold referenceEta
    rw [mul_div_cancel_right₀ _ (s_pos ε τ).ne', hη]

/-- The early reference coupling is at least epsilon throughout the range used in Lemma 2.5:
for `0 < ε ≤ 1`, `0 ≤ τ ≤ √2/ε` and `Y = s (1 + e) - ε τ x s² / 2` with `e τ ≥ 0`, the reference
value `N_ν s` of `ν₊/ν` is at least `ε`. With the late bound this keeps the first coupling of
the new frame positive on the whole window, which is the second condition of (5.5). The proof
uses `Y > 0` for `ε τ ≤ 2`, so that `N_ν ≥ x + ε`, and `(x + ε)² ≥ ε² (1 + x²)`. -/
theorem referenceNu_early_lower {ε τ : ℝ} {Y e : ℝ → ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hτ₀ : 0 ≤ τ) (hτ : τ ≤ Real.sqrt 2 / ε)
    (hform : Y = referenceY ε e) (he : 0 ≤ e τ) :
    ε ≤ referenceNu ε τ Y := by
  have hxs := x_nonneg hε.le τ
  have hs := s_pos ε τ
  have hτ₂ : ε * τ ≤ 2 := by
    have h := (le_div_iff₀ hε).mp hτ
    have hsqrt : Real.sqrt 2 ≤ 2 := by
      apply (Real.sqrt_le_left (by norm_num)).mpr
      norm_num
    rw [mul_comm] at h
    exact h.trans hsqrt
  have hY : 0 < Y τ := by
    rw [hform]
    exact referenceY_pos hε.le hτ₂ he
  have hpoly : ε ^ 2 * (1 + x ε τ ^ 2) ≤ (x ε τ + ε) ^ 2 := by
    have hεsq : ε ^ 2 ≤ 1 := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hεsq) (sq_nonneg (x ε τ)), mul_nonneg hxs hε.le]
  have hsq : ε ^ 2 ≤ ((x ε τ + ε) * s ε τ) ^ 2 := by
    calc
      _ = s ε τ ^ 2 * (ε ^ 2 * (1 + x ε τ ^ 2)) := by
        linear_combination -(ε ^ 2) * s_sq_mul ε τ
      _ ≤ s ε τ ^ 2 * (x ε τ + ε) ^ 2 := mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ (x ε τ + ε) * s ε τ :=
      (sq_le_sq₀ hε.le (mul_nonneg (add_nonneg hxs hε.le) hs.le)).mp hsq
    _ ≤ referenceNu ε τ Y := by
      unfold referenceNu
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hs.le

private theorem late_clock_bounds {ε τ : ℝ} (hε : 0 < ε)
    (hτ : Real.sqrt 2 / ε ≤ τ) : 0 < τ ∧ 1 / ε ≤ x ε τ ∧ 1 ≤ ε * τ := by
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
    exact Real.one_le_sqrt.mpr (by norm_num)
  have ht₀ : 0 < τ := (by positivity : 0 < Real.sqrt 2 / ε).trans_le hτ
  have ht : Real.sqrt 2 ≤ ε * τ := by rw [mul_comm]; exact (div_le_iff₀ hε).mp hτ
  refine ⟨ht₀, ?_, hsqrt.trans ht⟩
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg 2) ht 2
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  rw [div_le_iff₀ hε, x]
  nlinarith

/-- Explicit versions of the two late reference coupling estimates in Lemma 2.5: for
`0 < ε ≤ 1`, `τ ≥ √2/ε` and `Y = s (1 + e) - ε τ x s² / 2` with `0 ≤ e τ ≤ ε/8`, the reference
values satisfy `|N_ν s - 1| ≤ 7 ε²` and `|N_η - 1| ≤ 2 ε`. These are `N_ν s = 1 + O(ε²)` and
`N_η = 1 + O(ε)` of the paper: late in the window the first coupling of the new frame is close
to `ν` and the ratio of the couplings is close to `s`. The proof inserts the two forms of
`referenceCouplingNumerators` and uses `x ≥ 1/ε`, hence `s ≤ ε`, `1 - ε² ≤ x s ≤ 1` and
`ε τ s ≤ 2 ε`. -/
theorem reference_couplings_late_bound {ε τ : ℝ} {Y e : ℝ → ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hτ : Real.sqrt 2 / ε ≤ τ)
    (hform : Y = referenceY ε e) (he : e τ ∈ Icc 0 (ε / 8)) :
    |referenceNu ε τ Y - 1| ≤ 7 * ε ^ 2 ∧
      |referenceEta ε τ Y / s ε τ - 1| ≤ 2 * ε := by
  -- late in the window `x ≥ 1/ε`, hence `s ≤ ε`, `1 - ε² ≤ x s ≤ 1` and `ε τ s ≤ 2 ε`
  obtain ⟨ht₀, hxlow, ht₁⟩ := late_clock_bounds hε hτ
  have hx₀ : 0 < x ε τ := (by positivity : 0 < 1 / ε).trans_le hxlow
  have hs := s_pos ε τ
  have hscale : s ε τ ≤ ε := by
    apply (s_le_inv_x hx₀).trans
    simpa only [one_div, inv_inv] using inv_anti₀ (by positivity : 0 < 1 / ε) hxlow
  have hxs₀ : 0 ≤ x ε τ * s ε τ := mul_nonneg hx₀.le hs.le
  have hxs₁ : x ε τ * s ε τ ≤ 1 := (x_mul_s_lt_one ε τ).le
  have hxs_lower : 1 - ε ^ 2 ≤ x ε τ * s ε τ := by
    have hs_sq := pow_le_pow_left₀ hs.le hscale 2
    nlinarith [s_sq_mul ε τ, mul_nonneg hxs₀ (sub_nonneg.mpr hxs₁)]
  have ht_scale : ε * τ * s ε τ ≤ 2 * ε := by
    calc
      _ ≤ ε * τ * (x ε τ)⁻¹ :=
        mul_le_mul_of_nonneg_left (s_le_inv_x hx₀) (mul_pos hε ht₀).le
      _ = 2 / τ := by unfold x; field_simp
      _ ≤ _ := (div_le_iff₀ ht₀).mpr (by nlinarith)
  have hscale_sq := mul_le_mul_of_nonneg_left hscale hε.le
  have he₀ : 0 ≤ e τ := he.1
  have he₁ : e τ ≤ ε / 8 := he.2
  -- the two numerators in the forms in which the large terms have cancelled
  obtain ⟨hν, hη⟩ := reference_coupling_forms (τ := τ) hform
  constructor
  -- the first coupling: `N_ν s = x s - ε s + 2 ε s³ + 2 ε τ s² (1 + e)` is within `7 ε²` of one
  · rw [hν, abs_le]
    have hprod₀ : 0 ≤ ε * τ * s ε τ * (1 + e τ) * s ε τ := by positivity
    have hprod₁ : ε * τ * s ε τ * (1 + e τ) * s ε τ ≤ (2 * ε) * (9 / 8) * ε := by
      exact mul_le_mul (mul_le_mul ht_scale (by linarith) (by positivity) (by positivity))
        hscale hs.le (by positivity)
    have hcube : ε * s ε τ ^ 2 * s ε τ ≤ ε ^ 2 := by
      have hs₂ : s ε τ ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ hs.le (s_le_one ε τ) 2
      calc
        _ ≤ ε * 1 * s ε τ := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs₂ hε.le) hs.le
        _ ≤ _ := by nlinarith
    have hcube₀ : 0 ≤ ε * s ε τ ^ 2 * s ε τ := by positivity
    constructor <;> nlinarith
  -- the second coupling: `N_η = 1 + 4 e + 2 e² + ε x s²` is within `2 ε` of one
  · rw [hη, abs_le]
    have hforce : ε * x ε τ * s ε τ ^ 2 ≤ ε ^ 2 := by
      calc
        _ = (x ε τ * s ε τ) * (ε * s ε τ) := by ring
        _ ≤ _ := by simpa [pow_two] using
          (mul_le_mul hxs₁ hscale_sq (mul_nonneg hε.le hs.le) (by norm_num : (0 : ℝ) ≤ 1))
    have he2 := pow_le_pow_left₀ he₀ he₁ 2
    have hε2 : ε ^ 2 ≤ ε := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
    have hf₀ : 0 ≤ ε * x ε τ * s ε τ ^ 2 := by positivity
    constructor <;> nlinarith [sq_nonneg (e τ)]

private theorem ratio_error_bound {u v dU dV : ℝ} (hu : 0 < u)
    (hU : |u - 1| ≤ dU) (hV : |v - 1| ≤ dV) :
    |v / u - 1| ≤ (dV + dU) / u := by
  have heq : v / u - 1 = ((v - 1) - (u - 1)) / u := by field_simp; ring
  rw [heq, abs_div, abs_of_pos hu]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hV hU)) hu.le

private theorem seven_sq_le_eps {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1 / 16) :
    7 * ε ^ 2 ≤ 7 * ε / 16 := by
  nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]

/-- On a window of normalized length `T ≥ 2`, with `0 ≤ ε ≤ 1`, the factor `s` is at least
`1/T²` at every time of `[0, T]`. So a division by `s` costs at most the factor `T²`, which the
smallness condition (2.5) absorbs; in the paper this is `s⁻¹ ≤ T²`. The proof uses
`x ≤ T²/2`. -/
theorem inv_sq_window_le_s {ε T τ : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hT : 2 ≤ T) (hτ : τ ∈ Icc 0 T) : (T ^ 2)⁻¹ ≤ s ε τ := by
  have hT₀ : 0 ≤ T := by linarith
  have hx₀ : 0 ≤ x ε τ := x_nonneg hε τ
  have hx : x ε τ ≤ T ^ 2 / 2 := by
    have hτsq := pow_le_pow_left₀ hτ.1 hτ.2 2
    have hετsq := mul_le_mul_of_nonneg_right hε₁ (sq_nonneg τ)
    unfold x
    linarith
  have hsquare := pow_le_pow_left₀ hx₀ hx 2
  have hTsq : 4 ≤ T ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT 2
    norm_num at h
    exact h
  have hTfour := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hTsq 2
  unfold s
  apply inv_anti₀ (by positivity)
  apply (Real.sqrt_le_left (sq_nonneg T)).mpr
  nlinarith

/-- The finite-window smallness in (2.5) absorbs a polynomial comparison
constant and two additional powers of the window length. -/
theorem coupling_error_of_polynomial_smallness {C T δ ε : ℝ} {p C₀ : ℕ}
    (hT : 2 ≤ T) (hδ : 0 ≤ δ)
    (hp : p + 2 ≤ C₀) (hC₀ : 8 * C ≤ C₀)
    (hsmall : (C₀ : ℝ) * T ^ C₀ * δ ≤ ε) :
    C * T ^ p * δ ≤ ε / (8 * T ^ 2) := by
  have hT₁ : 1 ≤ T := by linarith
  apply (le_div_iff₀ (by positivity : 0 < 8 * T ^ 2)).mpr
  calc
    _ = (8 * C) * T ^ (p + 2) * δ := by rw [pow_add]; ring
    _ ≤ (C₀ : ℝ) * T ^ C₀ * δ := by
      apply mul_le_mul_of_nonneg_right _ hδ
      exact mul_le_mul hC₀ (pow_le_pow_right₀ hT₁ hp) (by positivity) (by positivity)
    _ ≤ ε := hsmall

/-- Perturbative transfer of the reference bounds to the actual normalized
couplings in (2.10), using the common quantitative error from Lemma 2.5. Precisely: let
`0 < ε ≤ 1/16`, `T ≥ 2`, `Y = s (1 + e) - ε τ x s² / 2` with `0 ≤ e ≤ ε/8` on `[0, ∞)`, and let
`ν` and `η` be functions that on `[0, T]` differ from the reference values `N_ν s` and `N_η s`
by at most `ε/(8 T²)`. Then `ν ≥ ε/2` on `[0, T]`, and for `t ≥ √2/ε` in `[0, T]`,
`|ν - 1| ≤ ε` and `|(η/ν)/s - 1| ≤ 1/2`. With `ν = ν₊/ν` and `η = η₊/ν` of the wave these are
the coupling statements of Lemma 2.5. The proof adds the error to the bounds for the reference
values; for the ratio it divides by `s ≥ 1/T²`. -/
theorem actual_couplings_of_reference_error {ε T : ℝ} {Y e ν η : ℝ → ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1 / 16) (hT : 2 ≤ T)
    (hform : Y = referenceY ε e) (he : MapsTo e (Ici 0) (Icc 0 (ε / 8)))
    (hνerr : ∀ t ∈ Icc 0 T, |ν t - referenceNu ε t Y| ≤ ε / (8 * T ^ 2))
    (hηerr : ∀ t ∈ Icc 0 T, |η t - referenceEta ε t Y| ≤ ε / (8 * T ^ 2)) :
    (∀ t ∈ Icc 0 T, ε / 2 ≤ ν t) ∧
      (∀ t ∈ Icc 0 T, Real.sqrt 2 / ε ≤ t →
        |ν t - 1| ≤ ε ∧ |(η t / ν t) / s ε t - 1| ≤ 1 / 2) := by
  have hT₁ : 1 ≤ T := by linarith
  have hTsq : 1 ≤ T ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hT₁ 2
  have herror : ε / (8 * T ^ 2) ≤ ε / 8 := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * T ^ 2)).mpr
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hTsq)]
  -- after `√2/ε`: the reference values are close to `1` and to `s`, and so are `ν` and `η`
  have hlate (t : ℝ) (ht : t ∈ Icc 0 T) (htlate : Real.sqrt 2 / ε ≤ t) :
      |ν t - 1| ≤ ε ∧ |(η t / ν t) / s ε t - 1| ≤ 1 / 2 := by
    obtain ⟨hν, hη⟩ := reference_couplings_late_bound hε (by linarith) htlate hform (he ht.1)
    have hν' : |ν t - 1| ≤ ε := by
      have hsum := (abs_sub_le (ν t) (referenceNu ε t Y) (1 : ℝ)).trans
        (add_le_add ((hνerr t ht).trans herror) hν)
      exact hsum.trans (by linarith [seven_sq_le_eps hε hε₁])
    have hscaled_err : |η t / s ε t - referenceEta ε t Y / s ε t| ≤ ε / 8 := by
      rw [← sub_div, abs_div, abs_of_pos (s_pos ε t), div_le_iff₀ (s_pos ε t)]
      calc
        _ ≤ ε / (8 * T ^ 2) := hηerr t ht
        _ = (ε / 8) * (T ^ 2)⁻¹ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (inv_sq_window_le_s hε.le (by linarith) hT ht) (by positivity)
    have hη' : |η t / s ε t - 1| ≤ 3 * ε := by
      exact ((abs_sub_le _ (referenceEta ε t Y / s ε t) _).trans
        (add_le_add hscaled_err hη)).trans (by linarith)
    have hνpos : 0 < ν t := by linarith [(abs_le.mp hν').1]
    refine ⟨hν', ?_⟩
    have heq : (η t / ν t) / s ε t = (η t / s ε t) / ν t := by ring
    rw [heq]
    calc
      _ ≤ (3 * ε + ε) / ν t := ratio_error_bound hνpos hν' hη'
      _ ≤ _ := (div_le_iff₀ hνpos).mpr (by linarith [(abs_le.mp hν').1])
  -- the lower bound: late from the estimate above, early from the lower bound for `N_ν s`
  refine ⟨?_, hlate⟩
  intro t ht
  rcases le_or_gt (Real.sqrt 2 / ε) t with htlate | htearly
  · linarith [(abs_le.mp (hlate t ht htlate).1).1]
  · have hν := referenceNu_early_lower hε (by linarith) ht.1 htearly.le hform (he ht.1).1
    have herr := (hνerr t ht).trans herror
    linarith [(abs_le.mp herr).1]

/-- The coupling conclusions of Lemma 2.5 from a supplied polynomial
comparison bound, with the smallness hypothesis of (2.5). Precisely: let `ε > 0`, `T ≥ 2`,
`δ ≥ 0`, and let the natural number `C₀` satisfy `C₀ ≥ 16`, `C₀ ≥ p + 2`, `C₀ ≥ 8 C`,
`C₀ ε ≤ 1` and `C₀ T^C₀ δ ≤ ε`. Let `Y = s (1 + e) - ε τ x s² / 2` with `0 ≤ e ≤ ε/8` on
`[0, ∞)`, and let `ν`, `η` differ on `[0, T]` from the reference values by at most `C T^p δ`.
Then `ν ≥ ε/2` on `[0, T]`, and `|ν - 1| ≤ ε` and `|(η/ν)/s - 1| ≤ 1/2` for `t ≥ √2/ε`. This is
the form that `Euler.Torus.Amplification.GrowingCouplingComparison` applies to the couplings of
the growing wave, and it gives (2.10). The proof bounds the error by `ε/(8 T²)` with
`coupling_error_of_polynomial_smallness` and applies `actual_couplings_of_reference_error`. -/
theorem actual_couplings_of_polynomial_error {C ε T δ : ℝ} {p C₀ : ℕ} {Y e ν η : ℝ → ℝ}
    (hε : 0 < ε) (hT : 2 ≤ T) (hδ : 0 ≤ δ)
    (hC₀ : (16 : ℝ) ≤ C₀) (hp : p + 2 ≤ C₀) (hC : 8 * C ≤ C₀)
    (hsmallε : (C₀ : ℝ) * ε ≤ 1) (hsmallδ : (C₀ : ℝ) * T ^ C₀ * δ ≤ ε)
    (hform : Y = referenceY ε e) (he : MapsTo e (Ici 0) (Icc 0 (ε / 8)))
    (hνerr : ∀ t ∈ Icc 0 T, |ν t - referenceNu ε t Y| ≤ C * T ^ p * δ)
    (hηerr : ∀ t ∈ Icc 0 T, |η t - referenceEta ε t Y| ≤ C * T ^ p * δ) :
    (∀ t ∈ Icc 0 T, ε / 2 ≤ ν t) ∧
      (∀ t ∈ Icc 0 T, Real.sqrt 2 / ε ≤ t →
        |ν t - 1| ≤ ε ∧ |(η t / ν t) / s ε t - 1| ≤ 1 / 2) := by
  have hε₁ : ε ≤ 1 / 16 := by
    nlinarith [mul_le_mul_of_nonneg_right hC₀ hε.le]
  have hbound := coupling_error_of_polynomial_smallness hT hδ hp hC hsmallδ
  exact actual_couplings_of_reference_error hε hε₁ hT hform he
    (fun t ht => (hνerr t ht).trans hbound) (fun t ht => (hηerr t ht).trans hbound)

end

end TorusEuler.ReferenceRiccati
