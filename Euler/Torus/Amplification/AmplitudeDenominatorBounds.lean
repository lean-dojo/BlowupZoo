/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/AmplitudeDenominatorBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.MovingAmplitudeCoefficients

/-!
# Reciprocals in the amplitude matrix: bounds and distance from the reference values

The amplitude matrix of a new wave contains the reciprocals `1/Z` and `1/m`, where `(X, Q, Z)` is
the scaled wave vector and `m = X² + Q²/S² + Z²`. For real numbers with `M ≥ 1`, `S ≥ 1`,
`|X|, |x|, |Q| ≤ M` and `|X - x| + |Z - 1| ≤ d ≤ 1/2`,
`TorusEuler.MovingAmplitude.amplitude_denominator_bounds` gives `1/Z ≤ 2`, `1/m ≤ 4`,
`|1/Z - 1| ≤ 2d` and `|1/m - 1/(1 + x²)| ≤ 4 (3Md + M²/S)`.
`Euler.Torus.Amplification.AmplitudePolynomialBounds` uses the version on a time window,
`TorusEuler.MovingAmplitude.amplitude_wave_scalar_box`.

## Motivation

In the scaled coordinates (2.3) of the paper the coefficient matrix of the amplitude equations of
a new wave contains two reciprocals, `1/Z` and `1/m`, where `(X, Q, Z)` are the coordinates of the
wave vector and `m = X² + Q²/S² + Z²`. How large are they, and how far are they from their
reference values `1` and `s² = 1/(1 + x²)`? This module carries that step of the proof of
Lemma 2.3 (Section 2.2), the comparison of the amplitude equations with the reference system
(2.6). The comparison gives the growth of every later wave in the proof of Theorem 1.1.

## The idea

By the first part of Lemma 2.3 the wave vector stays close to its reference: the sum
`|X - x| + |Q + ετ| + |Z - 1|` is at most a small number `d`, where `x = ετ²/2` and `τ` is the
normalized time. Then `Z ≥ 1/2` and `m ≥ Z² ≥ 1/4`, so both reciprocals are bounded. The
difference of two reciprocals is the difference of the two numbers divided by their product, so
`|1/Z - 1| ≤ 2d`, and `|1/m - 1/(1 + x²)|` is at most four times `|m - (1 + x²)|`. This last
difference is `(X² - x²) + (Z² - 1) + Q²/S²`. The first two terms are small with `d`. The third
is small because the shear ratio `S` is large: the error `δ` of (2.4) satisfies `1/S ≤ 2δ`. On a
window `0 ≤ τ ≤ T` all quantities are at most a multiple of `T²`, so every error is a constant
times a power of `T` times `δ`, which is the form `C T^C δ` of the paper.

## Main results

* **lemma** `TorusEuler.MovingAmplitude.amplitude_denominator_bounds`: for real numbers with
  `M ≥ 1`, `S ≥ 1`, `|X|, |x|, |Q| ≤ M` and `|X - x| + |Z - 1| ≤ d ≤ 1/2`: `Z ≥ 1/2`, `m ≥ 1/4`,
  `1/Z ≤ 2`, `1/m ≤ 4`, `|1/Z - 1| ≤ 2d` and `|1/m - 1/(1 + x²)| ≤ 4 (3Md + M²/S)`.
* **lemma** `TorusEuler.MovingAmplitude.amplitude_denominator_bounds_on_window`: the same on the
  window. If `T ≥ 2`, `0 ≤ τ ≤ T`, `0 ≤ ε ≤ 1`, `S ≥ 1`, `1/S ≤ 2δ` and
  `|X - x| + |Q + ετ| + |Z - 1| ≤ d ≤ 1/2` with `x = ετ²/2`, then the first five bounds hold and
  `|1/m - s²| ≤ 4 (3T²d + 2T⁴δ)`, where `s = (1 + x²)^(-1/2)`.
* **lemma** `TorusEuler.MovingAmplitude.amplitude_wave_scalar_box`: under the same hypotheses with
  `δ ≥ 0` and `d = 120 δ T⁶ ≤ 1/2`: `Z ≥ 1/2`; each of the six numbers `X, Q, Z, 1/S, 1/Z, 1/m`
  and each of their reference values `x, -ετ, 1, 0, 1, s²` is at most `4T²` in absolute value; and
  each number differs from its reference value by at most `1448 T⁸ δ`.

## Relations

The module uses `TorusEuler.MovingAmplitude.normFactor` (the number `m`) from
`Euler.Torus.Amplification.MovingAmplitudeCoefficients`, the reference clock
`TorusEuler.ReferenceRiccati.x` and the factor `TorusEuler.ReferenceRiccati.s`, and the identity
`TorusEuler.MovingWaveVector.abs_inv_sub_inv_eq` for a difference of reciprocals. The window lemma
is the first lemma with `M = T²`, and the box is the window lemma with `d = 120 δ T⁶`. That value
of `d` is the bound that `TorusEuler.MovingWaveVector.moving_waveVector_polynomial_error` proves
for the wave vector. `TorusEuler.MovingAmplitude.errorOperator_le_on_normalized_window`
(`Euler.Torus.Amplification.AmplitudePolynomialBounds`) uses the box for the six scalar inputs of
the amplitude matrix.

## What stays open

The distance `d` of the wave vector from its reference and the bound `1/S ≤ 2δ` are hypotheses
here. `TorusEuler.MovingWaveVector.AmplificationWindow.wave_comparison` supplies the first, and the
field `inverseShear` of `TorusEuler.MovingWaveVector.AmplificationWindow` the second. The
statements are about real numbers at one time; no differential equation enters. The constants are
explicit where the paper writes `C T^C δ`.
-/

@[expose] public section

namespace TorusEuler.MovingAmplitude

/-- On the domain of Lemma 2.3, both reciprocals are bounded and their
differences from the reference values are controlled by the coordinate error.

Let `m = X² + Q²/S² + Z²` (`normFactor`). If `M ≥ 1`, `S ≥ 1`, the numbers `X`, `x`, `Q` are at
most `M` in absolute value and `|X - x| + |Z - 1| ≤ d ≤ 1/2`, then `Z ≥ 1/2`, `m ≥ 1/4`,
`1/Z ≤ 2`, `1/m ≤ 4`, `|1/Z - 1| ≤ 2 d` and `|1/m - 1/(1 + x²)| ≤ 4 (3 M d + M²/S)`. These are the
two reciprocals in the coefficient matrix of the amplitude equations;
`amplitude_denominator_bounds_on_window` applies the lemma with `M = T²`. The proof bounds
`m - (1 + x²) = (X² - x²) + (Z² - 1) + Q²/S²` term by term and uses that the difference of two
reciprocals is the difference of the numbers divided by their product. -/
theorem amplitude_denominator_bounds {X Q Z x S M d : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hd : d ≤ 1 / 2)
    (hX : |X| ≤ M) (hx : |x| ≤ M) (hQ : |Q| ≤ M)
    (hclose : |X - x| + |Z - 1| ≤ d) :
    let m := normFactor X Q Z S
    1 / 2 ≤ Z ∧ 1 / 4 ≤ m ∧ Z⁻¹ ≤ 2 ∧ m⁻¹ ≤ 4 ∧
      |Z⁻¹ - 1| ≤ 2 * d ∧ |m⁻¹ - (1 + x ^ 2)⁻¹| ≤ 4 * (3 * M * d + M ^ 2 / S) := by
  let m := normFactor X Q Z S
  have hM₀ : 0 ≤ M := by linarith
  have hS₀ : 0 < S := by linarith
  -- `Z` is within `d ≤ 1/2` of one, so `Z ≥ 1/2` and `m ≥ Z² ≥ 1/4`
  have hZclose : |Z - 1| ≤ d := by linarith [abs_nonneg (X - x)]
  obtain ⟨hZlo, hZhi⟩ := abs_le.mp (hZclose.trans hd)
  have hZ : 1 / 2 ≤ Z := by linarith
  have hZ₀ : 0 < Z := by linarith
  have hm : 1 / 4 ≤ m := by
    have hZsq := (sq_le_sq₀ (by norm_num : 0 ≤ (1 : ℝ) / 2) hZ₀.le).mpr hZ
    unfold m normFactor
    linarith [sq_nonneg X, div_nonneg (sq_nonneg Q) (sq_nonneg S)]
  have hm₀ : 0 < m := by linarith
  have h1x : 0 < 1 + x ^ 2 := by positivity
  -- the three terms of `m - (1 + x²) = (X² - x²) + (Z² - 1) + Q²/S²`
  have hXsq : |X ^ 2 - x ^ 2| ≤ (3 * M) * |X - x| := by
    rw [show X ^ 2 - x ^ 2 = (X + x) * (X - x) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le X x).trans (by linarith)) (abs_nonneg _)
  have hZsq : |Z ^ 2 - 1| ≤ (3 * M) * |Z - 1| := by
    rw [show Z ^ 2 - 1 = (Z + 1) * (Z - 1) by ring, abs_mul, abs_of_pos (by linarith : 0 < Z + 1)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hQsq : |Q ^ 2 / S ^ 2| ≤ M ^ 2 / S := by
    have hq := (sq_le_sq₀ (abs_nonneg Q) hM₀).mpr hQ
    rw [sq_abs] at hq
    rw [abs_of_nonneg (by positivity)]
    calc
      Q ^ 2 / S ^ 2 ≤ M ^ 2 / S ^ 2 := div_le_div_of_nonneg_right hq (sq_nonneg S)
      _ ≤ M ^ 2 / S :=
        div_le_div_of_nonneg_left (sq_nonneg M) hS₀ (by nlinarith)
  have hmdiff : |m - (1 + x ^ 2)| ≤ 3 * M * d + M ^ 2 / S := by
    rw [show m - (1 + x ^ 2) = (X ^ 2 - x ^ 2) + (Z ^ 2 - 1) + Q ^ 2 / S ^ 2 by
      unfold m normFactor
      ring]
    calc
      _ ≤ |X ^ 2 - x ^ 2| + |Z ^ 2 - 1| + |Q ^ 2 / S ^ 2| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 3 * M * |X - x| + 3 * M * |Z - 1| + M ^ 2 / S :=
        add_le_add (add_le_add hXsq hZsq) hQsq
      _ ≤ _ := by
        rw [← mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left hclose (by positivity)) le_rfl
  -- the two reciprocals are bounded
  have hZinv : Z⁻¹ ≤ 2 := by
    simpa using (inv_le_inv₀ hZ₀ (show 0 < (1 : ℝ) / 2 by norm_num)).mpr hZ
  have hminv : m⁻¹ ≤ 4 := by
    simpa using (inv_le_inv₀ hm₀ (show 0 < (1 : ℝ) / 4 by norm_num)).mpr hm
  -- a difference of reciprocals is the difference of the numbers divided by their product
  refine ⟨hZ, hm, hZinv, hminv, ?_, ?_⟩
  · calc
      |Z⁻¹ - 1| = |Z - 1| / Z := by
        simpa using MovingWaveVector.abs_inv_sub_inv_eq hZ₀ zero_lt_one
      _ ≤ 2 * d := by
        rw [div_eq_mul_inv, mul_comm 2]
        exact mul_le_mul hZclose hZinv (inv_nonneg.mpr hZ₀.le) ((abs_nonneg _).trans hZclose)
  · rw [MovingWaveVector.abs_inv_sub_inv_eq hm₀ h1x, div_eq_mul_inv, mul_inv]
    have h1xinv : (1 + x ^ 2)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ h1x]
      linarith [sq_nonneg x]
    have hbound : m⁻¹ * (1 + x ^ 2)⁻¹ ≤ 4 :=
      (mul_le_mul hminv h1xinv (inv_nonneg.mpr h1x.le) (by norm_num)).trans_eq (mul_one _)
    calc
      _ ≤ (3 * M * d + M ^ 2 / S) * 4 :=
        mul_le_mul hmdiff hbound (by positivity) ((abs_nonneg _).trans hmdiff)
      _ = _ := mul_comm _ _

private theorem wave_coordinate_window_bounds {X Q Z ε τ T d : ℝ}
    (hT : 2 ≤ T) (hτ₀ : 0 ≤ τ) (hτT : τ ≤ T)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hd : d ≤ 1 / 2)
    (hclose : |X - ReferenceRiccati.x ε τ| + |Q + ε * τ| + |Z - 1| ≤ d) :
    |X| ≤ T ^ 2 ∧ |Q| ≤ T ^ 2 ∧ |Z| ≤ 3 / 2 ∧
      |ReferenceRiccati.x ε τ| ≤ T ^ 2 ∧ |-(ε * τ)| ≤ T := by
  let x := ReferenceRiccati.x ε τ
  change |X - x| + |Q + ε * τ| + |Z - 1| ≤ d at hclose
  have hx₀ : 0 ≤ x := ReferenceRiccati.x_nonneg hε₀ τ
  have hx : x ≤ T ^ 2 / 2 := by
    have hsquares := (sq_le_sq₀ hτ₀ (hτ₀.trans hτT)).mpr hτT
    unfold x ReferenceRiccati.x
    linarith [mul_le_mul_of_nonneg_right hε₁ (sq_nonneg τ)]
  have hXd : |X - x| ≤ 1 / 2 := by
    linarith [abs_nonneg (Q + ε * τ), abs_nonneg (Z - 1)]
  have hX : |X| ≤ T ^ 2 := by
    calc
      |X| = |(X - x) + x| := by rw [sub_add_cancel]
      _ ≤ |X - x| + |x| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg hx₀]; nlinarith
  have hQd : |Q + ε * τ| ≤ 1 / 2 := by
    linarith [abs_nonneg (X - x), abs_nonneg (Z - 1)]
  have hQ : |Q| ≤ T ^ 2 := by
    calc
      |Q| = |(Q + ε * τ) - ε * τ| := by rw [add_sub_cancel_right]
      _ ≤ |Q + ε * τ| + |ε * τ| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (mul_nonneg hε₀ hτ₀)]
        nlinarith [mul_le_mul_of_nonneg_right hε₁ hτ₀]
  refine ⟨hX, hQ, ?_, ?_, ?_⟩
  · have hZd : |Z - 1| ≤ 1 / 2 := by
      linarith [abs_nonneg (X - x), abs_nonneg (Q + ε * τ)]
    obtain ⟨hlo, hhi⟩ := abs_le.mp hZd
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [abs_of_nonneg hx₀]
    linarith [sq_nonneg T]
  · rw [abs_neg, abs_of_nonneg (mul_nonneg hε₀ hτ₀)]
    exact (mul_le_mul_of_nonneg_right hε₁ hτ₀).trans_eq (one_mul τ) |>.trans hτT

/-- The corresponding polynomial bounds on the normalized time window. The
coordinate error `d` can be taken from the wave-vector comparison.

Let `0 ≤ τ ≤ T` with `T ≥ 2`, `0 ≤ ε ≤ 1`, `S ≥ 1` and `1/S ≤ 2 δ`, and let the scaled wave
vector `(X, Q, Z)` satisfy `|X - x| + |Q + ε τ| + |Z - 1| ≤ d ≤ 1/2`, where `x = ε τ²/2` is
`ReferenceRiccati.x`. Then `Z ≥ 1/2`, `m ≥ 1/4`, `1/Z ≤ 2`, `1/m ≤ 4`, `|1/Z - 1| ≤ 2 d` and
`|1/m - s²| ≤ 4 (3 T² d + 2 T⁴ δ)`, with `s = ReferenceRiccati.s ε τ`.
`amplitude_wave_scalar_box` uses the lemma with `d = 120 δ T⁶`. The proof is
`amplitude_denominator_bounds` with `M = T²`: on the window `|X|`, `|Q|` and `x` are at most `T²`,
and `T⁴/S ≤ 2 T⁴ δ`. -/
theorem amplitude_denominator_bounds_on_window {X Q Z S ε τ T d δ : ℝ}
    (hT : 2 ≤ T) (hτ₀ : 0 ≤ τ) (hτT : τ ≤ T)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hS : 1 ≤ S) (hSinv : S⁻¹ ≤ 2 * δ)
    (hd : d ≤ 1 / 2)
    (hclose : |X - ReferenceRiccati.x ε τ| + |Q + ε * τ| + |Z - 1| ≤ d) :
    let m := normFactor X Q Z S
    1 / 2 ≤ Z ∧ 1 / 4 ≤ m ∧ Z⁻¹ ≤ 2 ∧ m⁻¹ ≤ 4 ∧ |Z⁻¹ - 1| ≤ 2 * d ∧
      |m⁻¹ - ReferenceRiccati.s ε τ ^ 2| ≤ 4 * (3 * T ^ 2 * d + 2 * T ^ 4 * δ) := by
  let x := ReferenceRiccati.x ε τ
  obtain ⟨hX, hQ, _, hxabs, _⟩ := wave_coordinate_window_bounds hT hτ₀ hτT hε₀ hε₁ hd hclose
  have hcloseXZ : |X - x| + |Z - 1| ≤ d := by
    change |X - x| + |Q + ε * τ| + |Z - 1| ≤ d at hclose
    linarith [abs_nonneg (Q + ε * τ)]
  obtain ⟨hZ, hm, hZinv, hminv, hZdiff, hmdiff⟩ :=
    amplitude_denominator_bounds (by nlinarith : 1 ≤ T ^ 2) hS hd hX hxabs hQ hcloseXZ
  refine ⟨hZ, hm, hZinv, hminv, hZdiff, ?_⟩
  have hs : ReferenceRiccati.s ε τ ^ 2 = (1 + x ^ 2)⁻¹ := by
    rw [ReferenceRiccati.s, inv_pow, Real.sq_sqrt (by positivity)]
  rw [hs]
  refine hmdiff.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num))
  calc
    (T ^ 2) ^ 2 / S = T ^ 4 * S⁻¹ := by rw [div_eq_mul_inv]; ring
    _ ≤ T ^ 4 * (2 * δ) := mul_le_mul_of_nonneg_left hSinv (by positivity)
    _ = 2 * T ^ 4 * δ := by ring

/-- The six wave scalars in the amplitude polynomials satisfy a single size
bound and a single comparison bound on the time window of Lemma 2.3.

Under the hypotheses of `amplitude_denominator_bounds_on_window`, with `δ ≥ 0` and the coordinate
error `d = 120 δ T⁶ ≤ 1/2`: `Z ≥ 1/2`; the six numbers `X, Q, Z, 1/S, 1/Z, 1/m` and their
reference values `x, -ε τ, 1, 0, 1, s²` are all at most `4 T²` in absolute value; and each number
is within `1448 T⁸ δ` of its reference value. These are the bounds on the scalar inputs that
`errorOperator_le_on_normalized_window` feeds into the polynomial estimate of the amplitude
matrix. The proof collects the bounds of `amplitude_denominator_bounds_on_window` and raises all
powers of `T` to `T⁸`. -/
theorem amplitude_wave_scalar_box {X Q Z S ε τ T δ : ℝ}
    (hT : 2 ≤ T) (hτ₀ : 0 ≤ τ) (hτT : τ ≤ T)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hS : 1 ≤ S) (hSinv : S⁻¹ ≤ 2 * δ)
    (hδ : 0 ≤ δ) (hsmall : 120 * δ * T ^ 6 ≤ 1 / 2)
    (hclose : |X - ReferenceRiccati.x ε τ| + |Q + ε * τ| + |Z - 1| ≤ 120 * δ * T ^ 6) :
    let actual : Fin 6 → ℝ := ![X, Q, Z, S⁻¹, Z⁻¹, (normFactor X Q Z S)⁻¹]
    let reference : Fin 6 → ℝ :=
      ![ReferenceRiccati.x ε τ, -ε * τ, 1, 0, 1, ReferenceRiccati.s ε τ ^ 2]
    1 / 2 ≤ Z ∧ (∀ i, |actual i| ≤ 4 * T ^ 2) ∧ (∀ i, |reference i| ≤ 4 * T ^ 2) ∧
      ∀ i, |actual i - reference i| ≤ 1448 * T ^ 8 * δ := by
  let d := 120 * δ * T ^ 6
  -- sizes of the coordinates on the window, and the bounds for the two reciprocals
  obtain ⟨hX, hQ, hZabs, hx, hq⟩ :=
    wave_coordinate_window_bounds hT hτ₀ hτT hε₀ hε₁ hsmall hclose
  obtain ⟨hZ, hm, hZinv, hminv, hZdiff, hmdiff⟩ :=
    amplitude_denominator_bounds_on_window hT hτ₀ hτT hε₀ hε₁ hS hSinv hsmall hclose
  have hT₁ : 1 ≤ T := by linarith
  have hscale : 4 ≤ 4 * T ^ 2 := by nlinarith [sq_nonneg (T - 1)]
  have hS₀ : 0 < S := by linarith
  have hs₀ := (ReferenceRiccati.s_pos ε τ).le
  have hs := (sq_le_sq₀ hs₀ zero_le_one).mpr (ReferenceRiccati.s_le_one ε τ)
  have hT48 : T ^ 4 ≤ T ^ 8 := pow_le_pow_right₀ hT₁ (by decide)
  have hT68 : T ^ 6 ≤ T ^ 8 := pow_le_pow_right₀ hT₁ (by decide)
  -- each comparison error is at most `1448 T⁸ δ`
  have hmerror : |(normFactor X Q Z S)⁻¹ - ReferenceRiccati.s ε τ ^ 2| ≤
      1448 * T ^ 8 * δ :=
    hmdiff.trans (by nlinarith only [mul_le_mul_of_nonneg_right hT48 hδ])
  have hderror : 2 * d ≤ 1448 * T ^ 8 * δ := by
    dsimp only [d]
    nlinarith only [mul_le_mul_of_nonneg_right hT68 hδ,
      show 0 ≤ T ^ 8 * δ by positivity]
  have hSerror : 2 * δ ≤ 1448 * T ^ 8 * δ := by
    have hpow : 1 ≤ T ^ 8 := one_le_pow₀ hT₁
    nlinarith only [mul_le_mul_of_nonneg_right hpow hδ, hδ]
  have hZinv₀ : 0 ≤ Z⁻¹ := inv_nonneg.mpr (by linarith)
  have hminv₀ : 0 ≤ (normFactor X Q Z S)⁻¹ := inv_nonneg.mpr (by linarith)
  refine ⟨hZ, ?_, ?_, ?_⟩
  -- the six actual values are at most `4 T²`
  · intro i
    fin_cases i
    · change |X| ≤ 4 * T ^ 2
      linarith [sq_nonneg T]
    · change |Q| ≤ 4 * T ^ 2
      linarith [sq_nonneg T]
    · change |Z| ≤ 4 * T ^ 2
      linarith
    · change |S⁻¹| ≤ 4 * T ^ 2
      rw [abs_of_nonneg (inv_nonneg.mpr hS₀.le)]
      exact ((inv_le_one₀ hS₀).mpr hS).trans (by linarith)
    · change |Z⁻¹| ≤ 4 * T ^ 2
      rw [abs_of_nonneg hZinv₀]
      linarith
    · change |(normFactor X Q Z S)⁻¹| ≤ 4 * T ^ 2
      rw [abs_of_nonneg hminv₀]
      linarith
  -- the six reference values are at most `4 T²`
  · intro i
    fin_cases i
    · change |ReferenceRiccati.x ε τ| ≤ 4 * T ^ 2
      linarith [sq_nonneg T]
    · change |-ε * τ| ≤ 4 * T ^ 2
      rw [neg_mul]
      nlinarith [sq_nonneg (T - 1)]
    · change |(1 : ℝ)| ≤ 4 * T ^ 2
      rw [abs_one]
      linarith
    · change |(0 : ℝ)| ≤ 4 * T ^ 2
      rw [abs_zero]
      linarith
    · change |(1 : ℝ)| ≤ 4 * T ^ 2
      rw [abs_one]
      linarith
    · change |ReferenceRiccati.s ε τ ^ 2| ≤ 4 * T ^ 2
      rw [abs_of_nonneg (sq_nonneg _)]
      linarith
  -- each actual value is within `1448 T⁸ δ` of its reference value
  · intro i
    have hd_le : d ≤ 1448 * T ^ 8 * δ := by
      have hd₀ : 0 ≤ d := by unfold d; positivity
      linarith
    fin_cases i
    · change |X - ReferenceRiccati.x ε τ| ≤ 1448 * T ^ 8 * δ
      exact (show |X - ReferenceRiccati.x ε τ| ≤ d by
        linarith [abs_nonneg (Q + ε * τ), abs_nonneg (Z - 1)]).trans hd_le
    · change |Q - (-ε * τ)| ≤ 1448 * T ^ 8 * δ
      rw [neg_mul, sub_neg_eq_add]
      exact (show |Q + ε * τ| ≤ d by
        linarith [abs_nonneg (X - ReferenceRiccati.x ε τ), abs_nonneg (Z - 1)]).trans hd_le
    · change |Z - 1| ≤ 1448 * T ^ 8 * δ
      exact (show |Z - 1| ≤ d by
        linarith [abs_nonneg (X - ReferenceRiccati.x ε τ), abs_nonneg (Q + ε * τ)]).trans hd_le
    · change |S⁻¹ - 0| ≤ 1448 * T ^ 8 * δ
      rw [sub_zero, abs_of_nonneg (inv_nonneg.mpr hS₀.le)]
      exact hSinv.trans hSerror
    · exact hZdiff.trans hderror
    · exact hmerror

end TorusEuler.MovingAmplitude
