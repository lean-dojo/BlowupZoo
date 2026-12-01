/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/ReferenceAmplitude.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.ReferenceComparison
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Selected transverse amplitude and physical norm comparison

An amplitude that starts at `(U, V) = (1, 1)` and solves the reference system up to an error matrix
stays close to the reference solution in the variables `h = V/v_g`, `l = (U - YV)/(s v_g)`.
`TorusEuler.ReferenceAmplitude.normalized_close_to_growing_of_raw_matrix` gives
`‖(h, l)(t) - (1, 0)‖ ≤ 4 e^(2D) D` with `D = ∫₀ᵗ (1 + |Y|)² η / s`, where `η` bounds the norm of
the error matrix. `TorusEuler.ReferenceAmplitude.orthonormal_physical_norm_eq` computes the length
`|a| = V (1 + S⁻² normCorrection)^(1/2)` from the coordinates.
`Euler.Torus.Amplification.GrowingAmplitudeBudget` uses the first,
`Euler.Torus.Amplification.GrowingAmplitudeNorm` the second.

## Motivation

How close does the amplitude that starts in the growing direction stay to the reference
solution, and how is its Euclidean length read off from its two coordinates `(U, V)`? This module
carries two steps of the proof of Lemma 2.5 of the paper (Section 2.2) that lead to the estimate
(2.9), `|log(|𝐚|/v_g)| ≤ ε`: the bound for the deviation `(h - 1, l)` by the integrated error,
and the formula `|𝐚| = V (1 + ρ)^(1/2)` with `ρ = S⁻² (w² + (Xw - Q)²/Z²)` and `w = U/V`.

## The idea

In the variables `h = V/v_g` and `l = (U - Y V)/(s v_g)` the reference solution is the constant
pair `(1, 0)`. An amplitude with `(U, V)(0) = (1, 1)` starts at the same point and solves the
triangular system (2.8) plus the error of Lemma 2.3, transformed to these variables. The
propagator of the triangular system is bounded by `2`, so the comparison theorem for a perturbed
linear system gives `|(h, l) - (1, 0)| ≤ 4 e^(2D) D`, where `D` is the integral of
`(1 + |Y|)² ‖𝓔‖ / s`. The length `T` of the window enters only through `D`.

The frame is orthonormal, so by (2.3)
`|𝐚|² = (U/S)² + V² + ((XU - QV)/(SZ))² = V² (1 + ρ)` when `V > 0`. Hence
`log(|𝐚|/v_g) = log h + (1/2) log(1 + ρ)`. The first term is small when `h` is close to `1`, and
the second is at most `ρ/2`, which is small because `ρ` carries the factor `S⁻²`.

## Main results

* **lemma** `TorusEuler.ReferenceAmplitude.normalized_close_to_growing_of_raw_matrix`: let
  `ε > 0`, let `Y` solve the Riccati equation (2.7) on `[0, T]` with `Y(0) = 1`, and let `(U, V)`
  solve on `[0, T]` the reference system (2.6) plus a continuous error `R(τ)` with
  `‖R(τ)‖ ≤ η(τ)`, `η` continuous, from `U(0) = V(0) = 1`. Then
  `‖(h, l)(t) - (1, 0)‖ ≤ 4 e^(2D) D` for `t` in `[0, T]`, with `D = ∫₀ᵗ (1 + |Y|)² η / s`.
* **definition** `TorusEuler.ReferenceAmplitude.normCorrection`: the number
  `w² + ((Xw - Q)/Z)²` with `w = U/V`, so that `ρ = S⁻²` times it.
* **lemma** `TorusEuler.ReferenceAmplitude.orthonormal_physical_norm_eq`: a vector with the
  coordinates `-U/S`, `V`, `(XU - QV)/(SZ)` in an orthonormal basis, with `V > 0`, `Z ≠ 0` and
  `S > 0`, has the norm `V (1 + S⁻² normCorrection)^(1/2)`.
* **lemma** `TorusEuler.ReferenceAmplitude.log_amplitude_ratio_le`: for `g > 0`, `m > 0`,
  `h ≥ m`, `h₀ ≥ m`, `|h - h₀| ≤ δ`, `φ ≥ 0` and `F ≥ 0`,
  `|log(g h (1 + φF)^(1/2) / (g h₀))| ≤ δ/m + φF/2`.
* **lemma** `TorusEuler.ReferenceAmplitude.raw_ratio_eq`: `U/V = Y + s l/h` when `V ≠ 0`.

## Relations

The comparison is `TorusEuler.ReferenceComparison.raw_matrix_comparison`
(`Euler.Torus.Amplification.ReferenceComparison`) applied to the reference solution `(Y v_g, v_g)`,
whose state is `(1, 0)`. The variables `h` and `l` are `TorusEuler.ReferencePropagator.normalizedH`
and `TorusEuler.ReferencePropagator.normalizedL`, and `v_g` is
`TorusEuler.ReferenceRiccati.referenceV`.

`TorusEuler.ReferenceAmplitude.log_growing_physical_norm_of_raw_matrix`
(`Euler.Torus.Amplification.GrowingAmplitudeBudget`) proves (2.9) from
`TorusEuler.ReferenceAmplitude.normalized_close_to_growing_of_raw_matrix`, and
`Euler.Torus.Amplification.Couplings` uses the same bound for the couplings of the new frame.
`Euler.Torus.Amplification.GrowingAmplitudeNorm` uses `TorusEuler.ReferenceAmplitude.raw_ratio_eq`,
`TorusEuler.ReferenceAmplitude.normCorrection`,
`TorusEuler.ReferenceAmplitude.orthonormal_physical_norm_eq` and
`TorusEuler.ReferenceAmplitude.log_amplitude_ratio_le`.

## What stays open

The bound `η` for the error and the size of the integral `D` are hypotheses here. They are
`TorusEuler.MovingWaveVector.AmplificationWindow.matrixError_polynomial_bound`
(`Euler.Torus.Amplification.Assembly`) and
`TorusEuler.ReferenceAmplitude.integrated_growing_error_le`
(`Euler.Torus.Amplification.GrowingAmplitudeBudget`). The estimate (2.9) itself, the positivity of
`V` and the bound for `ρ` are in `Euler.Torus.Amplification.GrowingAmplitudeNorm` and
`Euler.Torus.Amplification.GrowingAmplitudeBudget`.
-/

@[expose] public section

open Set MeasureTheory

namespace TorusEuler.ReferenceAmplitude

open ReferenceComparison ReferencePropagator
open ReferenceRiccati (s s_pos s_zero s_le_one rhs damping driving deviation hasDerivAt_s
  hasDerivWithinAt_deviation riccati_deviation_bounds referenceV referenceV_pos)

noncomputable section

/-- The raw amplitude ratio in terms of the two normalized components: at a time where
`V ≠ 0`, `U/V = Y + s l/h` with `h = V/v_g` and `l = (U - Y V)/(s v_g)`. This is the identity
`w = Y + s l/h` of the proof of Lemma 2.5, which shows that the ratio `w = U/V` of the growing
wave stays close to `Y`. The proof is a computation with fractions. -/
theorem raw_ratio_eq {ε t : ℝ} {Y U V : ℝ → ℝ} (hV : V t ≠ 0) :
    U t / V t = Y t + s ε t * (normalizedL ε Y U V t / normalizedH Y V t) := by
  unfold normalizedL normalizedH
  field_simp [hV, (referenceV_pos Y t).ne', (s_pos ε t).ne']
  ring

/-- The growing polarization of Lemma 2.5 starts at $(U,V)=(1,1)$, so its
reference state in the triangular coordinates is the constant pair $(1,0)$. Precisely: let
`ε > 0`, let `Y` solve the Riccati equation (2.7) on `[0, T]` with `Y 0 = 1`, let `R` be a
continuous path of operators with `‖R r‖ ≤ η r` for a continuous `η`, and let `U`, `V` solve on
`[0, T]` the reference system (2.6) with the error `R` added, from `U 0 = V 0 = 1`. Then, for
`t` in `[0, T]`, the state `(h, l)` differs from `(1, 0)` by at most `4 e^(2D) D` in the maximum
norm, where `D` is the integral over `[0, t]` of `(1 + |Y|)² η / s`. This is the bound for
`ω = (h - 1, l)` in the proof of Lemma 2.5, from which (2.9) follows. The proof applies
`raw_matrix_comparison` to `(U, V)` and to the reference solution `(Y v_g, v_g)`, which have the
same state `(1, 0)` at time zero. -/
theorem normalized_close_to_growing_of_raw_matrix {ε T t : ℝ} {Y U V η : ℝ → ℝ}
    {R : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hε : 0 < ε) (hY₀ : Y 0 = 1) (hU₀ : U 0 = 1) (hV₀ : V 0 = 1)
    (hY : ∀ r ∈ Icc 0 T, HasDerivWithinAt Y (rhs ε r (Y r)) (Icc 0 T) r)
    (hR : ContinuousOn R (Icc 0 T)) (hη : ContinuousOn η (Icc 0 T))
    (hRη : ∀ r ∈ Icc 0 T, ‖R r‖ ≤ η r)
    (hU : ∀ r ∈ Icc 0 T, HasDerivWithinAt U
      (-damping ε r * U r + driving ε r * V r + (R r (U r, V r)).1) (Icc 0 T) r)
    (hV : ∀ r ∈ Icc 0 T, HasDerivWithinAt V (U r + (R r (U r, V r)).2) (Icc 0 T) r)
    (ht : t ∈ Icc 0 T) :
    let D := ∫ r in 0..t, ((1 + |Y r|) ^ 2 / s ε r) * η r
    ‖normalizedState ε Y U V t - (1, 0)‖ ≤ 4 * Real.exp (2 * D) * D := by
  let G := referenceV Y
  let Ug (r : ℝ) := Y r * G r
  have hG (r : ℝ) (hr : r ∈ Icc 0 T) :
      HasDerivWithinAt G (Y r * G r) (Icc 0 T) r :=
    hasDerivWithinAt_referenceV (HasDerivWithinAt.continuousOn hY) hr
  have hUg (r : ℝ) (hr : r ∈ Icc 0 T) : HasDerivWithinAt Ug
      (-damping ε r * Ug r + driving ε r * G r) (Icc 0 T) r := by
    refine ((hY r hr).mul (hG r hr)).congr_deriv ?_
    unfold rhs Ug
    ring
  have href (r : ℝ) : normalizedState ε Y Ug G r = (1, 0) := by
    simp [normalizedState, normalizedH, normalizedL, G, Ug, (referenceV_pos Y r).ne']
  have hzero : normalizedState ε Y U V 0 = (1, 0) := by
    simp [normalizedState, normalizedH, normalizedL, hU₀, hV₀, hY₀]
  have hone : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by norm_num [Prod.norm_def]
  have h := (raw_matrix_comparison hε hY₀ hY hR hη hRη hU hV hUg hG ht).2
  simpa [hzero, href, hone] using h

/-- The nonnegative correction from the first and third moving-frame components: the number
`w² + ((X w - Q)/Z)²` with `w = U/V`. The norm of an amplitude is `V (1 + ρ)^(1/2)` with
`ρ = S⁻²` times this number, as in the proof of Lemma 2.5. -/
def normCorrection (X Q Z U V : ℝ) : ℝ :=
  (U / V) ^ 2 + ((X * (U / V) - Q) / Z) ^ 2

/-- The correction is nonnegative, being a sum of two squares. -/
theorem normCorrection_nonneg (X Q Z U V : ℝ) : 0 ≤ normCorrection X Q Z U V := by
  unfold normCorrection
  positivity

/-- The physical norm of the three moving-frame components when the transverse
component and the shear parameter are positive. -/
theorem physical_norm_eq {X Q Z U V S : ℝ} (hV : 0 < V) (hZ : Z ≠ 0) (hS : 0 < S) :
    Real.sqrt ((-U / S) ^ 2 + V ^ 2 + ((X * U - Q * V) / (S * Z)) ^ 2) =
      V * Real.sqrt (1 + (S ^ 2)⁻¹ * normCorrection X Q Z U V) := by
  calc
    _ = Real.sqrt (V ^ 2 * (1 + (S ^ 2)⁻¹ * normCorrection X Q Z U V)) := by
      congr 1
      unfold normCorrection
      field_simp [hV.ne', hZ, hS.ne']
      ring
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg V), Real.sqrt_sq hV.le]

/-- The same physical norm identity in any supplied orthonormal moving frame: if a vector `a`
has the coordinates `-U/S`, `V` and `(X U - Q V)/(S Z)` in an orthonormal basis of a real inner
product space of dimension three, with `V > 0`, `Z ≠ 0` and `S > 0`, then
`‖a‖ = V (1 + S⁻² normCorrection)^(1/2)`. With the coordinates (2.3) of an amplitude this is the
formula `|𝐚| = V (1 + ρ)^(1/2)` of the proof of Lemma 2.5; the estimate (2.9) and the formulas
for the new couplings use it. The proof computes the norm from the three coordinates. -/
theorem orthonormal_physical_norm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : OrthonormalBasis (Fin 3) ℝ E) (a : E) {X Q Z U V S : ℝ}
    (hV : 0 < V) (hZ : Z ≠ 0) (hS : 0 < S)
    (h₀ : B.repr a 0 = -U / S) (h₁ : B.repr a 1 = V)
    (h₂ : B.repr a 2 = (X * U - Q * V) / (S * Z)) :
    ‖a‖ = V * Real.sqrt (1 + (S ^ 2)⁻¹ * normCorrection X Q Z U V) := by
  calc
    ‖a‖ = ‖B.repr a‖ := (B.repr.norm_map a).symm
    _ = Real.sqrt (‖B.repr a‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt ((-U / S) ^ 2 + V ^ 2 + ((X * U - Q * V) / (S * Z)) ^ 2) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h₀, h₁, h₂]
    _ = _ := physical_norm_eq hV hZ hS

private theorem abs_log_ratio_le {a b m δ : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hδ : |a - b| ≤ δ) : |Real.log (a / b)| ≤ δ / m := by
  have ha₀ := hm.trans_le ha
  have hb₀ := hm.trans_le hb
  have hδ₀ := (abs_nonneg _).trans hδ
  have hUpper (x y : ℝ) (hx : 0 < x) (hy : m ≤ y) (hxy : x - y ≤ δ) :
      Real.log (x / y) ≤ δ / m := by
    have hy₀ := hm.trans_le hy
    calc
      Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx hy₀)
      _ = (x - y) / y := by rw [sub_div, div_self hy₀.ne']
      _ ≤ δ / y := div_le_div_of_nonneg_right hxy hy₀.le
      _ ≤ δ / m := div_le_div_of_nonneg_left hδ₀ hm hy
  refine abs_le.mpr ⟨?_, hUpper a b ha₀ hb ((abs_le.mp hδ).2)⟩
  have hrev := hUpper b a hb₀ ha (by linarith [(abs_le.mp hδ).1])
  rw [Real.log_div hb₀.ne' ha₀.ne'] at hrev
  rw [Real.log_div ha₀.ne' hb₀.ne']
  linarith

/-- A positive normalized transverse component and a nonnegative geometry
correction control the logarithmic value error: for `g > 0`, `m > 0`, `h ≥ m`, `h₀ ≥ m`,
`|h - h₀| ≤ δ`, `φ ≥ 0` and `F ≥ 0`, the logarithm of `g h (1 + φ F)^(1/2) / (g h₀)` is at most
`δ/m + φ F/2` in absolute value. With `g = v_g`, `h₀ = 1` and `φ F = ρ` this bounds
`log(|𝐚|/v_g) = log h + (1/2) log(1 + ρ)`, which is the step to (2.9). The proof uses
`log x ≤ x - 1` for both terms. -/
theorem log_amplitude_ratio_le {g h h₀ F φ m δ : ℝ} (hg : 0 < g) (hm : 0 < m)
    (hh : m ≤ h) (hh₀ : m ≤ h₀) (hclose : |h - h₀| ≤ δ) (hφ : 0 ≤ φ) (hF : 0 ≤ F) :
    |Real.log ((g * h * Real.sqrt (1 + φ * F)) / (g * h₀))| ≤ δ / m + φ * F / 2 := by
  have hhpos := hm.trans_le hh
  have hh₀pos := hm.trans_le hh₀
  have hB : 0 < 1 + φ * F := by positivity
  have hEq : g * h * Real.sqrt (1 + φ * F) / (g * h₀) =
      (h / h₀) * Real.sqrt (1 + φ * F) := by
    field_simp [hg.ne', hh₀pos.ne']
  rw [hEq, Real.log_mul (div_pos hhpos hh₀pos).ne' (Real.sqrt_pos.2 hB).ne', Real.log_sqrt hB.le]
  refine (abs_add_le _ _).trans (add_le_add (abs_log_ratio_le hm hh hh₀ hclose) ?_)
  have hnonneg := Real.log_nonneg (show 1 ≤ 1 + φ * F by linarith [mul_nonneg hφ hF])
  rw [abs_of_nonneg (div_nonneg hnonneg (by norm_num))]
  linarith [Real.log_le_sub_one_of_pos hB]

end

end TorusEuler.ReferenceAmplitude
