/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/GrowingAmplitudeNorm.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.MovingAmplitudeCoefficients

/-!
# The length of the growing amplitude against the reference amplitude

The comparison with the reference solution is made in the scaled coordinates `(U, V)`, but its
conclusion is about the length `|a|` of an amplitude with three components.
`TorusEuler.ReferenceAmplitude.log_growing_physical_norm_le` makes the step at one time `t`: if the
state `(h, l) = (V/v_g, (U - YV)/(s v_g))` is within `δ ≤ 1/2` of `(1, 0)`, then
`|log(|a(t)|/v_g(t))| ≤ 2δ + 20T⁴/S²`. It assumes an orthonormal frame, `a(t)` perpendicular to
`k(t)`, `|X| ≤ T²`, `|Q| ≤ T`, `Z ≥ 1/2` and `|Y(t)| ≤ 1`.
`Euler.Torus.Amplification.GrowingAmplitudeBudget` and `Euler.Torus.Amplification.Couplings` use it.

## Motivation

The comparison of Lemma 2.5 of the paper (Section 2.2) is made in the two scaled coordinates
`(U, V)` of (2.3), but its conclusion (2.9) is about the length `|𝐚|` of the amplitude vector,
which has three components in the frame of the preceding wave. How does closeness of `(U, V)` to
the reference solution give that `log(|𝐚|/v_g)` is small, and how much do the components along
`E₁` and `E₃` add? This module is the step from (2.11) to (2.9) in the proof of Lemma 2.5. The
estimate (2.9) transfers the gain of the reference solution to every later wave in the proof of
Theorem 1.1.

## The idea

Let `h = V/v_g` and `l = (U - YV)/(s v_g)` be the coordinates relative to the reference solution,
whose own coordinates are `(1, 0)`. If `(h, l)` is within `d ≤ 1/2` of `(1, 0)`, then `h ≥ 1/2`,
so `V > 0`, and the quotient `w = U/V = Y + s l/h` satisfies `|w - Y| ≤ 2d`, because
`0 < s ≤ 1`. By (2.3) the amplitude is `V (-(w/S) E₁ + E₂ + (z/S) E₃)` with `z = (Xw - Q)/Z`.
The frame is orthonormal, so `|𝐚| = V (1 + ρ)^(1/2)` with `ρ = (w² + z²)/S²`. On the window
`|X| ≤ T²`, `|Q| ≤ T`, `Z ≥ 1/2` and `|w| ≤ 2`, hence `w² + z² ≤ 40T⁴`. Now
`log(|𝐚|/v_g) = log h + (1/2) log(1 + ρ)`, with `|log h| ≤ 2d` and
`0 ≤ (1/2) log(1 + ρ) ≤ ρ/2 ≤ 20T⁴/S²`.

## Main results

* **lemma** `TorusEuler.ReferenceAmplitude.raw_ratio_close_of_growing_state_close`: for all
  functions `Y`, `U`, `V` and every time `t`: if the state `(h, l)` at `t` is within `δ ≤ 1/2` of
  `(1, 0)` in the maximum norm, then `V(t) > 0` and `|U(t)/V(t) - Y(t)| ≤ 2δ`.
* **lemma** `TorusEuler.ReferenceAmplitude.normCorrection_le_of_growing_geometry`: for real
  numbers with `T ≥ 1`, `|X| ≤ T²`, `|Q| ≤ T`, `Z ≥ 1/2` and `|U/V| ≤ 2`:
  `w² + ((Xw - Q)/Z)² ≤ 40T⁴` for `w = U/V`.
* **family** `TorusEuler.ReferenceAmplitude.log_growing_physical_norm_le`: let `(k, a)` be a pair
  and `e` a frame that is orthonormal at a time `t`, with `a(t)` perpendicular to `k(t)`,
  `scale ≠ 0`, `S > 0`, `T ≥ 1`, `|X| ≤ T²`, `|Q| ≤ T`, `Z ≥ 1/2` and `|Y(t)| ≤ 1`. If the state
  `(h, l)` of the scaled amplitudes of `a` is within `δ ≤ 1/2` of `(1, 0)` at `t`, then
  `|log(|a(t)|/v_g(t))| ≤ 2δ + 20T⁴/S²`.

## Relations

The coordinates `h`, `l` are `TorusEuler.ReferencePropagator.normalizedH` and
`TorusEuler.ReferencePropagator.normalizedL`, and the pair is
`TorusEuler.ReferenceComparison.normalizedState`. The identity for `U/V`, the quantity
`w² + z²` (`TorusEuler.ReferenceAmplitude.normCorrection`), the formula for the length
`TorusEuler.ReferenceAmplitude.orthonormal_physical_norm_eq` and the logarithmic estimate
`TorusEuler.ReferenceAmplitude.log_amplitude_ratio_le` are from
`Euler.Torus.Amplification.ReferenceAmplitude`. The components of the amplitude in the frame are
`TorusEuler.MovingAmplitude.amplitude_pairings`
(`Euler.Torus.Amplification.MovingAmplitudeCoefficients`).

`TorusEuler.ReferenceAmplitude.log_growing_physical_norm_of_raw_matrix`
(`Euler.Torus.Amplification.GrowingAmplitudeBudget`) and
`TorusEuler.MovingWaveVector.AmplificationWindow.exists_growingWave_log_and_coupling_comparison`
(`Euler.Torus.Amplification.Couplings`) use the norm estimate. The second also uses
`raw_ratio_close_of_growing_state_close` to compare the couplings of the new frame.

## What stays open

That the state is within `δ` of `(1, 0)` is a hypothesis; it is proved by
`TorusEuler.ReferenceAmplitude.normalized_close_to_growing_of_raw_matrix` from the bound on the
error matrix. The bounds on `X`, `Q`, `Z` are
`TorusEuler.MovingWaveVector.AmplificationWindow.wave_geometry`. The statements hold at one
time; no differential equation enters this module.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TorusEuler.ReferenceAmplitude

open ReferenceComparison ReferencePropagator
open ReferenceRiccati (s s_pos s_le_one referenceV referenceV_pos)

private theorem growing_component_bounds {ε t δ : ℝ} {Y U V : ℝ → ℝ}
    (hδ : δ ≤ 1 / 2) (hclose : ‖normalizedState ε Y U V t - (1, 0)‖ ≤ δ) :
    |normalizedH Y V t - 1| ≤ δ ∧ |normalizedL ε Y U V t| ≤ δ ∧
      1 / 2 ≤ normalizedH Y V t := by
  let p := normalizedState ε Y U V t - (1, 0)
  have hh : |normalizedH Y V t - 1| ≤ δ := by
    simpa only [Real.norm_eq_abs, p, Prod.fst_sub, normalizedState] using
      (norm_fst_le p).trans hclose
  have hl : |normalizedL ε Y U V t| ≤ δ := by
    simpa only [Real.norm_eq_abs, p, Prod.snd_sub, normalizedState, sub_zero] using
      (norm_snd_le p).trans hclose
  exact ⟨hh, hl, by linarith [(abs_le.mp hh).1]⟩

/-- Closeness to the growing state gives positivity of the transverse component
and the ratio estimate following (2.9).

Let `Y`, `U`, `V` be functions and `t` a time. If the state `(h, l)` with `h = V/v_g` and
`l = (U - Y V)/(s v_g)` is within `δ ≤ 1/2` of `(1, 0)` at `t`, in the maximum norm, then
`V(t) > 0` and `|U(t)/V(t) - Y(t)| ≤ 2 δ`. These are the first two inequalities of (2.11) of the
paper. The norm estimate `log_growing_physical_norm_le` and the comparison of the couplings both
need the quotient `U/V`. The proof uses `U/V = Y + s l/h`, `h ≥ 1/2` and `0 < s ≤ 1`. -/
theorem raw_ratio_close_of_growing_state_close {ε t δ : ℝ} {Y U V : ℝ → ℝ}
    (hδ : δ ≤ 1 / 2) (hclose : ‖normalizedState ε Y U V t - (1, 0)‖ ≤ δ) :
    0 < V t ∧ |U t / V t - Y t| ≤ 2 * δ := by
  obtain ⟨_, hl, hh⟩ := growing_component_bounds hδ hclose
  have hH : 0 < normalizedH Y V t := lt_of_lt_of_le (by norm_num) hh
  have hV : 0 < V t := (div_pos_iff_of_pos_right (referenceV_pos Y t)).mp hH
  refine ⟨hV, ?_⟩
  rw [raw_ratio_eq (ε := ε) (Y := Y) (U := U) hV.ne', add_sub_cancel_left, abs_mul,
    abs_of_pos (s_pos ε t), abs_div, abs_of_pos hH]
  calc
    _ ≤ |normalizedL ε Y U V t| / normalizedH Y V t :=
      mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hH.le) (s_le_one ε t)
    _ ≤ δ / (1 / 2) :=
      (div_le_div_of_nonneg_right hl hH.le).trans
        (div_le_div_of_nonneg_left ((abs_nonneg _).trans hl) (by norm_num) hh)
    _ = 2 * δ := by ring

/-- The wave-vector window and the ratio bound control the geometric correction
to the amplitude norm.

For real numbers with `T ≥ 1`, `|X| ≤ T²`, `|Q| ≤ T`, `Z ≥ 1/2` and `|U/V| ≤ 2`, the quantity
`normCorrection X Q Z U V = w² + ((X w - Q)/Z)²`, with `w = U/V`, is at most `40 T⁴`. Divided by
`S²` this is the relative contribution of the components along `E₁` and `E₃` to the squared
length of the amplitude. `log_growing_physical_norm_le` uses the bound. The proof estimates the
two squares by `4` and `36 T⁴`. -/
theorem normCorrection_le_of_growing_geometry {T X Q Z U V : ℝ}
    (hT : 1 ≤ T) (hX : |X| ≤ T ^ 2) (hQ : |Q| ≤ T) (hZ : 1 / 2 ≤ Z)
    (hw : |U / V| ≤ 2) :
    normCorrection X Q Z U V ≤ 40 * T ^ 4 := by
  let w := U / V
  have hT2 : T ≤ T ^ 2 := by nlinarith [sq_nonneg (T - 1)]
  have hZ₀ : 0 < Z := by linarith
  have hnum : |X * w - Q| ≤ 3 * T ^ 2 := calc
    _ ≤ |X * w| + |Q| := abs_sub _ _
    _ ≤ T ^ 2 * 2 + T := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul hX hw (abs_nonneg _) (sq_nonneg _)) hQ
    _ ≤ _ := by linarith
  have hz : |(X * w - Q) / Z| ≤ 6 * T ^ 2 := by
    rw [abs_div, abs_of_pos hZ₀, div_le_iff₀ hZ₀]
    exact hnum.trans (by nlinarith [mul_nonneg (sq_nonneg T) (sub_nonneg.mpr hZ)])
  have hw2 : w ^ 2 ≤ 2 ^ 2 := sq_le_sq.mpr (by
    simpa only [abs_of_pos (by norm_num : 0 < (2 : ℝ))] using hw)
  have hz2 : ((X * w - Q) / Z) ^ 2 ≤ (6 * T ^ 2) ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity : 0 ≤ 6 * T ^ 2)])
  have hT4 : 1 ≤ T ^ 4 := one_le_pow₀ hT
  unfold normCorrection
  change w ^ 2 + ((X * w - Q) / Z) ^ 2 ≤ _
  nlinarith

open MovingWaveVector MovingAmplitude

/-- The physical amplitude in the preceding orthonormal frame satisfies the
logarithmic estimate (2.9) with an explicit error budget.

Let `(k, a)` be a pair and `e` a frame that is orthonormal at a time `t`, with `a(t)`
perpendicular to `k(t)`, `scale ≠ 0` and `S > 0`. Let the coordinates of `k` satisfy `|X| ≤ T²`,
`|Q| ≤ T` and `Z ≥ 1/2` at `t`, with `T ≥ 1`, and let `|Y(t)| ≤ 1`. If the state `(h, l)` of the
scaled amplitudes of `a` is within `δ ≤ 1/2` of `(1, 0)` at `t`, then
`|log (|a(t)| / v_g(t))| ≤ 2 δ + 20 T⁴/S²`, where `v_g = referenceV Y`. With `δ` and `1/S²` small
this is (2.9); `log_growing_physical_norm_of_raw_matrix` and the comparison theorem of the window
supply them. The proof writes `|a| = V (1 + (w² + z²)/S²)^(1/2)` in the orthonormal frame, so
that `log (|a|/v_g) = log h + (1/2) log (1 + (w² + z²)/S²)`, and bounds the two terms by `2 δ` and
by `20 T⁴/S²` (`normCorrection_le_of_growing_geometry`). -/
theorem log_growing_physical_norm_le {e : ℝ → Fin 3 → Space} {k a : ℝ → Space}
    {Y : ℝ → ℝ} {ε t scale S T δ : ℝ}
    (he : Orthonormal ℝ (e t)) (hscale : scale ≠ 0) (hS : 0 < S)
    (hperp : ⟪k t, a t⟫_ℝ = 0)
    (hT : 1 ≤ T) (hX : |X e k scale t| ≤ T ^ 2)
    (hQ : |Q e k scale S t| ≤ T) (hZ : 1 / 2 ≤ Z e k scale t)
    (hY : |Y t| ≤ 1) (hδ : δ ≤ 1 / 2)
    (hclose : ‖normalizedState ε Y (U e a S) (V e a) t - (1, 0)‖ ≤ δ) :
    |Real.log (‖a t‖ / referenceV Y t)| ≤ 2 * δ + 20 * T ^ 4 * (S ^ 2)⁻¹ := by
  obtain ⟨hh, _, hhhalf⟩ := growing_component_bounds hδ hclose
  obtain ⟨hV, hratio⟩ := raw_ratio_close_of_growing_state_close hδ hclose
  have hw : |U e a S t / V e a t| ≤ 2 := by
    calc
      _ = |U e a S t / V e a t - Y t + Y t| := by rw [sub_add_cancel]
      _ ≤ |U e a S t / V e a t - Y t| + |Y t| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hZ₀ : Z e k scale t ≠ 0 := by linarith
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Space := by simp
  let B := OrthonormalBasis.mk he (he.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge
  have hB (i : Fin 3) : B.repr (a t) i = ⟪e t i, a t⟫_ℝ := by
    simp only [B, OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_mk]
  obtain ⟨h₀, h₁, h₂⟩ := amplitude_pairings he hscale hS.ne' hZ₀ hperp
  let F := normCorrection (X e k scale t) (Q e k scale S t) (Z e k scale t) (U e a S t) (V e a t)
  have hF : F ≤ 40 * T ^ 4 := normCorrection_le_of_growing_geometry hT hX hQ hZ hw
  have hnorm : ‖a t‖ = V e a t * Real.sqrt (1 + (S ^ 2)⁻¹ * F) :=
    orthonormal_physical_norm_eq B (a t) hV hZ₀ hS
      ((hB 0).trans h₀) ((hB 1).trans h₁) ((hB 2).trans h₂)
  have hg := referenceV_pos Y t
  have hφ : 0 ≤ (S ^ 2)⁻¹ := by positivity
  have hlog := log_amplitude_ratio_le hg (by norm_num : (0 : ℝ) < 1 / 2)
    hhhalf (by norm_num : (1 / 2 : ℝ) ≤ 1) hh hφ (normCorrection_nonneg
      (X e k scale t) (Q e k scale S t) (Z e k scale t) (U e a S t) (V e a t))
  dsimp only [normalizedH] at hlog
  rw [mul_div_cancel₀ _ hg.ne', mul_one, ← hnorm] at hlog
  refine hlog.trans ?_
  calc
    _ ≤ δ / (1 / 2) + (S ^ 2)⁻¹ * (40 * T ^ 4) / 2 :=
      add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hF hφ) (by norm_num : (0 : ℝ) ≤ 2))
    _ = _ := by ring

end TorusEuler.ReferenceAmplitude
