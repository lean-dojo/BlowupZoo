/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/AmplificationAssembly.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Affine.Existence
public import Euler.Torus.Amplification.AmplitudePolynomialBounds
public import Euler.Torus.Amplification.GrowingAmplitudeBudget
public import Euler.Torus.Amplification.GrowingAmplitudePropagator

/-!
# The normalized amplification window: Lemma 2.3 along one wave

A window records what we assume about a new wave in normalized time: the preceding wave, the older
gradient `B` and the error `E` on `[0, T]`, and their bounds by `δ`. From this record,
`TorusEuler.MovingWaveVector.AmplificationWindow.raw_amplitude_equations` shows that the scaled
amplitudes `(U, V)` of every amplitude vector solve the reference system up to one error term
`𝓔(τ)(U, V)`. `TorusEuler.MovingWaveVector.AmplificationWindow.matrixError_polynomial_bound` gives
`‖𝓔(τ)‖ ≤ C T^p δ`, and `TorusEuler.MovingWaveVector.AmplificationWindow.wave_comparison` keeps the
scaled wave vector, which starts along `E₃`, within `120 δ T⁶` of its reference path.
`Euler.Torus.Amplification.Couplings` and `Euler.Torus.Amplification.PhysicalGrowthPropagator` use
these facts.

## Motivation

Lemma 2.3 of the paper (Section 2.2) has two conclusions for a new wave over the gradient
`M = B + σ♯ E₂ ⊗ E₁ + E`: its scaled wave vector stays close to the reference `(x, -ετ, 1)`, and
every amplitude vector solves the reference system (2.6) up to one error matrix `𝓔(τ)` with
`sup |𝓔| ≤ C T^C δ`. Lemma 2.5 then needs both for the same wave vector on the same time
interval. Which hypotheses, in normalized time, are enough, and do the estimates of the other
modules fit together on one wave? This module states the hypotheses once, as a record, and
assembles the two conclusions; it also constructs the wave with the growing polarization of
Lemma 2.5. The comparison with the reference solution, which gives the gain of every later wave in
the proof of Theorem 1.1, is built on this module.

## The idea

Time is measured in units of the growth time: `τ = r(t - t₀)`, and every gradient is divided by
the rate `r`. In these units the error `δ` of (2.4) gives `‖B‖ ≤ δ`, `‖E‖ ≤ δ/S`,
`|2S B₁₂ - 1| ≤ δ`, `|2S B₃₂ - ε| ≤ δ` and `1/S ≤ 2δ`, where `S` is the ratio of the shear of the
preceding wave to the rate and `ε` is the ratio of the two couplings. A window is the record of
the preceding wave `(kₚ, 𝐚ₚ)` over `B`, the matrices `B` and `E` on `[0, T]`, and these bounds,
with `T ≥ 2`, `0 < ε ≤ 1/2` and `240 δ T⁶ ≤ 1`. The last two conditions follow from the smallness
(2.5) of the paper when its constant `C₀` is at least `240`.

Everything else is proved from the record. A wave vector with `k' = -Mᵀk` that starts along `E₃`
has coordinates with `|X - x| + |Q + ετ| + |Z - 1| ≤ 120 δ T⁶ ≤ 1/2`. So `Z ≥ 1/2`, the scaled
amplitudes `(U, V)` of (2.3) are defined for every amplitude vector, and they solve the reference
system with the extra term `𝓔(τ)(U, V)`. The operator `𝓔(τ)` is computed from the gradient and
from the wave vector only, so it is the same for all amplitude vectors. It is continuous in `τ`,
and its norm is at most `C T^p δ` by the bound at one time. The wave with the growing initial
amplitude `-E₁/S + E₂` exists because the wave equations are linear with continuous coefficients.

## Main results

* **definition** `TorusEuler.MovingWaveVector.AmplificationWindow`: the hypotheses of Lemma 2.3 in
  normalized time, as described above.
* **definition** `TorusEuler.MovingWaveVector.AmplificationWindow.gradient` and
  `TorusEuler.MovingWaveVector.AmplificationWindow.matrixError`: the gradient
  `B + S σratio E₂ ⊗ E₁ + E` of a window, where `σratio` is the strength of the preceding wave
  divided by its value at `τ = 0`; and the error operator `𝓔(τ)` of a wave vector.
* **family** `TorusEuler.MovingWaveVector.AmplificationWindow.exists_growingWave`: for every window
  and every `scale ≠ 0` there are `k` and `a` on `[0, T]` with `k(0) = scale E₃(0)` and
  `a(0) = -E₁(0)/S + E₂(0)` that solve the two wave equations over the gradient and are nonzero
  and perpendicular at every time.
* **family** `TorusEuler.MovingWaveVector.AmplificationWindow.wave_comparison`: for every window
  and every wave vector with `k(0) = scale E₃(0)`, `scale ≠ 0`, and `k' = -Mᵀk` on `[0, T]`:
  `|X - x| + |Q + ετ| + |Z - 1| ≤ 120 δ T⁶ ≤ 1/2` at every time of `[0, T]`.
* **family** `TorusEuler.MovingWaveVector.AmplificationWindow.wave_geometry`: under the same
  hypotheses, `1/2 ≤ Z ≤ 3/2`, `|X| ≤ T²`, `|Q| ≤ T` and `m = X² + Q²/S² + Z² ≥ 1/4`.
* **family** `TorusEuler.MovingWaveVector.AmplificationWindow.matrixError_polynomial_bound`: there
  are `C ≥ 0` and `p` such that, for every window and every such wave vector, `‖𝓔(τ)‖ ≤ C T^p δ`
  on `[0, T]`.
* **family** `TorusEuler.MovingWaveVector.AmplificationWindow.raw_amplitude_equations`: for every
  window, every such wave vector and every solution `a` of the amplitude equation on `[0, T]`
  that is perpendicular to `k` at a time `τ`: at `τ` the scaled amplitudes satisfy
  `U' = -2ετxs² U + s²(1 - εx) V + (𝓔(U, V))₁` and `V' = U + (𝓔(U, V))₂`.

## Relations

The wave vector estimate is `TorusEuler.MovingWaveVector.moving_waveVector_polynomial_error`, and
the bounds on the coordinates are `TorusEuler.MovingWaveVector.waveVector_coordinate_bounds`
(`Euler.Torus.Amplification.MovingCoordinateWaveVector`). The equations for `(U, V)` are
`TorusEuler.MovingAmplitude.moving_amplitude_perturbed`
(`Euler.Torus.Amplification.MovingAmplitudeCoefficients`). The bound for `𝓔` is
`TorusEuler.MovingAmplitude.errorOperator_le_on_normalized_window`
(`Euler.Torus.Amplification.AmplitudePolynomialBounds`) with
`TorusEuler.MovingWaveVector.strengthRatio_bound`. The wave exists by
`TorusEuler.affineWave_exists_Icc` (`Euler.Torus.Affine.Existence`), and the frame of the
preceding wave is treated by `TorusEuler.hasDerivWithinAt_movingFrame`
(`Euler.Torus.Affine.MovingFrame`).

`TorusEuler.MovingWaveVector.PhysicalAmplification.toNormalized`
(`Euler.Torus.Amplification.PhysicalAmplification`) builds a window from data in the time `t`
under (2.5). `Euler.Torus.Amplification.Couplings` proves Lemma 2.5 and Proposition 2.6 for the
wave of `exists_growingWave`, and
`TorusEuler.MovingWaveVector.AmplificationWindow.exists_growth_bound_threshold`
(`Euler.Torus.Amplification.PhysicalGrowthPropagator`) bounds every other amplitude vector.
`TorusEuler.PaperAffine.additiveComparison` (`Euler.Torus.Paper.AffineStatements`) is Lemma 2.3
in the form of the paper, proved from `wave_comparison`, `matrixError_polynomial_bound` and
`raw_amplitude_equations`.

## What stays open

A window is a set of hypotheses. That the gradient of a stage of the construction at the origin
gives a window is proved later, in `Euler.Torus.Amplification.LaterPhysicalAmplification`, from
the estimates of the induction. The constants `C` and `p` of the bound for `𝓔` are not computed.
The module proves no growth: the comparison of `(U, V)` with the reference solution is in
`Euler.Torus.Amplification.Couplings`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace TorusEuler.MovingWaveVector

open MovingAmplitude ReferenceAmplitude

noncomputable section

/-- The preceding wave and the pointwise estimates on the normalized strains
on the slab of Lemma 2.3.

A window has four parameters: the length `T` of the slab `[0, T]` in normalized time, the ratio
`ε` of the two couplings, the shear ratio `S` and the error size `δ`. Its data are the preceding
wave `(kp, ap)`, the older gradient `B` and the error `E`, as functions of normalized time and
divided by the growth rate. Its hypotheses are: `T ≥ 2`, `0 < ε ≤ 1/2`, `S ≥ 1`, `1/S ≤ 2 δ`,
`δ ≥ 0` and `240 δ T⁶ ≤ 1`; `B` and `E` are continuous on `[0, T]` and `B` has trace zero; `kp`
and `ap` are nonzero and perpendicular and solve the wave equations (2.1) over `B`; and on
`[0, T]`, `‖B‖ ≤ δ`, `‖E‖ ≤ δ/S`, `|2 S B₁₂ - 1| ≤ δ` and `|2 S B₃₂ - ε| ≤ δ`, where `B₁₂` and
`B₃₂` are the entries `0 1` and `2 1` of `B` in the frame of the preceding wave.
`PhysicalAmplification.toNormalized` produces a window from the data of the paper under the
smallness (2.5). The theorems on the growth of a new wave are stated for a window. -/
structure AmplificationWindow (T ε S δ : ℝ) where
  kp : ℝ → Space
  ap : ℝ → Space
  B : ℝ → Space →L[ℝ] Space
  E : ℝ → Space →L[ℝ] Space
  timeLower : 2 ≤ T
  ratioPositive : 0 < ε
  ratioSmall : ε ≤ 1 / 2
  shearLower : 1 ≤ S
  inverseShear : S⁻¹ ≤ 2 * δ
  errorNonnegative : 0 ≤ δ
  smallness : 240 * δ * T ^ 6 ≤ 1
  older_continuous : ContinuousOn B (Icc 0 T)
  error_continuous : ContinuousOn E (Icc 0 T)
  trace_zero : ∀ t ∈ Icc 0 T, LinearMap.trace ℝ Space (B t).toLinearMap = 0
  preceding_data : ∀ t ∈ Icc 0 T, kp t ≠ 0 ∧ ap t ≠ 0 ∧ ⟪kp t, ap t⟫_ℝ = 0
  preceding_vector : ∀ t ∈ Icc 0 T,
    HasDerivWithinAt kp (-((B t).adjoint (kp t))) (Icc 0 T) t
  preceding_amplitude : ∀ t ∈ Icc 0 T, HasDerivWithinAt ap
    (affineWaveAmplitudeOperator (B t) (kp t) (ap t)) (Icc 0 T) t
  older_bound : ∀ t ∈ Icc 0 T, ‖B t‖ ≤ δ
  error_bound : ∀ t ∈ Icc 0 T, ‖E t‖ ≤ δ / S
  first_coupling : ∀ t ∈ Icc 0 T, |2 * S * entry (frame kp ap t) (B t) 0 1 - 1| ≤ δ
  third_coupling : ∀ t ∈ Icc 0 T, |2 * S * entry (frame kp ap t) (B t) 2 1 - ε| ≤ δ

namespace AmplificationWindow

variable {T ε S δ scale : ℝ} (w : AmplificationWindow T ε S δ)

/-- The moving frame `(E₁, E₂, E₃)` of the preceding wave of a window: its unit wave vector, its
unit amplitude and their cross product, indexed by `0`, `1`, `2`. -/
abbrev basis : ℝ → Fin 3 → Space := frame w.kp w.ap

/-- The strength `|kp| |ap|` of the preceding wave divided by its value at the start of the
window. This is the quotient `σ♯/σ` of the paper. -/
abbrev shearRatio : ℝ → ℝ := strengthRatio w.kp w.ap

/-- The gradient seen by the new wave on a window, in normalized time:
`B + S σratio E₂ ⊗ E₁ + E` with `σratio = shearRatio`. It is the matrix `M` of Section 2.2
divided by the growth rate. -/
def gradient (t : ℝ) : Space →L[ℝ] Space := strain (w.basis t) (w.B t) (w.E t) S (w.shearRatio t)

/-- The error operator `𝓔(τ)` of Lemma 2.3 for a wave vector `k` of initial length `scale`: the
difference between the coefficient matrix of the equations for the scaled amplitudes `(U, V)` and
the matrix of the reference system (2.6), as an operator on pairs. It is computed from the
gradient of the window and from the coordinates `X, Q, Z` of `k`; no amplitude enters. -/
def matrixError (k : ℝ → Space) (scale t : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  errorOperator ε t (entry (w.basis t) (w.B t)) (entry (w.basis t) (w.gradient t))
    (X w.basis k scale t) (Q w.basis k scale S t) (Z w.basis k scale t) S

/-- The frame of the preceding wave is orthonormal at every time of the window. -/
theorem orthonormal_basis {t : ℝ} (ht : t ∈ Icc 0 T) : Orthonormal ℝ (w.basis t) := by
  obtain ⟨hk, ha, hp⟩ := w.preceding_data t ht
  exact orthonormal_movingFrame hk ha hp

/-- Each vector of the frame of the preceding wave is a continuous function of time on the
window. -/
theorem continuousOn_basis (i : Fin 3) : ContinuousOn (fun t => w.basis t i) (Icc 0 T) := by
  intro t ht
  obtain ⟨hk, ha, hp⟩ := w.preceding_data t ht
  have h := hasDerivWithinAt_movingFrame ht (w.B t) (w.trace_zero t ht)
    hk ha hp (w.preceding_vector t ht)
    (by simpa only [affineWaveAmplitudeOperator_apply] using w.preceding_amplitude t ht)
  fin_cases i
  · exact h.1.continuousWithinAt
  · exact h.2.1.continuousWithinAt
  · exact h.2.2.1.continuousWithinAt

/-- The gradient of a window is a continuous function of time on `[0, T]`. The wave equations
over it therefore have solutions on the whole window. -/
theorem continuousOn_gradient : ContinuousOn w.gradient (Icc 0 T) := by
  have hkp := HasDerivWithinAt.continuousOn w.preceding_vector
  have hap := HasDerivWithinAt.continuousOn w.preceding_amplitude
  have hs : ContinuousOn w.shearRatio (Icc 0 T) :=
    (hkp.norm.mul hap.norm).div_const _
  have hrank : ContinuousOn (fun t => InnerProductSpace.rankOne ℝ (w.basis t 1) (w.basis t 0))
      (Icc 0 T) :=
    ((InnerProductSpace.rankOne ℝ).continuous.comp_continuousOn
      (w.continuousOn_basis 1)).clm_apply (w.continuousOn_basis 0)
  have hShear := (hs.const_mul S).smul hrank
  exact (w.older_continuous.add hShear).add w.error_continuous

/-- The normalized affine wave exists with the transverse growing seed of (2.9).

For every window and every `scale ≠ 0` there are a wave vector `k` and an amplitude `a` on
`[0, T]` with `k(0) = scale E₃(0)` and `a(0) = -E₁(0)/S + E₂(0)`, which solve `k' = -Mᵀ k` and
the amplitude equation of (2.1) over the gradient `M` of the window, and which are nonzero and
perpendicular at every time. The initial amplitude is the growing polarization of Lemma 2.5: in
the coordinates (2.3) it is `(U, V) = (1, 1)`. This is the wave whose growth and couplings
`exists_growingWave_log_and_coupling_comparison` estimates. The proof applies
`affineWave_exists_Icc`, the existence of solutions of the wave equations over a continuous
gradient, to initial data that are nonzero and perpendicular because the frame is orthonormal. -/
theorem exists_growingWave (hscale : scale ≠ 0) :
    ∃ k a : ℝ → Space,
      k 0 = scale • w.basis 0 2 ∧ a 0 = (-S⁻¹) • w.basis 0 0 + w.basis 0 1 ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt k (-((w.gradient t).adjoint (k t))) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T,
        HasDerivWithinAt a (affineWaveAmplitudeOperator (w.gradient t) (k t) (a t)) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, k t ≠ 0 ∧ a t ≠ 0 ∧ ⟪k t, a t⟫_ℝ = 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, by linarith [w.timeLower]⟩
  have he := w.orthonormal_basis h0
  have hinner := orthonormal_iff_ite.mp he
  have hk : w.basis 0 2 ≠ 0 := by
    have h := he.norm_eq_one 2
    intro hzero
    rw [hzero, norm_zero] at h
    norm_num at h
  have ha : (-S⁻¹) • w.basis 0 0 + w.basis 0 1 ≠ 0 := by
    have h : ⟪w.basis 0 1, (-S⁻¹) • w.basis 0 0 + w.basis 0 1⟫_ℝ = 1 := by
      simp [inner_add_right, real_inner_smul_right, hinner, he.norm_eq_one]
    intro hzero
    rw [hzero, inner_zero_right] at h
    norm_num at h
  have hperp : ⟪scale • w.basis 0 2, (-S⁻¹) • w.basis 0 0 + w.basis 0 1⟫_ℝ = 0 := by
    simp [real_inner_smul_left, real_inner_smul_right, inner_add_right, hinner]
  obtain ⟨k, a, hk0, ha0, hk', ha', hprop⟩ :=
    affineWave_exists_Icc h0 w.continuousOn_gradient (smul_ne_zero hscale hk) ha hperp
  exact ⟨k, a, hk0, ha0, hk', fun t ht => by
    simpa only [affineWaveAmplitudeOperator_apply] using ha' t ht, hprop⟩

private theorem rate_error_small (w : AmplificationWindow T ε S δ) : T * δ ≤ 1 := by
  have hT : 1 ≤ T := by linarith [w.timeLower]
  have hpow : T ≤ T ^ 6 := by
    simpa only [pow_one] using pow_le_pow_right₀ hT (show 1 ≤ (6 : ℕ) by decide)
  nlinarith only [w.smallness, mul_le_mul_of_nonneg_right hpow w.errorNonnegative]

/-- The wave vector estimate of Lemma 2.3 on a window. Let `k` solve `k' = -Mᵀ k` on `[0, T]`
over the gradient `M` of the window, with `k(0) = scale E₃(0)` and `scale ≠ 0`. Then at every time
`t` of `[0, T]` its scaled coordinates satisfy `|X - x| + |Q + ε t| + |Z - 1| ≤ 120 δ T⁶`, where
`x = ε t²/2`, and `120 δ T⁶ ≤ 1/2`. Every later estimate on the window starts from this bound.
It is `moving_waveVector_polynomial_error` applied to the fields of the window. -/
theorem wave_comparison {k : ℝ → Space} (hscale : scale ≠ 0)
    (hk0 : k 0 = scale • w.basis 0 2)
    (hk : ∀ t ∈ Icc 0 T, HasDerivWithinAt k (-((w.gradient t).adjoint (k t))) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |X w.basis k scale t - ReferenceRiccati.x ε t| +
      |Q w.basis k scale S t + ε * t| + |Z w.basis k scale t - 1| ≤ 120 * δ * T ^ 6 ∧
      120 * δ * T ^ 6 ≤ 1 / 2 :=
  moving_waveVector_polynomial_error w.ratioPositive.le (w.ratioSmall.trans (by norm_num))
    w.timeLower w.errorNonnegative hscale w.shearLower w.smallness w.trace_zero w.preceding_data
    w.preceding_vector (fun t ht => by
      simpa only [affineWaveAmplitudeOperator_apply] using w.preceding_amplitude t ht)
    hk hk0 w.older_bound w.error_bound w.third_coupling t ht

/-- The size of the wave vector on a window. For a wave vector as in `wave_comparison`, at every
time of `[0, T]`: `1/2 ≤ Z ≤ 3/2`, `|X| ≤ T²`, `|Q| ≤ T` and `m = X² + Q²/S² + Z² ≥ 1/4`. So `Z`
does not vanish and the amplitude coordinates `(U, V)` of (2.3) are defined on the whole window.
The amplitude estimates and the vorticity bound of the limit use these inequalities. The proof
combines `wave_comparison` with the sizes of the reference values `x ≤ T²/2` and `ε t ≤ T/2`. -/
theorem wave_geometry {k : ℝ → Space} (hscale : scale ≠ 0)
    (hk0 : k 0 = scale • w.basis 0 2)
    (hk : ∀ t ∈ Icc 0 T, HasDerivWithinAt k (-((w.gradient t).adjoint (k t))) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    1 / 2 ≤ Z w.basis k scale t ∧ Z w.basis k scale t ≤ 3 / 2 ∧
      |X w.basis k scale t| ≤ T ^ 2 ∧ |Q w.basis k scale S t| ≤ T ∧
      1 / 4 ≤ normFactor (X w.basis k scale t) (Q w.basis k scale S t) (Z w.basis k scale t) S := by
  obtain ⟨hclose, hsmall⟩ := w.wave_comparison hscale hk0 hk ht
  exact waveVector_coordinate_bounds w.ratioPositive.le w.ratioSmall w.timeLower ht (hclose.trans hsmall)

/-- For a wave vector as in `wave_comparison`, the error operator `𝓔(τ)` of the window is a
continuous function of time on `[0, T]`. Continuity is needed to integrate the error along the
window. -/
theorem continuousOn_matrixError {k : ℝ → Space} (hscale : scale ≠ 0)
    (hk0 : k 0 = scale • w.basis 0 2)
    (hk : ∀ t ∈ Icc 0 T, HasDerivWithinAt k (-((w.gradient t).adjoint (k t))) (Icc 0 T) t) :
    ContinuousOn (w.matrixError k scale) (Icc 0 T) := by
  have hkC := HasDerivWithinAt.continuousOn hk
  have hinner (i : Fin 3) : ContinuousOn (fun t => ⟪w.basis t i, k t⟫_ℝ) (Icc 0 T) :=
    (w.continuousOn_basis i).inner hkC
  exact continuousOn_errorOperator (by linarith [w.shearLower])
    (fun t ht => (show 0 < Z w.basis k scale t by linarith [(w.wave_geometry hscale hk0 hk ht).1]).ne')
    (fun i j => (w.continuousOn_basis i).inner (w.older_continuous.clm_apply (w.continuousOn_basis j)))
    (fun i j => (w.continuousOn_basis i).inner (w.continuousOn_gradient.clm_apply (w.continuousOn_basis j)))
    ((hinner 0).div_const _) (((hinner 1).const_mul S).div_const _) ((hinner 2).div_const _)

/-- The bounds in Lemma 2.3 come from one matrix path, shared by all amplitudes.

There are a constant `C ≥ 0` and an exponent `p`, the same for all windows, such that for every
window and every wave vector `k` with `k(0) = scale E₃(0)`, `scale ≠ 0` and `k' = -Mᵀ k` on
`[0, T]`, the error operator satisfies `‖𝓔(τ)‖ ≤ C T^p δ` at every time of `[0, T]`. This is the
bound `sup |𝓔| ≤ C T^C δ` of Lemma 2.3. The comparison of the growing wave with the reference
solution and the bound for all other amplitude vectors both integrate it over the window. The
proof applies `errorOperator_le_on_normalized_window` at each time, with the wave vector bound
of `wave_comparison` and the bound `|σratio - 1| ≤ 2 T δ` of `strengthRatio_bound`. -/
theorem matrixError_polynomial_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ {T ε S δ scale : ℝ}
      (w : AmplificationWindow T ε S δ) {k : ℝ → Space}, scale ≠ 0 →
      k 0 = scale • w.basis 0 2 →
      (∀ t ∈ Icc 0 T,
        HasDerivWithinAt k (-((w.gradient t).adjoint (k t))) (Icc 0 T) t) →
      ∀ t ∈ Icc 0 T, ‖w.matrixError k scale t‖ ≤ C * T ^ p * δ := by
  obtain ⟨C, hC, p, hbound⟩ := errorOperator_le_on_normalized_window
  refine ⟨C, hC, p, ?_⟩
  intro T ε S δ scale w k hscale hk0 hk t ht
  have hstrength := strengthRatio_bound w.rate_error_small w.trace_zero w.preceding_data
    w.preceding_vector (fun t ht => by
      simpa only [affineWaveAmplitudeOperator_apply] using w.preceding_amplitude t ht) w.older_bound t ht
  obtain ⟨hclose, hsmall⟩ := w.wave_comparison hscale hk0 hk ht
  exact hbound (w.orthonormal_basis ht) (w.B t) (w.E t) w.timeLower ht.1 ht.2
    w.ratioPositive.le (w.ratioSmall.trans (by norm_num)) w.shearLower w.inverseShear
    w.errorNonnegative hsmall hclose (w.older_bound t ht) (w.error_bound t ht)
    (w.first_coupling t ht) (w.third_coupling t ht) hstrength

/-- The equations of Lemma 2.3 for the scaled amplitudes on a window. Let `k` be a wave vector as
in `wave_comparison`, and let `a` solve the amplitude equation of (2.1) over the gradient of the
window on `[0, T]`. At every time `t` of `[0, T]` at which `a` is perpendicular to `k`, the
coordinates `u = U`, `v = V` of (2.3) satisfy `u' = -2 ε t x s² u + s² (1 - ε x) v + (R (u, v))₁`
and `v' = u + (R (u, v))₂`, where `R = matrixError k scale t` and `x`, `s` are the reference
quantities. Without `R` this is the reference system (2.6). The statement holds for every
amplitude vector with the same `R`, which is how the growing wave and all other transverse
solutions are compared with the reference system. The proof is `moving_amplitude_perturbed`,
with `Z ≠ 0` from `wave_geometry`. -/
theorem raw_amplitude_equations {k a : ℝ → Space} (hscale : scale ≠ 0)
    (hk0 : k 0 = scale • w.basis 0 2)
    (hk : ∀ t ∈ Icc 0 T, HasDerivWithinAt k (-((w.gradient t).adjoint (k t))) (Icc 0 T) t)
    (ha : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt a (affineWaveAmplitudeOperator (w.gradient t) (k t) (a t)) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hperp : ⟪k t, a t⟫_ℝ = 0) :
    let u := U w.basis a S
    let v := V w.basis a
    let R := w.matrixError k scale t
    HasDerivWithinAt u (-ReferenceRiccati.damping ε t * u t +
      ReferenceRiccati.driving ε t * v t + (R (u t, v t)).1) (Icc 0 T) t ∧
    HasDerivWithinAt v (u t + (R (u t, v t)).2) (Icc 0 T) t := by
  obtain ⟨hpK, hpA, hp⟩ := w.preceding_data t ht
  have hZ : Z w.basis k scale t ≠ 0 := (show 0 < Z w.basis k scale t by
    linarith [(w.wave_geometry hscale hk0 hk ht).1]).ne'
  exact moving_amplitude_perturbed ht hscale (by linarith [w.shearLower])
    (w.trace_zero t ht) hpK hpA hp (w.preceding_vector t ht)
    (by simpa only [affineWaveAmplitudeOperator_apply] using w.preceding_amplitude t ht)
    hZ hperp (by simpa only [affineWaveAmplitudeOperator_apply, gradient] using ha t ht)

end AmplificationWindow

end

end TorusEuler.MovingWaveVector
