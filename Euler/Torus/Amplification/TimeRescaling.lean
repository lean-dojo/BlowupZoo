/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/AmplificationTimeRescaling.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.MovingCoordinateWaveVector

/-!
# Rescaling the affine-wave equations to the time variable of Lemma 2.3

In the time `τ = r (t - t₀)`, measured in units of the growth time, every coefficient of the wave
equations is divided by `r`. `TorusEuler.MovingWaveVector.normalized_affineWave_derivatives`: if `k`
and `a` solve the two wave equations over `D` at the time `t₀ + τ/r`, then `k(t₀ + τ/r)` and
`a(t₀ + τ/r)` solve them in `τ` over `D/r`.
`TorusEuler.MovingWaveVector.normalized_newWave_derivatives` does the same for a new wave, whose
gradient `B + ap⊗kp + E` becomes `B/r + S (σ_♯/σ) E₂⊗E₁ + E/r`.
`TorusEuler.MovingWaveVector.PhysicalAmplification.toNormalized` uses the first and
`TorusEuler.MovingWaveVector.PhysicalAmplification.rescale_wave` the second.

## Motivation

Section 2.2 of the paper measures time in units of the growth time: `τ = r (t - t₀)` with
`r = √(2σν)`. Which equations do the wave vector and the amplitude solve as functions of `τ`,
and how are the coefficients in the time `τ` related to the physical ones? The proof of
Lemma 2.3 begins with this remark: every coefficient of the wave equations (2.1) and of the
frame equations (2.2) is a rate, so it is divided by `r`, which turns `B` into `B/r` and the
strength `σ_♯` into `S σ_♯/σ`. This module proves that step, and the two identities that
convert the normalized couplings back.

## The idea

If `f` has the derivative `d` at the time `t₀ + τ/r`, then `τ ↦ f(t₀ + τ/r)` has the derivative
`d/r` at `τ`. The right sides of the two wave equations are linear in the gradient `D`, so a
wave over `D` in the time `t` is a wave over `D/r` in the time `τ`. For the new wave the
gradient is `M = B + ap⊗kp + E`, and
`M/r = B/r + S (σ_♯/σ) E₂⊗E₁ + E/r` with `S = σ/r`, which is the operator
`TorusEuler.MovingWaveVector.strain` of the normalized equations. Since `r² = 2σν`, one has
`(σ/r)(1/r) = 1/(2ν)`. Hence `2S` times an entry of `B/r` is the entry of `B` divided by `ν`,
and `S ‖E/r‖ = ‖E‖/(2ν)`: these are the quantities that the error size (2.4) bounds.

## Main results

* **all** `TorusEuler.MovingWaveVector.normalized_affineWave_derivatives`: if `k` and `a`
  satisfy the two wave equations over `D` at the time `t₀ + τ/r`, with derivatives within a set
  `I`, then `τ ↦ k(t₀ + τ/r)` and `τ ↦ a(t₀ + τ/r)` satisfy them over `D/r` at `τ`, within any
  set `J` that the map `τ ↦ t₀ + τ/r` sends into `I`.
* **all** `TorusEuler.MovingWaveVector.normalized_newWave_derivatives`: for `r ≠ 0` and a
  preceding pair that is nonzero at `t₀` and at `t₀ + τ/r`, a new wave over
  `B + ap⊗kp + E` satisfies in the time `τ` the wave equations over
  `B/r + S (σ_♯/σ) E₂⊗E₁ + E/r`, written with the frame and the strength ratio of the preceding
  pair read in the time `τ`.
* **lemma** `TorusEuler.MovingWaveVector.mapsTo_amplificationTime_Icc`: for `r > 0` the map
  `τ ↦ t₀ + τ/r` sends `[0, T]` into `[t₀, t₀ + T/r]`.
* **lemma** `TorusEuler.MovingWaveVector.normalized_trace_zero`: if `B` has trace zero, so has
  `B/r`.
* **lemma** `TorusEuler.MovingWaveVector.normalized_coupling_entry`: for `r > 0`, `σ > 0`,
  `ν > 0` with `r² = 2σν`, `2 (σ/r)` times an entry of `B/r` in a frame equals the entry of `B`
  divided by `ν`.
* **lemma** `TorusEuler.MovingWaveVector.normalized_shear_error_norm`: under the same
  hypotheses, `(σ/r) ‖E/r‖ = ‖E‖/(2ν)`.

## Relations

The chain rule is `TorusEuler.MovingWaveVector.hasDerivWithinAt_normalized_time` and the identity
for `M/r` is `TorusEuler.MovingWaveVector.normalized_strain_eq`, both in
`Euler.Torus.Amplification.MovingCoordinateWaveVector`, where
`TorusEuler.MovingWaveVector.strain`, `TorusEuler.MovingWaveVector.frame` and
`TorusEuler.MovingWaveVector.strengthRatio` are defined.

`TorusEuler.MovingWaveVector.PhysicalAmplification.toNormalized` and
`TorusEuler.MovingWaveVector.PhysicalAmplification.rescale_wave`
(`Euler.Torus.Amplification.PhysicalAmplification`) use
`TorusEuler.MovingWaveVector.normalized_affineWave_derivatives`,
`TorusEuler.MovingWaveVector.normalized_newWave_derivatives` and
`TorusEuler.MovingWaveVector.normalized_trace_zero` to read the data of a step in the time `τ`.
`TorusEuler.MovingWaveVector.normalized_rates_of_physical_error`
(`Euler.Torus.Amplification.PhysicalBounds`) uses the two identities.
`Euler.Torus.Amplification.PhysicalGrowthPropagator` and
`Euler.Torus.Limit.InductiveStages` use
`TorusEuler.MovingWaveVector.mapsTo_amplificationTime_Icc` and
`TorusEuler.MovingWaveVector.normalized_affineWave_derivatives`.

## What stays open

The statements are made at one time and contain no estimate. The way back, from the time `τ` to the
physical time, is `TorusEuler.MovingWaveVector.physical_affineWave_derivatives` in
`Euler.Torus.Amplification.PhysicalAmplificationCrossing`. The relation `r² = 2σν` is a hypothesis
of the two identities; for the data of a step it is
`TorusEuler.MovingWaveVector.amplificationGrowthRate_sq`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace TorusEuler.MovingWaveVector

/-- The inverse clock sends the whole normalized time interval into the original interval: for
`r > 0` the map `τ ↦ t₀ + τ / r` sends `[0, T]` into `[t₀, t₀ + T / r]`. The statements about
derivatives within the normalized window are obtained through this inclusion. The proof is
monotonicity of division by `r`. -/
theorem mapsTo_amplificationTime_Icc {r t₀ T : ℝ} (hr : 0 < r) :
    MapsTo (fun τ => t₀ + τ / r) (Icc 0 T) (Icc t₀ (t₀ + T / r)) := by
  intro τ hτ
  exact ⟨le_add_of_nonneg_right (div_nonneg hτ.1 hr.le),
    add_le_add_right (div_le_div_of_nonneg_right hτ.2 hr.le) t₀⟩

/-- Both affine-wave equations retain their form in the normalized time,
with the strain divided by the growth rate. Precisely: let the map `τ ↦ t₀ + τ / r` send the
set `J` into the set `I`, and at the time `u = t₀ + τ / r` let `k' = -Dᵀ k` and
`a' = -D a + (2 k·D a / |k|²) k`, with derivatives within `I`. Then `τ ↦ k (t₀ + τ / r)` and
`τ ↦ a (t₀ + τ / r)` satisfy the same two equations at `τ` with `D / r` in the place of `D`,
with derivatives within `J`. This is the first remark of the proof of Lemma 2.3; it turns the
data of a step into the normalized window. The proof is the chain rule and the linearity of
both right sides in `D`. -/
theorem normalized_affineWave_derivatives {k a : ℝ → Space} {I J : Set ℝ}
    {D : Space →L[ℝ] Space} {r t₀ τ : ℝ}
    (hmap : MapsTo (fun t => t₀ + t / r) J I)
    (hk : HasDerivWithinAt k (-(D.adjoint (k (t₀ + τ / r)))) I (t₀ + τ / r))
    (ha : let u := t₀ + τ / r
      HasDerivWithinAt a (-(D (a u)) + (2 * ⟪k u, D (a u)⟫_ℝ / ‖k u‖ ^ 2) • k u) I u) :
    let u := t₀ + τ / r
    let D' := (1 / r) • D
    HasDerivWithinAt (fun t => k (t₀ + t / r)) (-(D'.adjoint (k u))) J τ ∧
      HasDerivWithinAt (fun t => a (t₀ + t / r))
        (-(D' (a u)) + (2 * ⟪k u, D' (a u)⟫_ℝ / ‖k u‖ ^ 2) • k u) J τ := by
  dsimp only
  refine ⟨(hasDerivWithinAt_normalized_time hmap hk).congr_deriv ?_,
    (hasDerivWithinAt_normalized_time hmap ha).congr_deriv ?_⟩
  · simp only [map_smul, smul_apply, smul_neg]
  · simp only [smul_apply, real_inner_smul_right, smul_add, smul_neg, smul_smul]
    congr 2
    ring

/-- The new wave in physical time solves the normalized equations with the
older strain, shear and error in the form used by the moving-coordinate lemmas. Precisely: let
`r ≠ 0`, let the preceding pair `(kp, ap)` be nonzero at `t₀` and at `u = t₀ + τ / r`, and let
`k` and `a` satisfy at `u` the two wave equations over `M = B + ap⊗kp + E`. Then, in the time
`τ`, they satisfy the two wave equations over `strain` built from the frame of the preceding
pair, `B / r`, `E / r`, the shear ratio `S = |kp t₀| |ap t₀| / r` and the strength ratio at
`τ`; this operator is `B/r + S (σ_♯/σ) E₂⊗E₁ + E/r`. So the wave of Section 2.2 is a solution
of the normalized system to which the comparison lemmas apply. The proof rewrites `M / r` with
`normalized_strain_eq` and applies `normalized_affineWave_derivatives`. -/
theorem normalized_newWave_derivatives {kp ap k a : ℝ → Space} {I J : Set ℝ}
    {B E : Space →L[ℝ] Space} {r t₀ τ : ℝ}
    (hr : r ≠ 0) (hmap : MapsTo (fun t => t₀ + t / r) J I)
    (hkp₀ : kp t₀ ≠ 0) (hap₀ : ap t₀ ≠ 0)
    (hkp : kp (t₀ + τ / r) ≠ 0) (hap : ap (t₀ + τ / r) ≠ 0)
    (hk : let u := t₀ + τ / r
      let M := B + InnerProductSpace.rankOne ℝ (ap u) (kp u) + E
      HasDerivWithinAt k (-(M.adjoint (k u))) I u)
    (ha : let u := t₀ + τ / r
      let M := B + InnerProductSpace.rankOne ℝ (ap u) (kp u) + E
      HasDerivWithinAt a (-(M (a u)) + (2 * ⟪k u, M (a u)⟫_ℝ / ‖k u‖ ^ 2) • k u) I u) :
    let u := t₀ + τ / r
    let kp' (t : ℝ) := kp (t₀ + t / r)
    let ap' (t : ℝ) := ap (t₀ + t / r)
    let S := (‖kp t₀‖ * ‖ap t₀‖) / r
    let M := strain (frame kp' ap' τ) ((1 / r) • B) ((1 / r) • E)
      S (strengthRatio kp' ap' τ)
    HasDerivWithinAt (fun t => k (t₀ + t / r)) (-(M.adjoint (k u))) J τ ∧
      HasDerivWithinAt (fun t => a (t₀ + t / r))
        (-(M (a u)) + (2 * ⟪k u, M (a u)⟫_ℝ / ‖k u‖ ^ 2) • k u) J τ := by
  let kp' (t : ℝ) := kp (t₀ + t / r)
  let ap' (t : ℝ) := ap (t₀ + t / r)
  have hkp₀' : kp' 0 ≠ 0 := by simpa [kp'] using hkp₀
  have hap₀' : ap' 0 ≠ 0 := by simpa [ap'] using hap₀
  have hM := normalized_strain_eq (kp := kp') (ap := ap') (B := B) (E := E) hr
    hkp₀' hap₀' (show kp' τ ≠ 0 from hkp) (show ap' τ ≠ 0 from hap)
  simp only [kp', ap', zero_div, add_zero] at hM
  dsimp only at hk ha ⊢
  rw [hM]
  exact normalized_affineWave_derivatives hmap hk ha

/-- Rescaling preserves the trace-free hypothesis of the preceding-frame equation: if `B` has
trace zero, so has `B / r`. The frame equations of Lemma 2.2 need a trace-free gradient, and
they are applied to `B / r`. The proof is linearity of the trace. -/
theorem normalized_trace_zero {B : Space →L[ℝ] Space} {r : ℝ}
    (hB : LinearMap.trace ℝ Space B.toLinearMap = 0) :
    LinearMap.trace ℝ Space (((1 / r) • B).toLinearMap) = 0 := by
  rw [ContinuousLinearMap.toLinearMap_smul, map_smul, hB, smul_zero]

private theorem shearScale_div_growth {r σ ν : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (hν : 0 < ν) (hr₂ : r ^ 2 = 2 * σ * ν) :
    (σ / r) * (1 / r) = 1 / (2 * ν) := by
  calc
    _ = σ / r ^ 2 := by field_simp
    _ = _ := by rw [hr₂]; field_simp

/-- The factor `2*S` converts a normalized strain entry into its ratio to `ν`: for `r > 0`,
`σ > 0`, `ν > 0` with `r ^ 2 = 2 * σ * ν`, every frame `e` and every pair of indices,
`2 * (σ / r)` times the entry of `B / r` equals the entry of `B` divided by `ν`. With
`S = σ / r` this is `2 S b₁₂ = B₁₂/ν` and `2 S b₃₂ = B₃₂/ν` in the proof of Lemma 2.3, so the
first two terms of the error size (2.4) bound the deviations of `2 S b₁₂` from one and of
`2 S b₃₂` from `ε`. The proof uses `(σ / r) (1 / r) = 1 / (2 ν)`. -/
theorem normalized_coupling_entry {r σ ν : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (hν : 0 < ν) (hr₂ : r ^ 2 = 2 * σ * ν) (e : Fin 3 → Space)
    (B : Space →L[ℝ] Space) (i j : Fin 3) :
    2 * (σ / r) * entry e ((1 / r) • B) i j = entry e B i j / ν := by
  rw [entry, smul_apply, real_inner_smul_right, ← mul_assoc, mul_assoc 2,
    shearScale_div_growth hr hσ hν hr₂, entry]
  field_simp

/-- The normalized matrix error with one factor of shear has norm
`‖E‖ / (2*ν)`, the coefficient size used in Lemma 2.3. Precisely: for `r > 0`, `σ > 0`, `ν > 0`
with `r ^ 2 = 2 * σ * ν`, `(σ / r) * ‖E / r‖ = ‖E‖ / (2 * ν)`. In the coordinates (2.3) the error
`E` enters the equations with one factor `S = σ / r`, so the last term of the error size (2.4)
bounds its contribution. The proof uses `(σ / r) (1 / r) = 1 / (2 ν)`. -/
theorem normalized_shear_error_norm {r σ ν : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (hν : 0 < ν) (hr₂ : r ^ 2 = 2 * σ * ν) (E : Space →L[ℝ] Space) :
    (σ / r) * ‖(1 / r) • E‖ = ‖E‖ / (2 * ν) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← mul_assoc,
    shearScale_div_growth hr hσ hν hr₂, one_div_mul_eq_div]

end TorusEuler.MovingWaveVector
