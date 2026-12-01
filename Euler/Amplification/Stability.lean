/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Amplification.NextFrame.Quantitative
public import Euler.Amplification.NextFrame.PhysicalVectors

/-!
# Stability relative to the growing solution and the pressure sign

§4.5 of the paper, stability relative to the growing solution, gives the pressure sign (4.9) of
Claim 1 of Proposition 4.1: `m · Mv > 0` for `τ ≥ 1` at every label.

The exact scaled components (4.16) are compared with the ideal solution `V_λ` of (4.21). The
Wronskian identity (4.25) gives `V_λ = V₀(1 + λI)` of (4.26), the formula (4.27) gives the ideal
propagator bound `‖Φ₀(t, s)‖ ≤ CΘ⁸ V₀(t)/V₀(s)`, and Duhamel's formula with the coefficient error
of §4.3 gives the relative estimate (4.28), `|U - U_λ| + |V - V_λ| ≤ C e Θ²⁹ (1 + λ) V₀`. For
`τ ≥ 1` this yields `V > 0` and `r = U/V = r_λ + O(eΘ²⁹)`, so the pressure numerator
`J = (m · Mv)/(s₀ a)` satisfies (4.29), `J/V = P₀ + β + Q₀ r_λ + O(eΘ³³)` with `β = σ²`. The
leading term is at least `β`, and the horizon condition `1 ≤ σΘ` with the smallness hypothesis
`10⁶ K e Θ⁴⁰ ≤ 1` (`PhysicalGeometryData.small`, in place of (4.5)) makes the error at most `β/2`.

The key lemma is `physical_pressure_positive`: at a scaled time `τ ∈ [1, Θ]`, with the ray within
`800 e Θ⁵` of the ideal ray (4.18), the velocity ratio `U/V` within `10 K e Θ²⁹` of `-Z'/Z`, and
the coefficients within `3e` of the ideal ones, `m · Mv ≥ s₀ a V β/2 > 0`. It gives the field
`positive_pressure` of `PhysicalGeometryConclusion`, with the inputs supplied by
`physical_family_amplification_and_size`. `controlled_pressure_ratio_lower` is the same bound for
the scaled numerator `J/V`.

## Main results

* `controlled_pressure_ratio_lower`: `J/V ≥ β/2` near the ideal ray and velocity ratio.
* `physical_pressure_positive`: the pressure sign (4.9) for the physical ray and velocity.

## Layout

* `Euler.Amplification.Stability.Consequences`: `V > 0`, `V/V_λ = 1 + O(eΘ²⁹)` and
  `r = r_λ + O(eΘ²⁹)` from (4.28) and (4.26); the error in (4.29); the numerators of (4.30).
* `Euler.Amplification.Stability.Early`: the scalar comparison behind (4.12) on `0 ≤ τ ≤ 1`.
* `Euler.Amplification.Stability.EarlyPhysical`: the sizes (4.12) of Claim 3 after activation,
  for `0 ≤ τ ≤ 1`, at every label (`early_physical_size_suppression`).
* `Euler.Amplification.Stability.Family`: the ray, velocity and size estimates uniformly over the
  labels of a packet (`physical_family_amplification_and_size`).
* `Stability/Neighbor/` (`Controlled`, `Physical`, `Stability`): the relative estimate (4.28) for
  neighboring labels, whose initial data differ from the central ones by at most `e`.
* `Euler.Amplification.Stability.Perturbation`: a forced solution of (4.21) relative to the
  growing solution, the scalar form of (4.28).
* `Euler.Amplification.Stability.Propagator`: the propagator bound `40Θ⁸ F(t)/F(s)` for velocity
  states close to the ideal system.
* `Euler.Amplification.Growth.NormalForm`: the scalar inputs, proved in the Liouville normal form
  of (4.21): the slope comparison (4.26) with the constant `0.625`, and the comparison of the
  upper rate with a solution, which replaces the ideal propagator bound that the paper derives
  from (4.27).
* `Euler.Amplification.Stability.WithinRay`: a ray with generator close to (4.17) stays close to
  the ideal ray.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 4.3 and 4.5; Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

noncomputable section


namespace Euler.PacketMovingFrame

open Euler.PacketRay Euler.PacketGrowth Euler.PacketFrameStability Euler.PacketFrameQuantitative
  InnerProductSpace

/-- The estimate (4.29) and its sign (§4.5). Near the ideal ray, within `800eΘ⁵`, with the
velocity ratio `r` within `10KeΘ²⁹` of `−Z′/Z` and the velocity matrix within `3e` of the ideal
one, the scaled pressure numerator `J/V` is at least `σ²/2 = β/2` for `1 ≤ τ ≤ Θ`. -/
theorem controlled_pressure_ratio_lower
    {A : Fin 3 → Fin 3 → ℝ} {σ Θ K e τ P Q N r : ℝ} {Z Z₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4) (hK : 1 ≤ K) (he : 0 ≤ e)
    (hσΘ : 1 ≤ σ * Θ) (hτ : 1 ≤ τ) (hτΘ : τ ≤ Θ) (hsmall : 1000000 * K * e * Θ ^ 40 ≤ 1)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (σ ^ 2 * s ^ 2) ^ 2) * Z₁ s)
      (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0)
    (hP : |P - σ ^ 2 * τ ^ 2| ≤ 800 * e * Θ ^ 5)
    (hQ : |Q - (-2 * σ ^ 2 * τ)| ≤ 800 * e * Θ ^ 5)
    (hN : |N - 1| ≤ 800 * e * Θ ^ 5)
    (hratio : |r + Z₁ τ / Z τ| ≤ 10 * (K * e * Θ ^ 29))
    (hA : ∀ i j, |A i j - idealVelocityEntry (σ ^ 2) i j| ≤ 3 * e) :
    σ^2/2 ≤ velocityNumerator A P Q N r 1 (velocityThird P Q N r 1) := by
  have hΘ : 1 ≤ Θ := by linarith
  let ρ := 800*e*Θ^5
  let η := K*e*Θ^29
  let j := 147*e*Θ^4+1600*e*Θ^5
  have hΘpos : 0 < Θ := by linarith only [hΘ]
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hτ0 : 0 ≤ τ := by linarith only [hτ]
  have hσ2 : σ^2 ≤ 1 := by nlinarith only [hσ, hσsmall]
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hη0 : 0 ≤ η := by dsimp [η]; positivity
  have hj : 0 ≤ j := by dsimp [j]; positivity
  have hρ : ρ ≤ 1/2 := by
    have hp := scaled_power_le hΘ hK he (by decide : 5 ≤ 40)
    dsimp [ρ]
    nlinarith only [hp, hsmall]
  have hη : η ≤ 1/2 := by
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ (by decide : 29 ≤ 40))
      (mul_nonneg hK0 he)
    dsimp [η]
    nlinarith only [hp, hsmall]
  obtain ⟨hP₀, hQ₀⟩ := ideal_ray_bounds (sq_nonneg σ) hσ2 hτ0 hτΘ hΘ
  obtain ⟨_, hp, hq, hn, hw, _, _⟩ := geometric_bounds (ε := 0) (U := r) (V := 1)
    hΘ hρ0 hρ hP₀ hQ₀ hP hQ hN
  have hβ : |σ^2| ≤ 1 := by simpa only [abs_of_nonneg (sq_nonneg σ)] using hσ2
  have hJ : |velocityNumerator A P Q N r 1 (velocityThird P Q N r 1)-
      ((σ^2*τ^2+σ^2)*1+(-2*σ^2*τ)*r)| ≤ j*(|r|+|1|) := by
    have hh := velocity_numerator_error hΘ hρ0 (show 0 ≤ 3*e by positivity)
      hβ hA hp hq hn hP hQ hN hw
    dsimp [j, ρ] at *
    nlinarith only [hh]
  have hslope := scalarODE_primary_logderivative_bound hσ hσsmall hZ hfluxZ hZ0 hZ₁0 τ hτ
  have hr₀ : |-Z₁ τ/Z τ| ≤ 4 := by simpa only [neg_div, abs_neg] using hslope
  have hr' : |r/1-(-Z₁ τ/Z τ)| ≤ 10*η := by grind
  have herr := pressure_ratio_error hΘ hη hj (by norm_num : (0:ℝ) < 1) hQ₀ hr₀ hr' hJ
  simp only [div_one] at herr
  have herrorSmall : 10*j+20*Θ^2*η ≤ σ^2/2 := by
    have hp6 := scaled_power_le hΘ hK he (by decide : 6 ≤ 40)
    have hp7 := scaled_power_le hΘ hK he (by decide : 7 ≤ 40)
    have hp33 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ (by decide : 33 ≤ 40))
      (mul_nonneg hK0 he)
    have hs : (10*j+20*Θ^2*η)*Θ^2 ≤ 1/2 := by linarith
    have hστ : 1 ≤ σ^2*Θ^2 := by
      have hh := mul_le_mul hσΘ hσΘ (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ σ*Θ)
      nlinarith only [hh]
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hΘpos)).mp
    nlinarith only [hs, hστ]
  have hZpos := scalarODE_global_positive hZ hfluxZ hZ0 hZ₁0 τ hτ0
  have hnum := scalarODE_ideal_numerator_positive hσ hσsmall hZ hfluxZ hZ0 hZ₁0 τ hτ0
  have hideal : σ^2 ≤ σ^2*τ^2+σ^2+(-2*σ^2*τ)*(-Z₁ τ/Z τ) := by
    apply (mul_le_mul_iff_right₀ hZpos).mp
    have hz : Z τ ≠ 0 := ne_of_gt hZpos
    have hid : (σ^2*τ^2+σ^2+(-2*σ^2*τ)*(-Z₁ τ/Z τ))*Z τ =
        (σ^2*τ^2+σ^2)*Z τ+2*σ^2*τ*Z₁ τ := by field_simp
    nlinarith only [hid, hnum]
  linarith only [(abs_le.mp herr).1, herrorSmall, hideal]

/-- The pressure sign (4.9) of Claim 1 of Proposition 4.1 (§4.5). At a scaled time `τ ∈ [1, Θ]`,
if the scaled ray is within `800 e Θ⁵` of the ideal ray `(βτ², -2βτ, 1)` of (4.17), the scaled
velocity has `V > 0` and `U/V` within `10 K e Θ²⁹` of `-Z'/Z` for a solution `Z` of (4.21), and
the coefficient matrix is within `3e` of the ideal one, then
`m · Mv = ⟪r, M w⟫ ≥ s₀ a V β/2 > 0`, with `β = σ²`. -/
theorem physical_pressure_positive (M : ℝ^3 →L[ℝ] ℝ^3) (m v r w : ℝ → ℝ^3)
    {s₀ t₀ a ε τ σ Θ K e : ℝ} {Z Z₁ : ℝ → ℝ}
    (ha : 0 < a) (hs₀ : 0 < s₀) (hε : 0 < ε)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ), v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hrw : ⟪r (physicalTime t₀ a ε τ), w (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hV : 0 < scaledVelocity m v w t₀ a ε τ 1)
    (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4) (hK : 1 ≤ K) (he : 0 ≤ e)
    (hσΘ : 1 ≤ σ * Θ) (hτ : 1 ≤ τ) (hτΘ : τ ≤ Θ) (hsmall : 1000000 * K * e * Θ ^ 40 ≤ 1)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (σ ^ 2 * s ^ 2) ^ 2) * Z₁ s)
      (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0)
    (hP : |scaledRay m v r s₀ t₀ a ε τ 0 - σ ^ 2 * τ ^ 2| ≤ 800 * e * Θ ^ 5)
    (hQ : |scaledRay m v r s₀ t₀ a ε τ 1 - (-2 * σ ^ 2 * τ)| ≤ 800 * e * Θ ^ 5)
    (hN : |scaledRay m v r s₀ t₀ a ε τ 2 - 1| ≤ 800 * e * Θ ^ 5)
    (hratio : |scaledVelocity m v w t₀ a ε τ 0 / scaledVelocity m v w t₀ a ε τ 1 + Z₁ τ / Z τ|
      ≤ 10 * (K * e * Θ ^ 29))
    (hA : ∀ i j, |scaledAction M m v a ε (physicalTime t₀ a ε τ) i j -
      idealVelocityEntry (σ ^ 2) i j| ≤ 3 * e) :
    s₀*a*scaledVelocity m v w t₀ a ε τ 1*(σ^2/2) ≤
        ⟪r (physicalTime t₀ a ε τ), M (w (physicalTime t₀ a ε τ))⟫_ℝ ∧
      0 < ⟪r (physicalTime t₀ a ε τ), M (w (physicalTime t₀ a ε τ))⟫_ℝ := by
  have hΘ : 1 ≤ Θ := by linarith
  let R := scaledRay m v r s₀ t₀ a ε τ
  let V := scaledVelocity m v w t₀ a ε τ
  have hp := scaled_power_le hΘ hK he (by decide : 5 ≤ 40)
  have hρ : 800*e*Θ^5 ≤ 1/2 := by nlinarith only [hp, hsmall]
  have hNne : R 2 ≠ 0 := by
    have hh := (abs_le.mp hN).1
    change -(800*e*Θ^5) ≤ R 2-1 at hh
    linarith only [hh, hρ]
  have hpair := scaled_pairing_zero m v r w (ne_of_gt hs₀) (ne_of_gt hε) hm hv hmv hrw
  have hthird := thirdRatio_of_pairing R V hNne (ne_of_gt hV) hpair
  have hj := controlled_pressure_ratio_lower hσ hσsmall hK he hσΘ hτ hτΘ hsmall
    hZ hfluxZ hZ0 hZ₁0 hP hQ hN hratio hA
  rw [← hthird] at hj
  have hid := physical_pressure_ratio M m v r w (ne_of_gt ha) (ne_of_gt hs₀) (ne_of_gt hε)
    hm hv hmv (ne_of_gt hV)
  rw [hid]
  have hc : 0 < s₀*a*V 1 := mul_pos (mul_pos hs₀ ha) hV
  exact ⟨mul_le_mul_of_nonneg_left hj hc.le, mul_pos hc (lt_of_lt_of_le (by positivity) hj)⟩

end Euler.PacketMovingFrame
