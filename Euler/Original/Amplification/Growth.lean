/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Original.Amplification.Growth.Ideal

public import Euler.Original.Amplification.Frame.NormBounds

/-!
# Growth of the ideal velocity at the target

§4.4 of the paper: the growth of the ideal velocity, carried to the target time.
Let `Z = V_λ` solve the flux equation (4.21), `(DZ')' = 2(1 - βP₀)Z` with `D = 1 + P₀²`,
`P₀ = βτ²` and `β = σ²`, with `Z(0) = 1` and `Z'(0) = λ ≥ 0`. The comparison with `cosh(τ/√2)`
gives the amplification (4.22), `Z(x = 1) ≥ exp(b₀/√β)` with `b₀ = 1/4`, and the inversion
`ρ = 1/x` of §4.4 shows that `x Z` keeps increasing beyond `x = 1`. Together they give
`exp(1/(4σ)) ≤ Θ Z(T)` at every scaled time `T ∈ [1/σ, Θ]`, in particular at the target
`τ_tar = x_tar/σ` (`scalarODE_target_exp_le`).

The key lemma is `physical_target_exponential_lower`. If at the scaled time `T` the ray has
`N ≥ 1/2` and the scaled velocity has `|V/Z - 1| ≤ 1/2`, then the size `|r||w|` at the physical
time `t₀ + (ε/a)T` is positive and `s₀ exp(1/(4σ)) ≤ 4Θ |r||w|`. At the target this is the growth
of `A_tar` behind Claims 3 and 4 of Proposition 4.1, the fields `target_positive` and
`target_growth` of `PhysicalGeometryConclusion`. The hypotheses on `N` and `V` are supplied by
(4.18) of §4.3 and the relative estimate (4.28) of §4.5. `ratio_bound_from_target_growth` turns
the growth into the exponential smallness of a quotient by `A_tar`: the bound
`α ≤ P^c e^{-b x_prev}` of Claim 4, and the history part of (4.12).

## Main results

* `scalarODE_target_exp_le`: `exp(1/(4σ)) ≤ Θ Z(T)` for `1/σ ≤ T ≤ Θ`.
* `physical_target_exponential_lower`: `|r||w| > 0` and `s₀ exp(1/(4σ)) ≤ 4Θ |r||w|` at the
  scaled time `T`.
* `ratio_bound_from_target_growth`: a quotient by the target size is at most
  `(4Θ bound/s₀) exp(-x)`.

## Layout

* `Euler.Amplification.Growth.Existence`: global solutions and a fundamental system of (4.21).
* `Euler.Amplification.Growth.Ideal`: growth up to `x = 1`, `V_λ ≥ cosh(τ/√2)` and the
  amplification (4.22); the Riccati bound on `V_λ'/V_λ` and the stationary branch `μ` of (4.23).
* `Euler.Amplification.Growth.Inversion`: the inversion `ρ = 1/x`, `f(ρ) = V(1/ρ)/ρ`, the Riccati
  equation (4.23) and the direction estimate (4.24).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 4.3 to 4.5; Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

noncomputable section


namespace Euler.PacketMovingFrame

open Set Real Euler.PacketGrowth InnerProductSpace

/-- A solution of (4.21) with `Z 0 = 1` and `Z₁ 0 ≥ 0` satisfies `exp (1/(4σ)) ≤ Θ Z(T)` at any
time `T` with `1/σ ≤ T ≤ Θ`: the amplification (4.22) at `x = 1`, with `b₀ = 1/4`, followed by
the growth of `x Z` after the inversion `ρ = 1/x` of §4.4. -/
private theorem scalarODE_target_exp_le {σ T Θ : ℝ} {Z Z₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4) (hTtarget : 1 / σ ≤ T) (hTΘ : T ≤ Θ)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (σ ^ 2 * s ^ 2) ^ 2) * Z₁ s)
      (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0) :
    exp (1/(4*σ)) ≤ Θ*Z T := by
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity : 0 < 1/σ) hTtarget
  have hx : 1 ≤ σ*T := by
    have hh := (div_le_iff₀ hσ).mp hTtarget
    nlinarith only [hh]
  have hxpos : 0 < σ*T := by positivity
  have hgrowth := scalarODE_endpoint_exponential (sq_pos_of_pos hσ)
    (by nlinarith only [hσ, hσsmall] : σ^2 ≤ 1/16)
    (fun t ht ↦ hZ t ht.1) (fun t ht ↦ hfluxZ t ht.1) hZ0 hZ₁0
  rw [sqrt_sq hσ.le] at hgrowth
  have hpost := scalarODE_post_inversion_lower hσ hσsmall hZ hfluxZ hZ0 hZ₁0 (σ*T) hx
  rw [mul_div_cancel_left₀ T (ne_of_gt hσ)] at hpost
  have hraw : exp (1/(4*σ)) ≤ (σ*T)*Z T := by
    have hh := (div_le_iff₀ hxpos).mp hpost.1
    nlinarith only [hgrowth, hh]
  have hcoeff : σ*T ≤ Θ := by nlinarith
  exact hraw.trans (mul_le_mul_of_nonneg_right hcoeff hpost.2.le)

/-- The growth of the target size (§4.4, (4.22)). Let `Z` solve (4.21) with `Z(0) = 1` and
`Z'(0) ≥ 0`, and let `T ∈ [1/σ, Θ]`. If at the scaled time `T` the scaled ray has `N ≥ 1/2` and the
scaled velocity has `|V/Z(T) - 1| ≤ 1/2`, then the size `|r||w|` at the physical time
`t₀ + (ε/a)T` is positive and at least `s₀ exp(1/(4σ))/(4Θ)`. At `T = τ_tar` this is the growth of
`A_tar` used for Claims 3 and 4 of Proposition 4.1. -/
theorem physical_target_exponential_lower (m v r w : ℝ → ℝ^3)
    {s₀ t₀ a ε σ T Θ : ℝ} {Z Z₁ : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hε : ε ≠ 0) (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4)
    (hTtarget : 1 / σ ≤ T) (hTΘ : T ≤ Θ)
    (hm : m (physicalTime t₀ a ε T) ≠ 0) (hv : v (physicalTime t₀ a ε T) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε T), v (physicalTime t₀ a ε T)⟫_ℝ = 0)
    (hN : 1 / 2 ≤ scaledRay m v r s₀ t₀ a ε T 2)
    (hV : |scaledVelocity m v w t₀ a ε T 1 / Z T - 1| ≤ 1 / 2)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (σ ^ 2 * s ^ 2) ^ 2) * Z₁ s)
      (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0) :
    0 < ‖r (physicalTime t₀ a ε T)‖*‖w (physicalTime t₀ a ε T)‖ ∧
      s₀*exp (1/(4*σ)) ≤ 4*Θ*(‖r (physicalTime t₀ a ε T)‖*‖w (physicalTime t₀ a ε T)‖) := by
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity : 0 < 1/σ) hTtarget
  have hΘpos : 0 < Θ := hTpos.trans_le hTΘ
  have hZpos := scalarODE_global_positive hσ hσsmall hZ hfluxZ hZ0 hZ₁0 T hTpos.le
  have hVlower : Z T/2 ≤ scaledVelocity m v w t₀ a ε T 1 := by
    have hh := (abs_le.mp hV).1
    have hr : 1/2 ≤ scaledVelocity m v w t₀ a ε T 1/Z T := by linarith only [hh]
    have hb := (le_div_iff₀ hZpos).mp hr
    nlinarith only [hb]
  have hVpos : 0 < scaledVelocity m v w t₀ a ε T 1 := by linarith only [hVlower, hZpos]
  have hsize := physical_size_ge_second m v r w hs₀ hε hm hv hmv hN hVpos.le
  have hsizepos : 0 < ‖r (physicalTime t₀ a ε T)‖*‖w (physicalTime t₀ a ε T)‖ :=
    lt_of_lt_of_le (by positivity) hsize
  have hexp := scalarODE_target_exp_le hσ hσsmall hTtarget hTΘ hZ hfluxZ hZ0 hZ₁0
  have h1 := mul_le_mul_of_nonneg_left hexp hs₀.le
  have h2 := mul_le_mul_of_nonneg_left hVlower (show 0 ≤ 2*s₀*Θ by positivity)
  have h3 := mul_le_mul_of_nonneg_left hsize (show 0 ≤ 4*Θ by positivity)
  exact ⟨hsizepos, by nlinarith only [h1, h2, h3]⟩

/-- Division by a growing target size. If `s₀ exp(x) ≤ 4Θ A` and `0 ≤ value ≤ bound`, then `A > 0`
and `value/A ≤ (4Θ bound/s₀) exp(-x)`. Applied with `A = A_tar` and `x = 1/(4σ)`, it gives the
bound `α ≤ P^c e^{-b x_prev}` of Claim 4 and the history part of (4.12). -/
theorem ratio_bound_from_target_growth {s₀ Θ x target value bound : ℝ}
    (hs₀ : 0 < s₀) (hΘ : 0 < Θ) (hbound : 0 ≤ bound) (hvalue : value ≤ bound)
    (hgrowth : s₀ * exp x ≤ 4 * Θ * target) :
    0 < target ∧ value/target ≤ (4*Θ*bound/s₀)*exp (-x) := by
  have hleft : 0 < s₀*exp x := mul_pos hs₀ (exp_pos x)
  have htarget : 0 < target := by nlinarith
  have hexp : exp x*exp (-x) = 1 := by rw [← exp_add]; simp
  have hscaled : s₀ ≤ 4*Θ*target*exp (-x) := by
    have hh := mul_le_mul_of_nonneg_right hgrowth (exp_pos (-x)).le
    simpa only [mul_assoc, hexp, mul_one] using hh
  have hb : bound ≤ ((4*Θ*bound/s₀)*exp (-x))*target := by
    calc
      bound = (bound/s₀)*s₀ := by field_simp
      _ ≤ (bound/s₀)*(4*Θ*target*exp (-x)) :=
        mul_le_mul_of_nonneg_left hscaled (div_nonneg hbound hs₀.le)
      _ = _ := by ring
  exact ⟨htarget, (div_le_iff₀ htarget).mpr (hvalue.trans hb)⟩

end Euler.PacketMovingFrame
