/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Original.Amplification.NextFrame.Quantitative
import Euler.Original.Amplification.NextFrame.Renewal
public import Euler.Original.Amplification.Frame.RaySystem
import Mathlib.Algebra.Order.Star.Real

/-!
# Compression at the target ray

This is the compression estimate (4.11) of Claim 2 of Proposition 4.1 in the Euler paper. At
the target the new direction `p2` is close to the ray `(P, εQ, N)`, and the shear part of
`p2 · M p2` equals `H ε Q P / D`, which is negative because `QP ≤ -c √β x³`.
`Euler.PacketTargetCompression.target_compression_bound` checks that the common smallness
condition `1000000 K e Θ^40 ≤ 1`, together with the ray estimate (4.18) with constant
`800 e Θ^5`, gives a positive denominator `D` and the bound `H ε Q P / D ≤ -(H ε)/(10 t)`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 4.1 and 4.3; Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

noncomputable section

section

open Set

namespace Euler.PacketTargetCompression

open Real Euler.PacketRay Euler.PacketFrameRenewal Euler.PacketFrameQuantitative

/-- Under the common smallness condition `1000000 K e Θ^40 ≤ 1` and the ray estimate with
constant `800 e Θ^5`, the ray denominator is positive and the shear part of the compression is
at most `-(H ε)/(10 t)`. -/
theorem target_compression_bound
    {β t Θ K e ε H P Q N : ℝ}
    (hβ : 0 < β) (hβupper : β ≤ 1) (ht : 0 < t) (htΘ : t ≤ Θ)
    (hΘ : 1 ≤ Θ) (hK : 1 ≤ K) (hε : 0 ≤ ε) (hεe : ε ≤ e) (hH : 0 ≤ H)
    (hsmall : 1000000 * K * e * Θ ^ 40 ≤ 1) (hscale : 1 ≤ β * t ^ 2)
    (hP : |P - β * t ^ 2| ≤ 800 * e * Θ ^ 5)
    (hQ : |Q + 2 * β * t| ≤ 800 * e * Θ ^ 5)
    (hN : |N - 1| ≤ 800 * e * Θ ^ 5) :
    0 < rayDenominator ε P Q N ∧
      H * ε * Q * P / rayDenominator ε P Q N ≤ -(H * ε) / (10 * t) := by
  have he : 0 ≤ e := by linarith
  let ρ := 800 * e * Θ ^ 5
  let M := K * e * Θ ^ 40
  have hΘpos : 0 < Θ := by linarith
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hMb : 1000000 * M ≤ 1 := by dsimp [M]; nlinarith only [hsmall]
  have hp (n : ℕ) (hn : n ≤ 40) : e * Θ ^ n ≤ M := scaled_power_le hΘ hK he hn
  have hρsmall : ρ ≤ 1 / 2 := by
    have hh := hp 5 (by decide)
    dsimp [ρ]
    nlinarith only [hh, hMb]
  have hρΘ : ρ * Θ ≤ 1 := by
    have hh := hp 6 (by decide)
    dsimp [ρ]
    nlinarith only [hh, hMb]
  have hβtΘ : 1 ≤ β * t * Θ := by
    have hh := mul_le_mul_of_nonneg_left htΘ (mul_nonneg hβ.le ht.le)
    nlinarith only [hh, hscale]
  have hρQ : ρ ≤ β * t := by
    apply (mul_le_mul_iff_right₀ hΘpos).mp
    nlinarith only [hρΘ, hβtΘ]
  have hQ₀ : |-2 * β * t| ≤ 2 * Θ ^ 2 := (ideal_ray_bounds hβ.le hβupper ht.le htΘ hΘ).2
  have hQabs : |Q| ≤ 3 * Θ ^ 2 := by
    have hh : |Q| ≤ |Q + 2 * β * t| + |-2 * β * t| := by
      simpa using abs_add_le (Q + 2 * β * t) (-2 * β * t)
    have hΘ2 : 1 ≤ Θ ^ 2 := one_le_pow₀ hΘ
    change |Q + 2 * β * t| ≤ ρ at hQ
    nlinarith only [hh, hQ, hQ₀, hρsmall, hΘ2]
  have hεQ : |ε * Q| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hε]
    have hh := mul_le_mul hεe hQabs (abs_nonneg Q) he
    have hm := hp 2 (by decide)
    nlinarith only [hh, hm, hMb]
  have hPpos : 0 < P := by
    have hh := (abs_le.mp hP).1
    change ρ ≤ 1 / 2 at hρsmall
    dsimp [ρ] at hρsmall
    nlinarith only [hh, hρsmall, hscale]
  have hDpos : 0 < rayDenominator ε P Q N := by
    unfold rayDenominator
    positivity
  exact ⟨hDpos, perturbed_target_compression hβ ht hε hH hscale hρsmall hρQ hP hQ hN hεQ⟩

end Euler.PacketTargetCompression

end

end
