/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Tail.Exponential

/-!
# Frequency guards for the finite remainder

The frequency guard `B ≤ k^(1/100)` gives `B⁴ ≤ k`. With it, the finite
geometric remainder `k⁻¹C₁ + k⁻²C₂ + 2B(k⁻¹B)³` becomes a fixed polynomial
bound after normalization by `k`, and the high-order part is `O(k⁻²)`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

namespace Euler.PacketFiniteFrequency


/-- The frequency guard `B ≤ k^(1/100)` gives `B⁴ ≤ k` for `k ≥ 1`. -/
theorem fourth_power_le_frequency (k B : ℝ) (hk : 1 ≤ k) (hB0 : 0 ≤ B)
    (hB : B ≤ k ^ (1 / 100 : ℝ)) : B^4 ≤ k := by
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  calc
    _ ≤ (k^(1/100 : ℝ))^4 := pow_le_pow_left₀ hB0 hB 4
    _ = k^((1/100 : ℝ)*4) := (Real.rpow_mul_natCast hk0 _ _).symm
    _ ≤ k^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
    _ = k := Real.rpow_one k

/-- With `B⁴ ≤ k`, the normalized remainder `k(k⁻¹C₁ + k⁻²C₂ + 2B(k⁻¹B)³)`
is at most `C₁ + C₂ + 1`. -/
theorem normalized_low_high_le (k B C₁ C₂ : ℝ) (hk : 2 ≤ k) (hC₂ : 0 ≤ C₂)
    (hB4 : B ^ 4 ≤ k) :
    k*(k⁻¹*C₁+(k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3) ≤ C₁+C₂+1 := by
  have hk0 : 0 < k := by linarith
  have he : k*(k⁻¹*C₁+(k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3) = C₁+C₂/k+2*B^4/k^2 := by grind
  have hc : C₂/k ≤ C₂ := (div_le_iff₀ hk0).mpr (by nlinarith)
  have ht : 2*B^4/k^2 ≤ 1 := (div_le_one (sq_pos_of_pos hk0)).mpr (by nlinarith)
  rw [he]
  linarith

/-- With `B⁴ ≤ k`, the high-order remainder `k⁻²C₂ + 2B(k⁻¹B)³` is at most
`(C₂+2)/k²`. -/
theorem remainder_low_high_le (k B C₂ : ℝ) (hk : 0 < k) (hB4 : B ^ 4 ≤ k) :
    (k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3 ≤ (C₂+2)/k^2 := by
  have he : (k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3 = (C₂+2*B^4/k)/k^2 := by ring
  have ht : 2*B^4/k ≤ 2 := (div_le_iff₀ hk).mpr (by nlinarith)
  rw [he]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg k)

end Euler.PacketFiniteFrequency
