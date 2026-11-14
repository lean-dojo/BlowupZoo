/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Finite.Bounds.FrequencyBounds

public import Euler.Packets.Finite.Approximation.Normalization

/-!
# Inverse-frequency normalization under matrix coefficients

A fixed smooth matrix coefficient keeps the inverse-frequency normalization
of the finite packet. The cost is explicit and does not depend on the
frequency, because the frequency guard `B ≤ k^(1/100)` gives `B⁴ ≤ k`.
The same bound covers the time derivative of the inverse frame.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.1 and 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section


namespace Euler.PacketCylinderField.Coefficient

open Euler.PacketProfileRecursion Euler.ParameterWordGevrey Euler.PacketFiniteFrequency
  Euler.MeanCoefficients Euler.Gevrey
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)]
  {coef : Euler.PacketPointJets.Domain → ℝ^3 →L[ℝ] ℝ^3}
  (K : Coefficient T coef) {raw : VectorField} (G : Field P T raw)

/-- A smooth matrix coefficient `K` with Gevrey constant `C` keeps the
inverse-frequency normalization: if `G` has word amplitude `k⁻¹C₁ + k⁻²C₂ +
2B(k⁻¹B)³` with `B ≤ k^(1/100)`, then `k K G` has amplitude `3 A (C₁+C₂+1)`,
with `A` the Sobolev coefficient amplitude of `K`. -/
theorem normalized_approximation_bound (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hK : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath K.path) a‖ ≤ C * majorant Rc 0 n)
    {R k B C₁ C₂ : ℝ}
    (hG : G.WordBound 6 R (k⁻¹ * C₁ + (k⁻¹) ^ 2 * C₂ + 2 * B * (k⁻¹ * B) ^ 3) 0)
    (hR : 0 ≤ R) (hKR : sobolevCoefficientRadius (Fin 4) Rc ≤ R)
    (hk : 4 ≤ k) (hB0 : 0 ≤ B) (hB : B ≤ k ^ (1 / 100 : ℝ))
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ((K.multiply G).smul k).WordBound 6 R
      ((3*sobolevCoefficientAmplitude (Fin 4) 6 Rc C)*(C₁+C₂+1)) 0 := by
  have hk0 : 0 ≤ k := by linarith
  have hA : 0 ≤ k⁻¹*C₁+(k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3 := by positivity
  have h := (hG.multiply K Rc C hRc hC hA hKR hK).smul k
  rw [abs_of_nonneg hk0] at h
  have hc : 0 ≤ 3*sobolevCoefficientAmplitude (Fin 4) 6 Rc C :=
    mul_nonneg (by norm_num) (sobolevCoefficientAmplitude_nonneg 6 Rc C hRc hC)
  have hb4 := fourth_power_le_frequency k B (by linarith) hB0 hB
  have hs := mul_le_mul_of_nonneg_left (normalized_low_high_le k B C₁ C₂ (by linarith) hC₂ hb4) hc
  exact h.mono_amplitude hR (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hs)

end Euler.PacketCylinderField.Coefficient
