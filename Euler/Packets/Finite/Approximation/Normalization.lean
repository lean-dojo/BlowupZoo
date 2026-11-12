/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Tail.Normalization
import Euler.Packets.Finite.Bounds.FrequencyBounds

/-!
# Inverse-frame normalization of the finite approximation

Multiplying the finite approximation by the inverse frame and by the
frequency keeps its normalized word bound. The resulting amplitude
`multiplierCost (C₁+C₂+1)` does not depend on the truncation length.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.CoefficientBudget

open Euler.PacketProfileRecursion Euler.ParameterWordGevrey Euler.PacketFiniteFrequency

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {C : CoefficientData P T O}
  (BC : CoefficientBudget C) {raw : VectorField} (G : Field P T raw)

/-- The inverse-frame case of the normalized approximation bound: `k F⁻¹ G`
has word amplitude `multiplierCost (C₁+C₂+1)`, independent of the truncation
length. -/
theorem normalized_approximation_bound {R k B C₁ C₂ : ℝ}
    (hG : G.WordBound 6 R (k⁻¹ * C₁ + (k⁻¹) ^ 2 * C₂ + 2 * B * (k⁻¹ * B) ^ 3) 0)
    (hR : 0 ≤ R) (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)
    (hk : 4 ≤ k) (hB0 : 0 ≤ B) (hB : B ≤ k ^ (1 / 100 : ℝ))
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ((C.inverse.multiply G).smul k).WordBound 6 R (BC.multiplierCost*(C₁+C₂+1)) 0 := by
  have hk0 : 0 ≤ k := by linarith
  have hA : 0 ≤ k⁻¹*C₁+(k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3 := by positivity
  have h := BC.normalized_inverse_bound G hG hA hRc k hk0
  have hb4 := fourth_power_le_frequency k B (by linarith) hB0 hB
  have hs := mul_le_mul_of_nonneg_left (normalized_low_high_le k B C₁ C₂ (by linarith) hC₂ hb4)
    BC.multiplierCost_nonneg
  have he : k*BC.multiplierCost*(k⁻¹*C₁+(k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3) =
      BC.multiplierCost*(k*(k⁻¹*C₁+(k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3)) := by ring
  exact h.mono_amplitude hR (he.trans_le hs)

end Euler.PacketCylinderField.CoefficientBudget
