/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Budgets.LinearTerm
import Euler.Packets.Tail.Exponential

/-!
# Inverse-frame normalization of the tail

Multiplying by the inverse frame and by the frequency keeps the
exponentially small residual estimate, at the cost of one multiplier cost
that the frequency guard absorbs.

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

open Euler.PacketProfileRecursion Euler.ParameterWordGevrey

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {C : CoefficientData P T O}
  (BC : CoefficientBudget C) {raw : VectorField} (G : Field P T raw)

/-- Multiplying by the inverse frame and by `k` scales a word amplitude by
`k` times the multiplier cost. -/
theorem normalized_inverse_bound {R A : ℝ} {d : ℕ}
    (hG : G.WordBound 6 R A d) (hA : 0 ≤ A)
    (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R) (k : ℝ) (hk : 0 ≤ k) :
    ((C.inverse.multiply G).smul k).WordBound 6 R (k*BC.multiplierCost*A) d := by
  have h := (hG.multiply C.inverse BC.Rc BC.amplitude BC.Rc_nonneg BC.amplitude_nonneg
    hA hRc BC.inverse_bound).smul k
  simpa only [abs_of_nonneg hk, multiplierCost, mul_assoc] using h

/-- The inverse-frame normalized tail has word amplitude `k^(-7X/10)` once
`N ≥ X - 1`. -/
theorem normalized_tail_exponential {R B k X : ℝ} (N : ℕ)
    (hG : G.WordBound 6 R (2 * B * (k⁻¹ * B) ^ (N + 1)) 0)
    (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)
    (hR : 0 ≤ R) (hk : 4 ≤ k) (hB0 : 0 ≤ B)
    (hB : B ≤ k ^ (1 / 100 : ℝ)) (hC : BC.multiplierCost ≤ k ^ (1 / 100 : ℝ))
    (hX : 6 ≤ X) (hN : X - 1 ≤ (N : ℝ)) :
    ((C.inverse.multiply G).smul k).WordBound 6 R
      (Real.exp (-(7/10)*X*Real.log k)) 0 := by
  have hk0 : 0 ≤ k := by linarith
  have hA : 0 ≤ 2*B*(k⁻¹*B)^(N+1) :=
    mul_nonneg (mul_nonneg (by norm_num) hB0) (pow_nonneg (mul_nonneg (inv_nonneg.mpr hk0) hB0) _)
  have h := BC.normalized_inverse_bound G hG hA hRc k hk0
  have he : k*BC.multiplierCost*(2*B*(k⁻¹*B)^(N+1)) =
      2*BC.multiplierCost*k*B*(B/k)^(N+1) := by rw [div_eq_mul_inv]; ring
  rw [he] at h
  exact h.mono_amplitude hR (Euler.PacketTailBound.normalized_tail_exponential
    k B BC.multiplierCost X hk hB0 BC.multiplierCost_nonneg hB hC N hX hN)

end Euler.PacketCylinderField.CoefficientBudget
