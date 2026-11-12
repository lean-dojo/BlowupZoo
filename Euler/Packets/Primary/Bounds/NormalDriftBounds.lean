/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Budgets.BoundTransfer
import Euler.Packets.Cylinder.Budgets.CoefficientBounds

public import Euler.Packets.Grades.Forcing.RemainderBounds
import CAS.CEGA

/-!
# Normal drift of the primary

The primary velocity is tangent to the phase fronts, `m · v = 0` (§3.2). After the inverse frame
is applied the normal component of the primary vanishes, so the normal drift of grade one is
controlled by the size of the normal alone. The two lemmas bound the normal projection and the
normalized normal under `‖m‖ ≤ 1`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Euler.PacketPointJets Euler.PacketProfileRecursion Euler.PacketTimeProfile
  Euler.PacketCoarseMajorant Euler.ParameterWordGevrey

/-- The normal component map along `m` has operator norm at most `‖m‖`. -/
theorem normalComponentMap_norm_le (m : ℝ^3) : ‖normalComponentMap m‖ ≤ ‖m‖ :=
  (normalComponentMap.le_of_opNorm_le normalComponentMap_norm m).trans_eq (one_mul _)

namespace ProfileRegularity

variable {P T : ℝ} [Fact (0 < P)] {N : ℕ} {a : ℕ → Profile} {support : Set ℝ^3}
  (hT : 0 < T) (G : ∀ i, i ≤ N → ProfileRegularity P T hT.le support (a i))
  {S : Scales (Icc (0 : ℝ) T)} {R : ℝ}
  (hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) S R i)
  (hR : 1 ≤ R) (ha : a 0 = 0) (hb : (a 1).mean = 0) (hN : 1 ≤ N)
  {O : Operators} {C : CoefficientData P T O} (BC : CoefficientBudget C)
  (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)

include hG hR ha hb hN hRc

/-- If the primary is tangent to `m` and `‖m‖ ≤ 1`, the normal component of the normalized
velocity has a word bound with radius `4R` and amplitude
`multiplierCost·(fixedVelocityGradeCost R H₀ 2 + 2)/k`. -/
theorem normalizedNormal_bound (m : ℝ^3) (hm : ‖m‖ ≤ 1)
    (htan : ∀ (t : Icc (0 : ℝ) T) x θ,
      inner ℝ m (O.inverseFrame (t, (x, θ)) ((a 1).high (t, (x, θ)))) = 0)
    (k : ℝ) (hk : 4 ≤ k) (hbase : tailBase R S.H0 BC.termCost N ≤ k ^ (1 / 100 : ℝ)) :
    (((C.inverse.multiply (velocityField hT G k⁻¹)).smul k).map (normalComponentMap m)).WordBound
      6 (4*R) (BC.multiplierCost*(fixedVelocityGradeCost R S.H0 2+2)/k) 0 := by
  have hk0 : 0 < k := by linarith
  have hA : 0 ≤ BC.multiplierCost*(fixedVelocityGradeCost R S.H0 2+2)/k :=
    div_nonneg (mul_nonneg BC.multiplierCost_nonneg
      (by have := fixedVelocityGradeCost_nonneg R S.H0 (zero_le_one.trans hR) 2; linarith)) hk0.le
  have hE :=
      (normalizedRemainder_bound hT G hG hR ha hb hN BC hRc k hk hbase).map (normalComponentMap m)
  have hE' := hE.mono_amplitude (by linarith : 0 ≤ 4*R)
    ((mul_le_mul_of_nonneg_right ((normalComponentMap_norm_le m).trans hm) hA).trans_eq (one_mul _))
  apply hE'.of_raw_eq
      (((C.inverse.multiply (velocityField hT G k⁻¹)).smul k).map (normalComponentMap m))
  intro t x θ
  have hz : normalComponentMap m (O.inverseFrame (t, (x, θ)) ((a 1).high (t, (x, θ))))=0 := by cas
  change normalComponentMap m (k • O.inverseFrame (t, (x, θ))
      (fieldSum (N+1) k⁻¹ (assembledVelocity N a) (t, (x, θ)))) =
    normalComponentMap m (k • O.inverseFrame (t, (x, θ))
      (fieldSum (N+1) k⁻¹ (assembledVelocity N a) (t, (x, θ))-k⁻¹ • (a 1).high (t, (x, θ))))
  simp only [map_smul, map_sub, hz, smul_zero, sub_zero]

end ProfileRegularity
end Euler.PacketCylinderField
