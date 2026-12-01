/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Base.Packet.UniformCosts
public import Euler.Construction.Scales.BaseGuardScales

/-!
# Frequency cost of the first packet

For the first-packet scales `T = baseHorizon J X`, `δ = X⁻¹⁰¹⁰` and shear `X¹⁰⁰⁰`, the size
parameter is at most `(7 + K)·X¹⁰¹⁰`. So the output cost of the first packet is at most
`firstFrequencyConstant·X^firstFrequencyPower`, with coefficient and exponent independent of `J` and
`X`. If `firstFrequencyPower < D·θ/100`, this cost is eventually below `smallPower (X^D)`, which is
the frequency guard `P_{J−1}^Q ≤ k_{J−1}^{θ/100}` of §5.2 of the paper with `k_{J−1} = X^D`.

## Main definitions

* `firstFrequencyConstant`: the coefficient `frequencyConstant·(7 + K)^frequencyPower` of the
  first-packet frequency cost
* `firstFrequencyPower`: the exponent `1010·frequencyPower` of the first-packet frequency cost

## Main results

* `firstParameterSize_le_monomial`: at the first-packet scales the size parameter is at most
  `(7 + K)·X¹⁰¹⁰`
* `first_frequency_cost_bound`: the first-packet output cost is at most
  `firstFrequencyConstant·X^firstFrequencyPower`
* `first_frequency_guard_eventually`: if `firstFrequencyPower < D·θ/100`, then for all large `X` the
  first-packet output cost is at most `smallPower (X^D)`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 15.1.
-/

public section

noncomputable section

namespace Euler.BaseDatum

open Real Filter Euler.PacketBaseGuardScales Euler.PacketUniformSource Euler.PacketSourceFrequency

/-- At the first-packet scales the size parameter is at most `(7 + K)·X¹⁰¹⁰`. -/
private theorem firstParameterSize_le_monomial (J : ℕ) (hJ : 1 ≤ J) (X : ℝ) (hX : 1 ≤ X) :
    firstParameterSize (baseHorizon J X) (X^(-1010 : ℝ)) (X^1000) ≤
      (7+solutionLabelConstant)*X^1010 := by
  have hX0 := zero_le_one.trans hX
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hden : 1 ≤ 6*(J : ℝ)^2 := by nlinarith
  have hi : (6*(J : ℝ)^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden
  have hT : (baseHorizon J X)⁻¹ ≤ X^498 := by
    unfold baseHorizon
    rw [mul_inv_rev,Real.rpow_neg hX0,inv_inv]
    norm_num only [Real.rpow_ofNat]
    exact (mul_le_mul_of_nonneg_left hi (pow_nonneg hX0 498)).trans_eq (mul_one _)
  have hd : (X^(-1010 : ℝ))⁻¹=X^1010 := by
    rw [Real.rpow_neg hX0,inv_inv]
    norm_num only [Real.rpow_ofNat]
  have ht : X^498 ≤ X^1010 := pow_le_pow_right₀ hX (by norm_num)
  have hh : X^1000 ≤ X^1010 := pow_le_pow_right₀ hX (by norm_num)
  have hK := one_le_solutionLabelConstant
  have hone : (1 : ℝ) ≤ X^1010 := one_le_pow₀ hX
  have hc : 4+solutionLabelConstant ≤ (4+solutionLabelConstant)*X^1010 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hone
        (by linarith : 0 ≤ 4+solutionLabelConstant)
  unfold firstParameterSize
  rw [hd]
  nlinarith only [hT.trans ht,hh,hc]

/-- The coefficient `frequencyConstant·(7 + K)^frequencyPower` of the first-packet frequency
cost. -/
def firstFrequencyConstant : ℝ := frequencyConstant*(7+solutionLabelConstant)^frequencyPower
/-- The exponent `1010·frequencyPower` of the first-packet frequency cost. -/
def firstFrequencyPower : ℕ := 1010*frequencyPower

/-- The first-packet output cost is at most `firstFrequencyConstant·X^firstFrequencyPower`. -/
private theorem first_frequency_cost_bound (J : ℕ) (hJ : 1 ≤ J) (X : ℝ) (hX : 1 ≤ X) :
    Euler.PacketInitializedOutputCost.uniformConstant*
      (profileEnvelope (firstParameterSize (baseHorizon J X) (X^(-1010 : ℝ)) (X^1000)))^
        Euler.PacketInitializedOutputCost.uniformPower ≤
          firstFrequencyConstant*X^firstFrequencyPower := by
  have hXpos := zero_lt_one.trans_le hX
  have hp := (firstParameterSize_bounds (baseHorizon J X) (X^(-1010 : ℝ)) (X^1000)
    (baseHorizon_pos J hJ hXpos) (Real.rpow_pos_of_pos hXpos _) (pow_nonneg hXpos.le _)).1
  apply (frequency_bound _ hp).trans
  calc
    _ ≤ frequencyConstant*((7+solutionLabelConstant)*X^1010)^frequencyPower := by
      apply mul_le_mul_of_nonneg_left _ frequencyConstant_pos.le
      exact pow_le_pow_left₀ (zero_le_one.trans hp) (firstParameterSize_le_monomial J hJ X hX) _
    _ = _ := by
      unfold firstFrequencyConstant firstFrequencyPower
      rw [mul_pow,← pow_mul]
      ring

/-- If `firstFrequencyPower < D·θ/100`, then for all large `X` the first-packet output cost is at
most `smallPower (X^D)`. The threshold depends only on the base exponent, not on a parent or
on a later stage. -/
theorem first_frequency_guard_eventually (J : ℕ) (hJ : 1 ≤ J) (D : ℕ)
    (hD : (firstFrequencyPower : ℝ) < (D : ℝ) * (theta / 100)) :
    ∀ᶠ X : ℝ in atTop,
      Euler.PacketInitializedOutputCost.uniformConstant*
        (profileEnvelope (firstParameterSize (baseHorizon J X) (X^(-1010 : ℝ)) (X^1000)))^
          Euler.PacketInitializedOutputCost.uniformPower ≤ smallPower (X^D) := by
  have hgap : 0 < (D : ℝ)*(theta/100)-(firstFrequencyPower : ℝ) := sub_pos.mpr hD
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (_root_.tendsto_rpow_atTop hgap).eventually_ge_atTop firstFrequencyConstant] with X hX hC
  have hXp := zero_lt_one.trans_le hX
  apply (first_frequency_cost_bound J hJ X hX).trans
  calc
    _ ≤ X^((D : ℝ)*(theta/100)-(firstFrequencyPower : ℝ))*X^firstFrequencyPower :=
      mul_le_mul_of_nonneg_right hC (pow_nonneg hXp.le _)
    _ = X^((D : ℝ)*(theta/100)) := by
      rw [← Real.rpow_natCast X firstFrequencyPower,← Real.rpow_add hXp]
      congr 1
      ring
    _ = smallPower (X^D) := by
      unfold smallPower
      rw [Real.rpow_mul hXp.le,Real.rpow_natCast]

end Euler.BaseDatum
