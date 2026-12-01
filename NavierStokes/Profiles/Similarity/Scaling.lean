/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The carrier frequency

The carrier frequency of (7.2) is the integer `k = ⌈ε^{-1/2}⌉`. Rounding up changes `k√ε` by
at most `√ε`, so `1 ≤ k√ε ≤ 1 + √ε`, and for `0 < ε ≤ 1` the viscous coefficient `εk²`
of (7.5) satisfies `1 ≤ εk² ≤ 4`: viscosity stays of order one in the pulse equation, as stated
after (7.2). Equivalently `√ε/2 ≤ 1/k ≤ √ε`.

## Main definitions

* `carrierFrequency`: the carrier frequency `k` of (7.2).

## Main results

* `carrier_frequency_sqrt_bounds`: `1 ≤ k√ε ≤ 1 + √ε`.
* `order_one_viscosity`: `1 ≤ εk² ≤ 4`.
* `reciprocal_frequency_bounds`: `√ε/2 ≤ 1/k ≤ √ε`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 7.1: the carrier frequency of equation (7.2), and the bound `1 ≤ εk² ≤ 4` in the proof of
  Lemma 7.1.
-/

public section

noncomputable section

namespace NavierStokes.Scaling

/-- The carrier frequency `k = ⌈ε^{-1/2}⌉` of (7.2). -/
def carrierFrequency (ε : ℝ) : ℕ := ⌈ε ^ (-(1 / 2 : ℝ))⌉₊

/-- `1 ≤ k√ε ≤ 1 + √ε`: rounding up changes `k√ε` by at most `√ε`. -/
theorem carrier_frequency_sqrt_bounds {ε : ℝ} (hε : 0 < ε) :
    1 ≤ (carrierFrequency ε : ℝ) * Real.sqrt ε ∧
      (carrierFrequency ε : ℝ) * Real.sqrt ε ≤ 1 + Real.sqrt ε := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hc : ε ^ (-(1 / 2 : ℝ)) * Real.sqrt ε = 1 := by cas
  have hl := mul_le_mul_of_nonneg_right (Nat.le_ceil (ε ^ (-(1 / 2 : ℝ)))) hs.le
  have hu := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hε (-(1 / 2 : ℝ))).le).le hs.le
  rw [hc] at hl
  rw [add_mul, hc, one_mul] at hu
  exact ⟨hl, hu⟩

/-- `k > 0`. -/
theorem carrier_frequency_pos {ε : ℝ} (hε : 0 < ε) :
    0 < (carrierFrequency ε : ℝ) :=
  pos_of_mul_pos_left ((carrier_frequency_sqrt_bounds hε).1.trans_lt' one_pos)
    (Real.sqrt_nonneg ε)

/-- `1 ≤ εk² ≤ (1 + √ε)² ≤ 4` for `0 < ε ≤ 1`, the bound used in the proof of Lemma 7.1. -/
theorem order_one_viscosity {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    1 ≤ ε * (carrierFrequency ε : ℝ) ^ 2 ∧
      ε * (carrierFrequency ε : ℝ) ^ 2 ≤ (1 + Real.sqrt ε) ^ 2 ∧
      (1 + Real.sqrt ε) ^ 2 ≤ 4 := by
  obtain ⟨hl, hu⟩ := carrier_frequency_sqrt_bounds hε
  have heq : ε * (carrierFrequency ε : ℝ) ^ 2 = ((carrierFrequency ε : ℝ) * Real.sqrt ε) ^ 2 := by
    cas
  have hs : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε₁
  rw [heq]
  exact ⟨one_le_pow₀ hl, pow_le_pow_left₀ (zero_le_one.trans hl) hu 2,
    by nlinarith [Real.sqrt_nonneg ε]⟩

/-- `√ε/2 ≤ 1/k ≤ √ε` for `0 < ε ≤ 1`. -/
theorem reciprocal_frequency_bounds {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    Real.sqrt ε / 2 ≤ 1 / (carrierFrequency ε : ℝ) ∧
      1 / (carrierFrequency ε : ℝ) ≤ Real.sqrt ε := by
  obtain ⟨hl, hu⟩ := carrier_frequency_sqrt_bounds hε
  have hk := carrier_frequency_pos hε
  have hs : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε₁
  constructor
  · apply (le_div_iff₀ hk).mpr
    nlinarith
  · apply (div_le_iff₀ hk).mpr
    nlinarith
end NavierStokes.Scaling
