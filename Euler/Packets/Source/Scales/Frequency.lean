/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Correction.Scalar
public import Euler.Packets.Tail.Base

/-!
# The expansion length and the frequency guards

The expansion (3.34) is truncated at `N_k = ⌊k^ϑ⌋` with `ϑ = 10⁻⁶`, and (3.12) and (3.41) require
the fixed packet costs to be dominated by small powers of `k`. The power `k^{ϑ/100}` absorbs the
fixed costs. `N_k` is comparable to `k^ϑ`, and the tail base of the correction stays below
`k^{1/100}`. The two correction guards of §3.6 follow once finitely many fixed costs lie below
`k^{ϑ/100}`. Any finite list of such costs is eventually below it as `k → ∞`.

## Main definitions

* `truncation`: the expansion length `N_k = ⌊k^ϑ⌋`.
* `smallPower`: the power `k^{ϑ/100}` that absorbs the fixed costs.

## Main results

* `truncation_bounds`: `k^ϑ - 1 ≤ N_k ≤ k^ϑ` and `N_k ≥ 1`.
* `tailBase_frequency`: the tail base at `N_k` is at most `k^{1/100}`.
* `correction_guards`: the residual and radius guards of the correction.
* `fixed_costs_eventually`: finitely many fixed costs are eventually below `k^{ϑ/100}`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.PacketSourceFrequency

open Real Filter Euler.PacketCoarseMajorant Euler.PacketCorrectionScalar

/-- The exponent `ϑ = 10⁻⁶` of (3.12). -/
@[expose] def theta : ℝ := 1/1000000
/-- The expansion scale `k^ϑ`. -/
@[expose] def expansion (k : ℝ) : ℝ := k^theta
/-- The expansion length `N_k = ⌊k^ϑ⌋` of (3.34). -/
@[expose] def truncation (k : ℝ) : ℕ := Nat.floor (expansion k)
/-- The power `k^{ϑ/100}` used to absorb fixed costs. -/
@[expose] def smallPower (k : ℝ) : ℝ := k^(theta/100)

/-- `k^ϑ` is positive for `k > 0`. -/
private theorem expansion_pos (k : ℝ) (hk : 0 < k) : 0 < expansion k :=
  Real.rpow_pos_of_pos hk _

/-- For `k ≥ 1`, `N_k ≥ 1` and `k^ϑ - 1 ≤ N_k ≤ k^ϑ`. -/
theorem truncation_bounds (k : ℝ) (hk : 1 ≤ k) :
    1 ≤ truncation k ∧ expansion k-1 ≤ (truncation k : ℝ) ∧
      (truncation k : ℝ) ≤ expansion k := by
  have hx : 1 ≤ expansion k := Real.one_le_rpow hk (by norm_num [theta])
  exact ⟨(Nat.one_le_floor_iff _).mpr hx, (Nat.sub_one_lt_floor _).le,
    Nat.floor_le (zero_le_one.trans hx)⟩

/-- `k^{ϑ/100} ≤ k^ϑ` for `k ≥ 1`. -/
private theorem smallPower_le_expansion (k : ℝ) (hk : 1 ≤ k) : smallPower k ≤ expansion k :=
  Real.rpow_le_rpow_of_exponent_le hk (by norm_num [theta])

/-- `k^{ϑ/100} ≤ k` for `k ≥ 1`. -/
private theorem smallPower_le_frequency (k : ℝ) (hk : 1 ≤ k) : smallPower k ≤ k := by
  simpa only [Real.rpow_one, smallPower] using
    Real.rpow_le_rpow_of_exponent_le (x := k) hk (by norm_num [theta] : theta/100 ≤ 1)

/-- `k^{ϑ/100} ≤ k^{1/100}` for `k ≥ 1`. -/
theorem smallPower_le_gradeCap (k : ℝ) (hk : 1 ≤ k) : smallPower k ≤ k^(1/100 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le hk (by norm_num [theta])

/-- If the tail polynomial constant is at most `k^{ϑ/100}`, the tail base at `N_k` is at most
`k^{1/100}`. -/
theorem tailBase_frequency (R H C k : ℝ) (hC : 0 ≤ C) (hk : 1 ≤ k)
    (hc : tailPolynomialConstant R H C ≤ smallPower k) :
    tailBase R H C (truncation k) ≤ k^(1/100 : ℝ) := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  obtain ⟨hn, _, hnx⟩ := truncation_bounds k hk
  calc
    _ ≤ tailPolynomialConstant R H C*(truncation k : ℝ)^222 :=
      tailBase_polynomial_bound R H C hC _ hn
    _ ≤ smallPower k*(expansion k)^222 :=
      mul_le_mul hc (pow_le_pow_left₀ (Nat.cast_nonneg _) hnx 222)
        (by positivity) (Real.rpow_pos_of_pos hk0 _).le
    _ = k^(theta/100+theta*222) := by cas
    _ ≤ k^(1/100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk (by norm_num [theta])

/-- `k^{ϑ/100} ≤ exp(√(k^ϑ))`, the margin in the error target `exp(-√(k^ϑ))`. -/
private theorem smallPower_le_exp_sqrt (k : ℝ) (hk : 0 < k) :
    smallPower k ≤ Real.exp (Real.sqrt (expansion k)) := by
  have hx : 0 ≤ expansion k := (expansion_pos k hk).le
  have hl := Real.log_le_rpow_div hx (by norm_num : (0 : ℝ) < 1/2)
  rw [← Real.sqrt_eq_rpow] at hl
  have hlog : Real.log (expansion k)=theta*Real.log k := Real.log_rpow hk theta
  have hs := Real.sqrt_nonneg (expansion k)
  unfold smallPower
  rw [Real.rpow_def_of_pos hk]
  apply Real.exp_le_exp.mpr
  rw [hlog] at hl
  nlinarith only [hl, hs]

/-- If the growth, drift and error costs are below `k^{ϑ/100}`, the residual and radius guards of
the correction hold at expansion scale `k^ϑ`. -/
theorem correction_guards (C T D ρ0 k : ℝ) (hk : 1 ≤ k) (hρ : 0 < ρ0)
    (hX : 64 ≤ expansion k) (hlog : 1 ≤ Real.log k)
    (hgrowth : 12 * C * T ≤ smallPower k)
    (hdrift : 8 * C * T * D / ρ0 ≤ smallPower k)
    (herror : 8 * C * T / ρ0 ≤ smallPower k) :
    2*residual k (expansion k)*Real.exp (3*C*T) ≤ delta (expansion k)/2 ∧
      2*C*(D/k+delta (expansion k))*T ≤ ρ0/2 := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  constructor
  · apply residual_small C T k (expansion k) hX hlog
    have hh := hgrowth.trans (smallPower_le_expansion k hk)
    linarith
  · apply radius_decay C T D ρ0 k (expansion k) hk0
    · have hh := (div_le_iff₀ hρ).mp (hdrift.trans (smallPower_le_frequency k hk))
      nlinarith only [hh]
    · have hh := (div_le_iff₀ hρ).mp (herror.trans (smallPower_le_exp_sqrt k hk0))
      nlinarith only [hh]

/-- Every finite set of fixed costs lies below `k^{ϑ/100}` for all large `k`, together with `k ≥ 4`,
`k^ϑ ≥ 64` and `log k ≥ 1`. -/
theorem fixed_costs_eventually (cost : Finset ℝ) :
    ∀ᶠ k : ℝ in atTop, 4 ≤ k ∧ 64 ≤ expansion k ∧ 1 ≤ Real.log k ∧
      ∀ c ∈ cost, c ≤ smallPower k := by
  have hpow := _root_.tendsto_rpow_atTop (by norm_num [theta] : 0 < theta/100)
  have hcost : ∀ᶠ k : ℝ in atTop, ∀ c ∈ cost, c ≤ smallPower k := by
    apply (Finset.eventually_all cost).mpr
    intro c _
    exact hpow.eventually_ge_atTop c
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    (_root_.tendsto_rpow_atTop (by norm_num [theta] : 0 < theta)).eventually_ge_atTop 64,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, hcost] with k hk hx hl hc
  exact ⟨hk, hx, hl, hc⟩

end Euler.PacketSourceFrequency
