/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Real.Sqrt
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Scalar choices for the correction

The correction target is `Δ = exp(-√X)` with `X = k^ϑ`, and the residual bound is
`2 exp(-(7/10) X log k)`, twice the `R_k` of §3.6. The initial radius `1/(1 + 8R + 4M R_c + R_c)`
and the radius `radius`, decreasing linearly in time, make the energy estimate close. The two
frequency guards of `radius_decay` bound the loss from the `O(1/k)` drift and from the target.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.PacketCorrectionScalar

open Set

/-- The correction target `exp(-√X)`. -/
@[expose] def delta (X : ℝ) : ℝ := Real.exp (-Real.sqrt X)

/-- The residual bound `2 exp(-(7/10) X log k)`. -/
@[expose] def residual (k X : ℝ) : ℝ := 2*Real.exp (-(7/10)*X*Real.log k)

/-- The initial radius `1/(1 + 8R + 4M R_c + R_c)`. -/
@[expose] def initialRadius (R M Rc : ℝ) : ℝ := 1/(1+8*R+4*M*Rc+Rc)

/-- The target is positive. -/
theorem delta_pos (X : ℝ) : 0 < delta X := Real.exp_pos _

/-- The target is at most one. -/
theorem delta_le_one (X : ℝ) : delta X ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg X))

/-- The radius `initialRadius R M Rc` is positive and satisfies the packet-series condition
`ρ(4R) ≤ 1/2` and the pressure-inverse condition `4M(ρR_c) ≤ 1`, together with `ρR_c ≤ 1`. -/
theorem initialRadius_bounds (R M Rc : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) (hRc : 0 ≤ Rc) :
    0 < initialRadius R M Rc ∧ initialRadius R M Rc*(4*R) ≤ 1/2 ∧
      4*M*(initialRadius R M Rc*Rc) ≤ 1 ∧ initialRadius R M Rc*Rc ≤ 1 := by
  have hd : 0 < 1+8*R+4*M*Rc+Rc := by positivity
  have hmc : 0 ≤ M*Rc := mul_nonneg hM hRc
  unfold initialRadius
  refine ⟨one_div_pos.mpr hd, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hd]
    nlinarith
  · rw [show 4*M*(1/(1+8*R+4*M*Rc+Rc)*Rc) =
        (4*M*Rc)/(1+8*R+4*M*Rc+Rc) by ring, div_le_iff₀ hd]
    nlinarith
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hd]
    nlinarith

/-- If `64 ≤ X`, `1 ≤ log k` and `3CT ≤ X/4`, the residual bound times twice the Gronwall
factor `exp(3CT)` is at most half the target. -/
theorem residual_small (C T k X : ℝ) (hX : 64 ≤ X) (hk : 1 ≤ Real.log k)
    (hgrowth : 3 * C * T ≤ X / 4) :
    2*residual k X*Real.exp (3*C*T) ≤ delta X/2 := by
  have hX0 : 0 ≤ X := by linarith
  have hs : Real.sqrt X ≤ X/8 :=
    (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
  have hl : Real.log 8 ≤ X/8 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)).trans (by linarith)
  have hxlog : X ≤ X*Real.log k := le_mul_of_one_le_right hX0 hk
  have he : Real.log 8 + (-(7/10)*X*Real.log k+3*C*T) ≤ -Real.sqrt X := by linarith
  have hh := Real.exp_le_exp.mpr he
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 8), Real.exp_add] at hh
  unfold residual delta
  nlinarith only [hh]

/-- The two frequency guards control the radius loss from the `O(1/k)` drift and the target. -/
theorem radius_decay (C T D ρ0 k X : ℝ) (hk : 0 < k)
    (hfrequency : 8 * C * T * D ≤ ρ0 * k)
    (herror : 8 * C * T ≤ ρ0 * Real.exp (Real.sqrt X)) :
    2*C*(D/k+delta X)*T ≤ ρ0/2 := by
  have hf : 8*C*T*(D/k) ≤ ρ0 := by
    calc
      _ = (8*C*T*D)/k := by ring
      _ ≤ ρ0 := (div_le_iff₀ hk).mpr hfrequency
  have he : 8*C*T*delta X ≤ ρ0 := by
    rw [delta, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr herror
  nlinarith only [hf, he]

/-- The decreasing radius `ρ₀ - 2C(D/k + Δ)t`. -/
@[expose] def radius (T C D ρ0 k X : ℝ) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ ρ0-2*C*(D/k+delta X)*t.val,
    continuous_const.sub (continuous_const.mul continuous_subtype_val)⟩

/-- Under the decay guard the radius stays between `ρ₀/2` and `ρ₀`. -/
theorem radius_bounds (T C D ρ0 k X : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hk : 0 < k)
    (hdecay : 2 * C * (D / k + delta X) * T ≤ ρ0 / 2) (t : Icc (0 : ℝ) T) :
    ρ0/2 ≤ radius T C D ρ0 k X t ∧ radius T C D ρ0 k X t ≤ ρ0 := by
  have hs : 0 ≤ 2*C*(D/k+delta X) := by cas
  have hu := mul_nonneg hs t.property.1
  have hl := (mul_le_mul_of_nonneg_left t.property.2 hs).trans hdecay
  change ρ0/2 ≤ ρ0-2*C*(D/k+delta X)*t.val ∧ ρ0-2*C*(D/k+delta X)*t.val ≤ ρ0
  constructor <;> linarith

end Euler.PacketCorrectionScalar
