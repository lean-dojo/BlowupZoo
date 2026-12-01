/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Limits for the base scale choice

In §5.2 of the Euler paper the first packet is fixed by `D0 = 1000`: `h_{J-1} = x0^1000` and
`r = ℓ_{J-1} = x0^(-1000)`. §5.5 then checks that every error attached to this choice vanishes
as `x0 → ∞`. Here are two general decay statements, for a negative total power and for an
exponential against a polynomial, and two of those limits: the base horizon
`Sbase = 6 J² x0^(2 - D0/2)` of (5.7) and the core-volume cost `h r³ Sbase`.

## Main results

* `Euler.PacketBaseScales.power_decay`, `Euler.PacketBaseScales.exponential_decay`:
  the general decay statements.
* `Euler.PacketBaseScales.horizon_tendsto_zero`: `Sbase → 0`.
* `Euler.PacketBaseScales.core_volume_cost_tendsto_zero`: `h r³ Sbase → 0`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.2 and 5.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 15.1 to 15.5.
-/

public section

noncomputable section

section

open Filter
open scoped Topology

namespace Euler.PacketBaseScales

open Real

/-- A negative total real power absorbs a fixed monomial horizon. -/
theorem power_decay (T p : ℝ) (m k : ℕ)
    (hp : p + 2 * m + k < 0) :
    Tendsto (fun x : ℝ ↦ x ^ p * (T * x ^ 2) ^ m * x ^ k) atTop (𝓝 0) := by
  have hh := (tendsto_rpow_neg_atTop (neg_pos.mpr hp)).const_mul (T ^ m)
  simp only [neg_neg, mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [rpow_add hx, rpow_add hx]
  have hm : (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) := by push_cast; rfl
  rw [hm, rpow_natCast, rpow_natCast]
  simp only [mul_pow, pow_mul]
  ring

/-- Exponential decay absorbs every fixed real polynomial power and
every fixed monomial horizon power. -/
theorem exponential_decay (T p b : ℝ) (m k : ℕ) (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ x ^ p * exp (-b * x) * (T * x ^ 2) ^ m * x ^ k)
      atTop (𝓝 0) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p + 2 * m + k) b hb).const_mul (T ^ m)
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [rpow_add hx, rpow_add hx]
  have hm : (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) := by push_cast; rfl
  rw [hm, rpow_natCast, rpow_natCast]
  simp only [mul_pow, pow_mul]
  ring

/-- The exact base horizon `6 J² x₀^(2-1000/2)` tends to zero. -/
theorem horizon_tendsto_zero (J : ℝ) :
    Tendsto (fun x : ℝ ↦ 6 * J ^ 2 * x ^ (2 - 1000 / 2 : ℝ)) atTop (𝓝 0) := by
  have hh := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 498)).const_mul (6 * J ^ 2)
  norm_num at hh ⊢
  exact hh

/-- The core-volume guard `h r³ Sbase`, with `h = x₀^1000` and `r = x₀^(-1000)`, tends to
zero. -/
theorem core_volume_cost_tendsto_zero (J : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ (1000 : ℕ) * (x ^ (-1000 : ℝ)) ^ 3 *
      (6 * J ^ 2 * x ^ (-498 : ℝ))) atTop (𝓝 0) := by
  have hh := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2498)).const_mul (6 * J ^ 2)
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hid : (-2498 : ℝ) = 1000 + (-1000) * 3 + (-498) := by norm_num
  rw [hid, rpow_add hx, rpow_add hx, rpow_mul hx.le]
  norm_num only [rpow_ofNat]
  ring

end Euler.PacketBaseScales

end

end
