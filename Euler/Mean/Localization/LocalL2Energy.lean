/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Harmonic.Energy.SmallBall

/-!
# Local L² energies

The local mass `∫_s |u|²` of an L² field on a set `s`, with the elementary bounds used in
(3.23): it is at most the total energy, it is subadditive up to a factor two, and it is at most
`(4π/3) r³ C` on a ball of radius `r` where `|u|² ≤ C`.

## Main definitions

* `localL2Energy`: the local energy on a set.

## Main results

* `localL2Energy_le_of_decomposition`: the splitting bound used in (3.23).
* `localL2Energy_ball_le_of_ae_bound`: the bound on a ball from a pointwise bound.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace EulerMeanSolenoidal

/-- The local energy `∫_s |u|²` of an L² field on a set `s`. -/
@[expose] def localL2Energy (s : Set ℝ^3) (u : L2) : ℝ := ∫ x in s, ‖u x‖ ^ 2

/-- The real L² norm of the representative is the L² norm. -/
theorem lpNorm_coe_L2 (u : L2) : lpNorm (u : ℝ^3 → ℝ^3) 2 volume = ‖u‖ := by rfl

/-- `|u|²` is integrable for an L² field. -/
theorem integrable_norm_sq_L2 (u : L2) : Integrable (fun x ↦ ‖u x‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq (Lp.memLp u).norm.aestronglyMeasurable).1 (Lp.memLp u).norm

/-- `∫ |u|² = ‖u‖²`. -/
theorem integral_norm_sq_L2 (u : L2) : (∫ x, ‖u x‖ ^ 2) = ‖u‖ ^ 2 := by
  rw [← lpNorm_sq_eq_integral_norm_sq _ (Lp.memLp u), lpNorm_coe_L2]

/-- The local energy is at most the total energy. -/
private theorem localL2Energy_le (s : Set ℝ^3) (u : L2) : localL2Energy s u ≤ ‖u‖ ^ 2 := by
  rw [← integral_norm_sq_L2]
  exact setIntegral_le_integral (integrable_norm_sq_L2 u)
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)

/-- `‖a + b‖² ≤ 2‖a‖² + 2‖b‖²`. -/
private theorem norm_add_sq_le_twice (a b : ℝ^3) :
    ‖a+b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have hab := norm_nonneg (a+b)
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

/-- The local energy of a sum is at most twice the sum of local energies. -/
private theorem localL2Energy_add_le (s : Set ℝ^3) (u v : L2) :
    localL2Energy s (u+v) ≤ 2 * localL2Energy s u + 2 * localL2Energy s v := by
  have hu := (integrable_norm_sq_L2 u).integrableOn (s := s)
  have hv := (integrable_norm_sq_L2 v).integrableOn (s := s)
  calc
    _ ≤ ∫ x in s, 2 * ‖u x‖^2 + 2 * ‖v x‖^2 := by
      apply integral_mono_ae (integrable_norm_sq_L2 (u+v)).integrableOn
        ((hu.const_mul 2).add (hv.const_mul 2))
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_add u v)] with x hx
      rw [hx]
      exact norm_add_sq_le_twice (u x) (v x)
    _ = _ := by
      rw [integral_add (hu.const_mul 2) (hv.const_mul 2), integral_const_mul, integral_const_mul]
      rfl

/-- For any `w`, the local energy of `z` is at most `2 E_s(z - w) + 2 ‖w‖²`. -/
theorem localL2Energy_le_of_decomposition (s : Set ℝ^3) (z w : L2) :
    localL2Energy s z ≤ 2 * localL2Energy s (z-w) + 2 * ‖w‖^2 := by
  have H := localL2Energy_add_le s (z-w) w
  rw [sub_add_cancel] at H
  have hw := localL2Energy_le s w
  linarith

/-- A pointwise bound `|u|² ≤ C` on `B_r` gives local energy at most `(4π/3) r³ C`. -/
theorem localL2Energy_ball_le_of_ae_bound (u : L2) (C r : ℝ) (hr : 0 ≤ r)
    (hbound : ∀ᵐ x ∂volume, x ∈ Metric.ball (0 : ℝ^3) r → ‖u x‖ ^ 2 ≤ C) :
    localL2Energy (Metric.ball (0 : ℝ^3) r) u ≤ (Real.pi * 4 / 3) * r^3 * C := by
  calc
    _ ≤ ∫ _x in Metric.ball (0 : ℝ^3) r, C := by
      apply integral_mono_ae (integrable_norm_sq_L2 u).integrableOn
        (integrableOn_const (measure_ball_lt_top.ne))
      exact (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 hbound
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul]
      change (volume (Metric.ball (0 : ℝ^3) r)).toReal * C = _
      rw [volume_ball_toReal r hr]
      ring

end EulerMeanHarmonic
