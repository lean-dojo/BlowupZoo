/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cauchy-Schwarz on an interval

The bounds `(∫g)² ≤ (b - a)∫g²` for scalar functions and `‖∫g‖² ≤ (b - a)∫‖g‖²` for vector
valued ones, for square-integrable integrands on `[a,b]`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

open Set MeasureTheory

namespace Euler.TerminalEnergy

open InnerProductSpace

/-- Cauchy-Schwarz on an interval: `(∫g)² ≤ (b - a)∫g²`. -/
private theorem integral_sq_le_length_mul (g : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun t ↦ (g t) ^ 2) volume a b) :
    (∫ t in a..b, g t)^2 ≤ (b-a)*(∫ t in a..b, (g t)^2) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let c := (∫ t in a..b, g t)/(b-a)
  have hn := intervalIntegral.integral_nonneg (μ := volume) hab.le
    (fun t _ ↦ sq_nonneg (g t-c))
  have he : (fun t ↦ (g t-c)^2) = (fun t ↦ (g t)^2-2*c*g t+c^2) := by
    funext t
    ring
  rw [he, intervalIntegral.integral_add (hg2.sub (hg.const_mul (2*c)))
    intervalIntegrable_const, intervalIntegral.integral_sub hg2 (hg.const_mul (2*c)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hn
  simp only [smul_eq_mul] at hn
  have hlen : 0 < b-a := sub_pos.mpr hab
  have hc : c*(b-a) = ∫ t in a..b, g t := div_mul_cancel₀ _ hlen.ne'
  have hp := mul_nonneg hlen.le hn
  nlinarith [sq_nonneg ((b-a)*(∫ t in a..b, g t))]

/-- Vector version: `‖∫f‖² ≤ (b - a)∫‖f‖²`. -/
theorem norm_integral_sq_le_length_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume a b) :
    ‖∫ t in a..b, f t‖^2 ≤ (b-a)*(∫ t in a..b, ‖f t‖^2) := by
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f) hab
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (integral_sq_le_length_mul (fun t ↦ ‖f t‖) hab hf.norm hf2)

end Euler.TerminalEnergy

end
