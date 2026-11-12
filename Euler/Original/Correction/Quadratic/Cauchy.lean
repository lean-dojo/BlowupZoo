/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Time.Lp.Basic

/-!
# Cauchy sequences from a quadratic difference bound

The viscous corrections of §3.6 are compared through an energy bound on their difference that is
quadratic in the norms. Such a bound gives strong convergence. If
`‖V n - V m‖² ≤ a ‖U n - U m‖² + b ‖F n - F m‖²` for all `n, m`, then `V` is Cauchy whenever the
data `U` and the forcings `F` are.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

namespace Euler.QuadraticCauchy

open scoped Topology

/-- Replacing three vectors by equal vectors preserves a quadratic norm estimate. -/
theorem transport_quadratic_bound {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    (a b : ℝ) (x x' : X) (y y' : Y) (z z' : Z)
    (hx : x = x') (hy : y = y') (hz : z = z')
    (h : ‖x‖ ^ 2 ≤ a * ‖y‖ ^ 2 + b * ‖z‖ ^ 2) : ‖x'‖ ^ 2 ≤ a * ‖y'‖ ^ 2 + b * ‖z'‖ ^ 2 := by
  subst x'; subst y'; subst z'; exact h

/-- A sequence whose squared differences are bounded by two Cauchy-sequence differences is Cauchy.
-/
theorem cauchy_of_quadratic_bound {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    (U : ℕ → X) (F : ℕ → Y) (V : ℕ → Z) (a b : ℝ)
    (hu : CauchySeq U) (hf : CauchySeq F)
    (hb : ∀ n m, ‖V n - V m‖ ^ 2 ≤ a * ‖U n - U m‖ ^ 2 + b * ‖F n - F m‖ ^ 2) : CauchySeq V := by
  have hU : Filter.Tendsto (fun p : ℕ×ℕ ↦ ‖U p.1 - U p.2‖) Filter.atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using cauchySeq_iff_tendsto_dist_atTop_0.mp hu
  have hF : Filter.Tendsto (fun p : ℕ×ℕ ↦ ‖F p.1 - F p.2‖) Filter.atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using cauchySeq_iff_tendsto_dist_atTop_0.mp hf
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  simp only [dist_eq_norm]
  apply squeeze_zero (fun p : ℕ×ℕ ↦ norm_nonneg (V p.1 - V p.2))
      (fun p : ℕ×ℕ ↦ Real.le_sqrt_of_sq_le (hb p.1 p.2))
  have hlim := ((hU.pow 2).const_mul a).add ((hF.pow 2).const_mul b)
  simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, add_zero, Real.sqrt_zero]
      using hlim.sqrt

end Euler.QuadraticCauchy
