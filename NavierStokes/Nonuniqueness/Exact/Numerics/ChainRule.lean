/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TanDerivBounds
public import NavierStokes.Nonuniqueness.Exact.Numerics.Measure
public import NavierStokes.Nonuniqueness.Exact.Numerics.Nodes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import FloatLib.Tactic.Interval

/-!
# The chain rule through `tan β`: the code's step behind `D_ββ`

## Motivation

Section 7.4 of arXiv:2509.25116v3 (p. 68) says: "On the interpolation cells, we assume an upper
bound `D_ββ` such that `‖∂_ββ Q‖_F ≤ D_ββ`." The paper does not print where this bound comes
from. `Q` is stored as a function of the normalized radius `s = ρ/R₀`, and the cells are in
`β`, with `s = (κ/R₀) tan β`. How do bounds of the derivatives in `s` give bounds of the
derivatives in `β`?

## The idea

This step is the code's, not the paper's: `docs/technical_notes/comb_bound.md` of the authors'
repository at commit `1e20aa4`, Sections 3 to 6, and `src/Comb_Bound.jl` (`r_to_beta`,
`beta_all_deriv_Linf_bounds`, `tan_over_cos_deriv_Linf_bounds`). The derivatives of `tan β` are
polynomials in `tan β` with natural coefficients, so on `|β| ≤ β_max` they are largest at
`β_max`. Faà di Bruno's formula, with each term replaced by its bound and the Bell polynomials
computed by their recurrence, then bounds the `β`-derivatives of `F ((κ/R₀) tan β)` of every
order. The code takes `β_max = 1.01 · Beta` with `Beta = arctan (R₀/κ)`, a little beyond the
support of `Q`, because the finite difference stencils of the refinement reach beyond `Beta`.
The same polynomials bound the derivatives of the weight `w = tan β / cos β`.

## Main results

* `priorAngle`, `priorAngle_lt_pi_div_two` (one example): the code's `β_max = 1.01 · Beta` with
  `Beta = arctan (32/22) = supportAngle`, and `β_max < π/2`.
* `abs_iteratedDeriv_comp_radius_le` (all `F`, all orders, all `|β| ≤ β_max`): the code's
  `r_to_beta` for `a = κ/R₀ = 22/32`.
* `abs_iteratedDeriv_weight_le` (all orders, all `|β| ≤ β_max`): the code's
  `tan_over_cos_deriv_Linf_bounds`.
* `abs_iteratedDeriv_two_comp_radius_le` and
  `abs_iteratedDeriv_two_comp_compensationArgument_le` (all `q`, all `|β| ≤ β_max`): the case of
  order `2`, a bound `D_ββ` for one entry of `Q` composed with `s = (22/32) tan β`, or with
  `x_Q = (π/2)(22/32) tan β`.

## Relations

All statements are instances of `PDE.Analysis.abs_iteratedDeriv_comp_const_mul_tan_le`,
`PDE.Analysis.faaDiBrunoBound_const_mul_tan_two` and
`PDE.Analysis.abs_iteratedDeriv_tan_div_cos_le` (`TanDerivBounds`), with the Bell bound
`PDE.Analysis.faaDiBrunoBound` (`BellCompositionBounds`). `supportAngle` and `tan_supportAngle`
are those of `Nodes`. `weight_eq_tan_div_cos` (`Measure`) identifies the weight of p. 65 with
`tan β / cos β`. The product of the weight, `Q` and an
eigenfunction is bounded by `PDE.Analysis.abs_iteratedDeriv_mul_le`, applied twice in the order
of the factors (the code's `multinomial_sum`).

## What stays open

The bound of order `2` proved here is the prior of the code. The value of `D_ββ` that the code
uses in Step 1 is smaller: it comes from these priors at the orders `11` and `12` by the finite
difference refinement of Section 7.3. The bounds `A j` of the derivatives of `F` must hold on
the image of the padded interval, which reaches `s = (22/32) tan (1.01 · Beta) > 1`; there the
code uses the analytic continuation of the stored formula of `Q`, not `Q = 0`. The Frobenius
norm of the `3 × 3` matrix follows from the six entrywise bounds with the factor `√2`; that
step belongs to the matrix interpolation estimate. Numerical enclosures of `tan (1.01 · Beta)`
and `1 / cos (1.01 · Beta)` are inputs `T` and `S` here.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.Numerics

open Real PDE.Analysis

/-! ### The angles of the support of `Q` -/

/-- The angle `1.01 · Beta` up to which the code bounds the coordinate map
(`beta_prior_max = Beta * 1.01`), so that the bounds cover the ghost layers of the derivative
stencils. Here `Beta = arctan (R₀/κ) = arctan (32/22)` is `supportAngle`, the angle at which the
radius `ρ = 22 tan β` reaches the edge `ρ = 32` of the support of `Q`. -/
def priorAngle : ℝ := 101 / 100 * supportAngle

/-- At `Beta` the normalized radius `s = (22/32) tan β` is `1`. -/
theorem radius_supportAngle : (22 / 32 : ℝ) * tan supportAngle = 1 := by
  linarith [tan_supportAngle]

/-- `Beta` is positive. -/
theorem supportAngle_pos : 0 < supportAngle := by
  rw [supportAngle]
  exact arctan_pos.mpr (by norm_num)

/-- The padded angle is beyond `Beta`. -/
theorem supportAngle_le_priorAngle : supportAngle ≤ priorAngle := by
  rw [priorAngle]
  linarith [supportAngle_pos]

/-- **The padded angle is below `π/2`.** `1.01 · arctan (32/22) < π/2`, so the tangent and its
derivatives are bounded on `|β| ≤ 1.01 · Beta`. The code asserts this in floating point
(`@assert beta_prior_max < Pi / 2`, Step 4B). Here it is interval arithmetic in the kernel
(FloatLib's `interval`). -/
theorem priorAngle_lt_pi_div_two : priorAngle < π / 2 := by
  rw [priorAngle, supportAngle]
  interval

/-- The inner region `0 ≤ β ≤ Beta` lies in the padded interval `|β| ≤ 1.01 · Beta`. -/
theorem abs_le_priorAngle {β : ℝ} (hβ : β ∈ Set.Icc 0 supportAngle) : |β| ≤ priorAngle := by
  rw [abs_of_nonneg hβ.1]
  exact hβ.2.trans supportAngle_le_priorAngle

/-! ### From the normalized radius to `β` -/

/-- **The code's `r_to_beta` (not printed in v3; `comb_bound.md`, Sections 3, 4 and 6).** Let
`|β| ≤ 1.01 · Beta` and `T ≥ tan (1.01 · Beta)`. Let `F` be `Cⁿ` at `s = (22/32) tan β` with
`|F⁽ʲ⁾ (s)| ≤ A j` for `j ≤ n`. Then

`|dⁿ/dβⁿ F ((22/32) tan β)| ≤ faaDiBrunoBound A (fun i ↦ (22/32) P_i (T)) n`,

with `P_i` the derivative polynomials of the tangent. The right side is the entry `out[n+1]` of
`beta_all_deriv_Linf_bounds(M, a, m; β_max)` for `M[j+1] = A j`, `a = κ/R₀ = 22/32` and
`β_max = 1.01 · Beta`: there `x[i] = a P_i (T)` and
`out[n+1] = ∑_{j=1}^{n} M[j+1] Bbell[n+1, j+1]`, which is this bound by
`faaDiBrunoBound_eq_sum_partialBell`. The notebooks use it through order `12`. This is
`abs_iteratedDeriv_comp_const_mul_tan_le` with `a = 22/32`. -/
theorem abs_iteratedDeriv_comp_radius_le {F : ℝ → ℝ} {T β : ℝ} {n : ℕ} {A : ℕ → ℝ}
    (hT : tan priorAngle ≤ T) (hβ : |β| ≤ priorAngle)
    (hF : ContDiffAt ℝ n F (22 / 32 * tan β))
    (hA : ∀ j ≤ n, |iteratedDeriv j F (22 / 32 * tan β)| ≤ A j) :
    |iteratedDeriv n (fun β ↦ F (22 / 32 * tan β)) β| ≤
      faaDiBrunoBound A (fun i ↦ 22 / 32 * Polynomial.aeval T (tanDerivPoly i)) n := by
  have h := abs_iteratedDeriv_comp_const_mul_tan_le priorAngle_lt_pi_div_two hT hβ hF hA
  rwa [abs_of_pos (by norm_num : (0 : ℝ) < 22 / 32)] at h

/-- **The code's `tan_over_cos_deriv_Linf_bounds` (not printed in v3; `comb_bound.md`,
Section 5).** Let `|β| ≤ 1.01 · Beta`, `T ≥ tan (1.01 · Beta)` and `S ≥ 1 / cos (1.01 · Beta)`.
Then every derivative of the weight `w (β) = sin β / cos² β = tan β / cos β` obeys

`|w⁽ⁿ⁾ (β)| ≤ S · R_n (T)`,

with `R₀ = X` and `R_{n+1} = X R_n + (1 + X²) R_n'`. The right side is the entry `B[n+1]` of
`tan_over_cos_deriv_Linf_bounds(β_max, k)`. This is `abs_iteratedDeriv_tan_div_cos_le`. -/
theorem abs_iteratedDeriv_weight_le (n : ℕ) {T S β : ℝ} (hT : tan priorAngle ≤ T)
    (hS : (cos priorAngle)⁻¹ ≤ S) (hβ : |β| ≤ priorAngle) :
    |iteratedDeriv n weight β| ≤ S * Polynomial.aeval T (tanSecDerivPoly n) := by
  rw [show weight = fun β ↦ tan β / cos β from funext weight_eq_tan_div_cos]
  exact abs_iteratedDeriv_tan_div_cos_le n priorAngle_lt_pi_div_two hT hS hβ

/-! ### The bound `D_ββ` -/

/-- **A bound `D_ββ` from derivatives in `s` (the code's step for Section 7.4, p. 68).** "On the
interpolation cells, we assume an upper bound `D_ββ` such that `‖∂_ββ Q‖_F ≤ D_ββ`."

Let `q` be one entry of `Q` as a function of the normalized radius `s`, `C²` at
`s = (22/32) tan β`, with `|q' (s)| ≤ A 1` and `|q'' (s)| ≤ A 2`, and let `|β| ≤ 1.01 · Beta`
and `T ≥ tan (1.01 · Beta)`. Then

`|∂_ββ q ((22/32) tan β)| ≤ A 2 ((22/32)(1 + T²))² + A 1 (22/32)(2T + 2T³)`.

This is the case `n = 2` of `abs_iteratedDeriv_comp_radius_le`:
`(q ∘ s)'' = q'' (s) s'² + q' (s) s''` with `s' = (22/32)(1 + tan² β)` and
`s'' = (22/32)(2 tan β + 2 tan³ β)`. The hypothesis at `j = 0` is not used in the bound. -/
theorem abs_iteratedDeriv_two_comp_radius_le {q : ℝ → ℝ} {T β : ℝ} {A : ℕ → ℝ}
    (hT : tan priorAngle ≤ T) (hβ : |β| ≤ priorAngle)
    (hq : ContDiffAt ℝ 2 q (22 / 32 * tan β))
    (hA : ∀ j ≤ 2, |iteratedDeriv j q (22 / 32 * tan β)| ≤ A j) :
    |iteratedDeriv 2 (fun β ↦ q (22 / 32 * tan β)) β| ≤
      A 2 * (22 / 32 * (1 + T ^ 2)) ^ 2 + A 1 * (22 / 32 * (2 * T + 2 * T ^ 3)) := by
  have h := abs_iteratedDeriv_comp_const_mul_tan_le (n := 2) priorAngle_lt_pi_div_two hT hβ hq hA
  rwa [faaDiBrunoBound_const_mul_tan_two, abs_of_pos (by norm_num : (0 : ℝ) < 22 / 32)] at h

/-- **A bound `D_ββ` from derivatives in `x_Q`.** The same bound with `q` a function of the
stored argument `x_Q = (π/2) s = (π/2)(22/32) tan β` of `Q`: for `|β| ≤ 1.01 · Beta`,
`T ≥ tan (1.01 · Beta)`, `|q' (x_Q)| ≤ A 1` and `|q'' (x_Q)| ≤ A 2`,

`|∂_ββ q (x_Q (β))| ≤ A 2 (c (1 + T²))² + A 1 c (2T + 2T³)` with `c = (π/2)(22/32)`. -/
theorem abs_iteratedDeriv_two_comp_compensationArgument_le {q : ℝ → ℝ} {T β : ℝ} {A : ℕ → ℝ}
    (hT : tan priorAngle ≤ T) (hβ : |β| ≤ priorAngle)
    (hq : ContDiffAt ℝ 2 q (π / 2 * (22 / 32) * tan β))
    (hA : ∀ j ≤ 2, |iteratedDeriv j q (π / 2 * (22 / 32) * tan β)| ≤ A j) :
    |iteratedDeriv 2 (fun β ↦ q (π / 2 * (22 / 32) * tan β)) β| ≤
      A 2 * (π / 2 * (22 / 32) * (1 + T ^ 2)) ^ 2 +
        A 1 * (π / 2 * (22 / 32) * (2 * T + 2 * T ^ 3)) := by
  have h := abs_iteratedDeriv_comp_const_mul_tan_le (n := 2) priorAngle_lt_pi_div_two hT hβ hq hA
  rwa [faaDiBrunoBound_const_mul_tan_two,
    abs_of_pos (by positivity : (0 : ℝ) < π / 2 * (22 / 32))] at h

end NavierStokes.Nonuniqueness.Exact.Numerics
