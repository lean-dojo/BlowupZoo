/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import PDE.Hyperbolic.ConservationLaw.Scalar.Characteristics.Breakdown
import CAS.ExactTactic

/-!
# Bounds for the shock time of a scalar conservation law

## Motivation

How long does the classical solution of `u_t + a (u) u_x = 0` live, and when must it break, if
the slope of the datum is known only up to bounds?

## The idea

The shock time is the first time `t ≥ 0` at which `1 + t a' (u₀ ξ) u₀' (ξ)` vanishes for some
`ξ` (`conservationShockTime` of PDEAtlas). If the product `a' (u₀) u₀'` is at least `m < 0`
everywhere, then `1 + t a' (u₀ ξ) u₀' (ξ) ≥ 1 + t m > 0` for `0 ≤ t < -1 / m`, so the shock time
is at least `-1 / m`. If the product is at most `k < 0` at one point `ξ`, the factor vanishes at
`t = -1 / (a' (u₀ ξ) u₀' (ξ))`, which is at most `-1 / k`, so the shock time is at most `-1 / k`.
No classical solution outlives the shock time, so a datum with one negative value of the product
has no classical solution for all time.

## Main results

* `Burgers.le_conservationShockTime` (all laws and data): a lower bound `m < 0` of `a' (u₀) u₀'`
  gives a shock time at least `-1 / m`.
* `Burgers.conservationShockTime_le` (all laws and data): a value at most `k < 0` of
  `a' (u₀) u₀'` at one point gives a shock time at most `-1 / k`.
* `Burgers.not_exists_global_solution` (all laws with `a` of class `C¹`, all differentiable
  data): if `a' (u₀) u₀'` is negative at one point, no function that is `C¹` near every point of
  `[0, ∞) × ℝ` solves the law there and takes the datum at `t = 0`.

## Relations

PDEAtlas computes the shock time when the product has an infimum `m < 0`
(`conservationShockTime_eq_of_isGLB`, which `Burgers.gradient_blowup` uses). The bounds here need
no infimum; when `m` is a minimum that is attained, the two bounds meet at `-1 / m`. They rest on
`conservationShockTime_le_of_mem` and `classical_lifespan_le_conservationShockTime` of PDEAtlas.
`Burgers.Constants` uses them as the relations between the slopes and the shock times of the data
of `Burgers.Data`. They are candidates for PDEAtlas.

## What stays open

Nothing in this module.
-/

@[expose] public section

open PDE.Common
open PDE.Hyperbolic.ConservationLaw.Scalar

namespace Burgers

set_option linter.missingDocs true

variable {a u₀ : ℝ → ℝ}

/-- **A lifespan from a lower bound of the slope.** If `a' (u₀ ξ) u₀' (ξ) ≥ m` for every `ξ`,
with `m < 0`, the shock time of `u_t + a (u) u_x = 0` from `u₀` is at least `-1 / m`: below that
time the characteristic map keeps a positive derivative. Every time `t ≥ 0` at which
`1 + t a' (u₀ ξ) u₀' (ξ)` vanishes has `1 + t m ≤ 0`, so `t ≥ -1 / m`, and the shock time is the
infimum of these times. -/
theorem le_conservationShockTime {m : ℝ} (h : ∀ ξ, m ≤ deriv a (u₀ ξ) * deriv u₀ ξ)
    (hm : m < 0) : ((-1 / m : ℝ) : WithTop ℝ) ≤ conservationShockTime a u₀ := by
  classical
  by_cases hne : (conservationShockSet a u₀).Nonempty
  · have hle : -1 / m ≤ sInf (conservationShockSet a u₀) := by
      refine le_csInf hne ?_
      rintro t ⟨ht, ξ, hξ⟩
      rw [div_le_iff_of_neg hm]
      nlinarith [h ξ]
    simpa [conservationShockTime, hne] using (WithTop.coe_le_coe.mpr hle :
      ((-1 / m : ℝ) : WithTop ℝ) ≤ ((sInf (conservationShockSet a u₀) : ℝ) : WithTop ℝ))
  · simp [conservationShockTime, hne]

/-- **A shock time from one value of the slope.** If `a' (u₀ ξ) u₀' (ξ) ≤ k` at one point `ξ`,
with `k < 0`, the shock time of `u_t + a (u) u_x = 0` from `u₀` is at most `-1 / k`: one point
where the product is negative is enough for the characteristics to cross. The factor
`1 + t a' (u₀ ξ) u₀' (ξ)` vanishes at `t = -1 / (a' (u₀ ξ) u₀' (ξ))`, which is at most
`-1 / k`. -/
theorem conservationShockTime_le {ξ k : ℝ} (h : deriv a (u₀ ξ) * deriv u₀ ξ ≤ k) (hk : k < 0) :
    conservationShockTime a u₀ ≤ ((-1 / k : ℝ) : WithTop ℝ) := by
  have hs : deriv a (u₀ ξ) * deriv u₀ ξ < 0 := h.trans_lt hk
  have hmem : -1 / (deriv a (u₀ ξ) * deriv u₀ ξ) ∈ conservationShockSet a u₀ := by
    refine ⟨div_nonneg_of_nonpos (by norm_num) hs.le, ξ, ?_⟩
    rw [mul_assoc]
    have := hs.ne
    cas using [this]
  refine (conservationShockTime_le_of_mem hmem).trans (WithTop.coe_le_coe.mpr ?_)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact (one_div_le_one_div_of_neg hk hs).mpr h

/-- **A negative slope rules out a global classical solution.** For `a` of class `C¹` and a
differentiable datum `u₀` with `a' (u₀ ξ) u₀' (ξ) < 0` at one point `ξ`, no function that is `C¹`
near every point `p` with `p 0 ≥ 0` solves `u_t + a (u) u_x = 0` at those points and takes the
datum at `t = 0`. Such a function would be a classical solution on `[0, T] × ℝ` for every `T`,
and no classical solution outlives the shock time, which is finite by
`conservationShockTime_le`. -/
theorem not_exists_global_solution (ha : ContDiff ℝ 1 a) (hu₀ : Differentiable ℝ u₀) {ξ : ℝ}
    (h : deriv a (u₀ ξ) * deriv u₀ ξ < 0) :
    ¬ ∃ v : ℝ^2 → ℝ, (∀ p : ℝ^2, 0 ≤ p 0 → ContDiffAt ℝ 1 v p) ∧
      (∀ p : ℝ^2, 0 ≤ p 0 → (∂[(0 : Fin 2)] v) p + a (v p) * (∂[(1 : Fin 2)] v) p = 0) ∧
      ∀ x, v !₂[0, x] = u₀ x := by
  rintro ⟨v, hv, hpde, hinit⟩
  have hT := classical_lifespan_le_conservationShockTime ha hu₀
    (T := -1 / (deriv a (u₀ ξ) * deriv u₀ ξ) + 1) (fun p hp ↦ hv p hp.1)
    (fun p hp ↦ hpde p hp.1) hinit
  have := WithTop.coe_le_coe.mp (hT.trans (conservationShockTime_le le_rfl h))
  linarith

end Burgers
