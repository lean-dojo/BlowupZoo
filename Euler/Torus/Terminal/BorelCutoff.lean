/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalBorelCutoff.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Cutoff monomials in time: the terms of a Borel series

The monomial `tⁿ/n!` times a fixed bump function evaluated at `t/ε` has one nonzero Taylor
coefficient at `0`, and its derivative of order `k` is of size `εⁿ⁻ᵏ`.
`TorusEuler.terminalBorelAtom` is this function, and
`TorusEuler.exists_terminalBorelAtom_fderiv_bound` bounds its derivative of order `k` by `A εⁿ ε⁻ᵏ`
at every point, with `A ≥ 0` independent of `ε > 0`.
`TorusEuler.iteratedDeriv_terminalBorelAtom_zero` computes the derivatives at `0`: `1` for `k = n`
and `0` otherwise. `Euler.Torus.Terminal.BorelSeries` sums these terms.

## Motivation

Which smooth function of one variable has a single prescribed Taylor coefficient at a point and
is small with its lower derivatives? The auxiliary theorem on terminal smoothness extends the
solution through the final time slice (Section 3 of the auxiliary note). For that the Lean proof
needs a smooth function with prescribed time derivatives of all orders on the slice. This
module supplies the terms of the series that gives it.

## The idea

Take the monomial `tⁿ/n!` and multiply it by a fixed bump function evaluated at `t/ε`. Near
`t = 0` the product is the monomial, so its derivative of order `k` at `0` is `1` for `k = n`
and `0` otherwise. The product lives on `|t| ≤ 2ε`, where the monomial is of size `εⁿ`, and
each derivative costs one factor `ε⁻¹`. So the derivative of order `k` is at most a constant
times `εⁿ⁻ᵏ` everywhere, with a constant that depends on `n` and `k` and not on `ε`. For `k < n`
this is small when `ε` is small, which is what makes a series of such terms converge with all
its derivatives.

## Main results

* **definition** `TorusEuler.terminalBorelAtom`: the function `t ↦ εⁿ b(t/ε)`, where
  `b(t) = tⁿ/n! · φ(t)` and `φ` is a smooth bump equal to `1` on `[-1, 1]` and to `0` outside
  `(-2, 2)`. For `ε > 0` it is `tⁿ/n! · φ(t/ε)`.
* **lemma** `TorusEuler.contDiff_terminalBorelAtom`: it is smooth, for every real `ε`.
* **lemma** `TorusEuler.iteratedDeriv_terminalBorelAtom_zero`: for `ε > 0` its derivative of
  order `k` at `0` is `1` if `k = n` and `0` otherwise.
* **lemma** `TorusEuler.exists_terminalBorelAtom_fderiv_bound`: for all `n` and `k` there is
  `A ≥ 0` such that the derivative of order `k` is at most `A εⁿ ε⁻ᵏ` at every point, for every
  `ε > 0`.

## Relations

The module uses only Mathlib (the bump functions `ContDiffBump`). Its three lemmas are the
inputs of `TorusEuler.exists_terminalBorelExtension` in `Euler.Torus.Terminal.BorelSeries`, which
sums the terms `terminalBorelAtom n (ε n) t • a n x` with radii `ε n` that tend to zero.

## What stays open

Nothing about a series is proved here: the choice of the radii and the convergence are in
`Euler.Torus.Terminal.BorelSeries`. The constant `A` is not computed.
-/

@[expose] public section

open Filter Topology
open scoped ContDiff

namespace TorusEuler

noncomputable section

/-- The fixed smooth bump function on the real line used for the cutoff in time: it is equal to
`1` on `[-1, 1]` and to `0` outside `(-2, 2)`. -/
def terminalBorelBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

/-- The monomial `tⁿ/n!` multiplied by the bump `terminalBorelBump`, at the unit scale. It is
smooth with compact support and equals the monomial on `[-1, 1]`. -/
def terminalBorelBase (n : ℕ) (t : ℝ) : ℝ :=
  (t ^ n / (n.factorial : ℝ)) * terminalBorelBump t

private theorem contDiff_terminalBorelBase (n : ℕ) :
    ContDiff ℝ ∞ (terminalBorelBase n) :=
  ((contDiff_id.pow n).div_const _).mul terminalBorelBump.contDiff

/-- A cutoff time monomial of degree `n` at radius `ε`: the function `t ↦ εⁿ b(t/ε)` with
`b = terminalBorelBase n`. For `ε > 0` it is `tⁿ/n!` times the bump evaluated at `t/ε`, so it
equals the monomial for `|t| ≤ ε` and vanishes for `|t| ≥ 2ε`. These are the terms of the series
in `TorusEuler.exists_terminalBorelExtension`. -/
def terminalBorelAtom (n : ℕ) (ε t : ℝ) : ℝ :=
  ε ^ n • terminalBorelBase n (ε⁻¹ • t)

/-- The cutoff monomial `terminalBorelAtom n ε` is a smooth function of `t`, for every `n` and
every real `ε`. It is the smoothness of each term of the Borel series. The function is a smooth
function composed with a linear map and multiplied by a constant. -/
theorem contDiff_terminalBorelAtom (n : ℕ) (ε : ℝ) :
    ContDiff ℝ ∞ (terminalBorelAtom n ε) :=
  ((contDiff_terminalBorelBase n).comp (contDiff_id.const_smul _)).const_smul _

/-- At a positive scale the cutoff monomial agrees with its normalized
polynomial in a neighborhood of the endpoint. -/
theorem terminalBorelAtom_eventuallyEq_polynomial (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    terminalBorelAtom n ε =ᶠ[𝓝 0] fun t => t ^ n / (n.factorial : ℝ) := by
  have hmap : Tendsto (fun t : ℝ => ε⁻¹ • t) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => ε⁻¹ • t) (0 : ℝ) := by fun_prop
    simpa only [smul_zero] using h.tendsto
  filter_upwards [hmap terminalBorelBump.eventuallyEq_one] with t ht
  change terminalBorelBump (ε⁻¹ • t) = 1 at ht
  rw [terminalBorelAtom, terminalBorelBase, ht, mul_one, smul_eq_mul, smul_eq_mul, mul_pow, ← mul_div_assoc,
    ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hε.ne', one_pow, one_mul]

/-- The atom has exactly one nonzero Taylor coefficient at the endpoint: for `ε > 0` the
derivative of order `k` of `terminalBorelAtom n ε` at `0` is `1` if `k = n` and `0` otherwise.
So the term of index `n` of the Borel series fixes the time derivative of order `n` on the slice
and does not change the others. The proof replaces the atom by the monomial `tⁿ/n!`, with which
it agrees near `0`. -/
theorem iteratedDeriv_terminalBorelAtom_zero (n k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    iteratedDeriv k (terminalBorelAtom n ε) 0 = if k = n then 1 else 0 := by
  rw [(terminalBorelAtom_eventuallyEq_polynomial n hε).iteratedDeriv_eq k,
    iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero]
  split_ifs
  · exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · simp

/-- The derivative of order `k` has one inverse-radius factor for each time
derivative. The estimate also applies above the order of the monomial. Precisely: for all `n`
and `k` there is a constant `A ≥ 0` such that, for every `ε > 0` and every `t`, the derivative
of order `k` of `terminalBorelAtom n ε` at `t` has norm at most `A * ε ^ n * (ε⁻¹) ^ k`. The
constant does not depend on `ε`. For `k < n` and `ε ≤ 1` the bound is at most `A * ε`, which
gives the convergence of the Borel series in every `C^k`. The constant is a bound for the
derivative of order `k` of the compactly supported function `terminalBorelBase n`, and the
powers of `ε` come from the scaling. -/
theorem exists_terminalBorelAtom_fderiv_bound (n k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {ε : ℝ}, 0 < ε → ∀ t,
      ‖iteratedFDeriv ℝ k (terminalBorelAtom n ε) t‖ ≤ A * ε ^ n * (ε⁻¹) ^ k := by
  have hBase : HasCompactSupport (terminalBorelBase n) :=
    terminalBorelBump.hasCompactSupport.mul_left
  have hSmooth := contDiff_terminalBorelBase n
  obtain ⟨A, hA⟩ := (hBase.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
    (hSmooth.continuous_iteratedFDeriv (mod_cast le_top))
  refine ⟨A, (norm_nonneg _).trans (hA 0), ?_⟩
  intro ε hε t
  have hSmooth' : ContDiff ℝ k (fun u => terminalBorelBase n (ε⁻¹ • u)) :=
    (hSmooth.of_le (mod_cast le_top)).comp (contDiff_id.const_smul _)
  change ‖iteratedFDeriv ℝ k (fun u => ε ^ n • terminalBorelBase n (ε⁻¹ • u)) t‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' hSmooth'.contDiffAt,
    iteratedFDeriv_comp_const_smul ε⁻¹ (hSmooth.of_le (mod_cast le_top)),
    norm_smul, norm_smul, norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hε, abs_of_pos (inv_pos.mpr hε)]
  calc
    _ ≤ ε ^ n * ((ε⁻¹) ^ k * A) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA _) (by positivity)) (by positivity)
    _ = _ := by ring

end

end TorusEuler
