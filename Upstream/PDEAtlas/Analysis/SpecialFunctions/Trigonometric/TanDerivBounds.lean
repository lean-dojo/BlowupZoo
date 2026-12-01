/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.Calculus.BellCompositionBounds
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Derivatives of the tangent and of `tan / cos`, with bounds on an interval

## Motivation

A radius is written as `r = a tan β`. How large are the derivatives of `tan β` and of the weight
`tan β / cos β` of every order on `|β| ≤ b < π/2`, and what do they give for the derivatives in
`β` of a function of the radius?

## The idea

Since `tan' = 1 + tan²`, every derivative of the tangent is a polynomial in the tangent:
`tan⁽ᵏ⁾ = P_k (tan)` with `P₀ = X` and `P_{k+1} = (1 + X²) P_k'`. In the same way
`(tan / cos)⁽ⁿ⁾ = R_n (tan) / cos` with `R₀ = X` and `R_{n+1} = X R_n + (1 + X²) R_n'`. The
coefficients of `P_k` and `R_n` are natural numbers. So on `|β| ≤ b` the values are largest at
`β = b`: `|tan⁽ᵏ⁾ β| ≤ P_k (tan b)` and `|(tan / cos)⁽ⁿ⁾ β| ≤ R_n (tan b) / cos b`. With these
bounds of the inner function, the Bell recurrence bounds every derivative of `F (a tan β)`.

## Main results

* `tanDerivPoly`, `iteratedDeriv_tan` (all orders, all `x` with `cos x ≠ 0`):
  `iteratedDeriv k tan x = P_k (tan x)`.
* `abs_iteratedDeriv_tan_le` (all orders, all `|x| ≤ b < π/2`, all `T ≥ tan b`):
  `|iteratedDeriv k tan x| ≤ P_k (T)`; `isGreatest_abs_iteratedDeriv_tan`: on `[0, b]` the
  largest value of `|tan⁽ᵏ⁾|` is `P_k (tan b)`.
* `tanSecDerivPoly`, `iteratedDeriv_tan_div_cos`, `abs_iteratedDeriv_tan_div_cos_le` (the same
  scope): `(tan / cos)⁽ⁿ⁾ = R_n (tan) / cos` and its bound `S · R_n (T)` for `S ≥ 1 / cos b`.
* `abs_iteratedDeriv_comp_const_mul_tan_le` (all `F` that are `Cⁿ` at `a tan x`, all orders):
  `|dⁿ/dβⁿ F (a tan β)| ≤ faaDiBrunoBound A (fun i ↦ |a| P_i (T)) n`.
* `faaDiBrunoBound_const_mul_tan_two` (all `A`, `a`, `T`): at order `2` this bound is
  `A 2 (|a| (1 + T²))² + A 1 |a| (2T + 2T³)`.

## Relations

Uses `abs_iteratedDeriv_comp_le_faaDiBrunoBound` and `faaDiBrunoBound_two`
(`BellCompositionBounds`), Mathlib's `Real.hasDerivAt_tan`, `Real.contDiffAt_tan`,
`Real.inv_one_add_tan_sq`, `Real.strictMonoOn_tan`, `Polynomial.hasDerivAt_aeval` and
`iteratedDeriv_const_mul_field`. The inverse direction, derivatives in `r` of a trigonometric sum
in `β = arctan (r / a)`, is `iteratedDerivBoundOn_trigTermsEval_arctan` (`ArctanTrigBounds`).

## What stays open

The polynomials are `Polynomial ℕ` values, which Lean does not evaluate by computation; a
certificate needs their coefficient lists, for instance `P₂ = 2X + 2X³`
(`aeval_tanDerivPoly_two`), from the same recurrence on lists. The bounds are for real `β`; no
statement is made at `|β| = π/2`.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open Real Filter Set
open scoped Topology Polynomial

/-! ### Polynomials with natural coefficients -/

/-- A polynomial with natural coefficients is largest in absolute value at the right end:
`|p (s)| ≤ p (t)` whenever `|s| ≤ t`. Each monomial obeys `|c sⁱ| ≤ c tⁱ`. -/
theorem abs_aeval_le_aeval (p : ℕ[X]) {s t : ℝ} (hst : |s| ≤ t) :
    |Polynomial.aeval s p| ≤ Polynomial.aeval t p := by
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, eq_natCast]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_pow, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hst i) (Nat.cast_nonneg _)

/-! ### The tangent on a symmetric interval -/

/-- On `|x| ≤ b < π/2` the cosine is positive. -/
theorem cos_pos_of_abs_le {b x : ℝ} (hb : b < π / 2) (hx : |x| ≤ b) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

/-- On `|x| ≤ b < π/2` the tangent is at most `tan b` in absolute value: it is odd and increasing
on `(-π/2, π/2)`. -/
theorem abs_tan_le_tan {b x : ℝ} (hb : b < π / 2) (hx : |x| ≤ b) : |tan x| ≤ tan b := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  have hb0 : 0 ≤ b := (abs_nonneg x).trans hx
  have hxI : x ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  have hbI : b ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], hb⟩
  have hnI : -b ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith [pi_pos]⟩
  refine abs_le.mpr ⟨?_, strictMonoOn_tan.monotoneOn hxI hbI h2⟩
  rw [← tan_neg]
  exact strictMonoOn_tan.monotoneOn hnI hxI h1

/-! ### The derivatives of the tangent -/

/-- The derivative polynomials of the tangent: `P₀ = X` and `P_{k+1} = (1 + X²) P_k'`, so that
`tan⁽ᵏ⁾ = P_k (tan)` (`iteratedDeriv_tan`). The coefficients are natural numbers. The first ones
are `X`, `1 + X²`, `2X + 2X³`. -/
def tanDerivPoly : ℕ → ℕ[X]
  | 0 => Polynomial.X
  | k + 1 => (1 + Polynomial.X ^ 2) * Polynomial.derivative (tanDerivPoly k)

/-- `P₀ = X`. -/
theorem tanDerivPoly_zero : tanDerivPoly 0 = Polynomial.X := rfl

/-- `P_{k+1} = (1 + X²) P_k'`. -/
theorem tanDerivPoly_succ (k : ℕ) :
    tanDerivPoly (k + 1) = (1 + Polynomial.X ^ 2) * Polynomial.derivative (tanDerivPoly k) :=
  rfl

/-- **The derivatives of the tangent.** For every order `k` and every `x` with `cos x ≠ 0`,
`iteratedDeriv k tan x = P_k (tan x)`. The proof is an induction on `k`: near `x` the `k`-th
derivative is `P_k (tan)`, and its derivative is `P_k' (tan) / cos² = (1 + tan²) P_k' (tan)`. -/
theorem iteratedDeriv_tan (k : ℕ) {x : ℝ} (hx : cos x ≠ 0) :
    iteratedDeriv k tan x = Polynomial.aeval (tan x) (tanDerivPoly k) := by
  induction k generalizing x with
  | zero => rw [iteratedDeriv_zero, tanDerivPoly_zero, Polynomial.aeval_X]
  | succ k ih =>
    have hev : iteratedDeriv k tan =ᶠ[𝓝 x]
        fun y ↦ Polynomial.aeval (tan y) (tanDerivPoly k) :=
      (continuous_cos.continuousAt.eventually_ne hx).mono fun y hy ↦ ih hy
    have hd : HasDerivAt (fun y ↦ Polynomial.aeval (tan y) (tanDerivPoly k))
        (Polynomial.aeval (tan x) (Polynomial.derivative (tanDerivPoly k)) *
          (1 / cos x ^ 2)) x :=
      ((tanDerivPoly k).hasDerivAt_aeval (tan x)).comp x (hasDerivAt_tan hx)
    rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv, tanDerivPoly_succ, map_mul, map_add,
      map_one, map_pow, Polynomial.aeval_X, ← inv_one_add_tan_sq hx, one_div, inv_inv]
    ring

/-- **The bound of the derivatives of the tangent.** For `|x| ≤ b < π/2` and `T ≥ tan b`,
`|iteratedDeriv k tan x| ≤ P_k (T)`. The interval is symmetric, so the bound also covers
points to the left of `0`. -/
theorem abs_iteratedDeriv_tan_le (k : ℕ) {b T x : ℝ} (hb : b < π / 2) (hT : tan b ≤ T)
    (hx : |x| ≤ b) : |iteratedDeriv k tan x| ≤ Polynomial.aeval T (tanDerivPoly k) := by
  rw [iteratedDeriv_tan k (cos_pos_of_abs_le hb hx).ne']
  exact abs_aeval_le_aeval _ ((abs_tan_le_tan hb hx).trans hT)

/-- **The largest derivative on `[0, b]`.** For `0 ≤ b < π/2` and every order `k`, the largest
value of `|tan⁽ᵏ⁾|` on `[0, b]` is `P_k (tan b)`, taken at `b`. -/
theorem isGreatest_abs_iteratedDeriv_tan (k : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb : b < π / 2) :
    IsGreatest ((fun x ↦ |iteratedDeriv k tan x|) '' Icc 0 b)
      (Polynomial.aeval (tan b) (tanDerivPoly k)) := by
  have hbb : |b| ≤ b := (abs_of_nonneg hb0).le
  refine ⟨⟨b, ⟨hb0, le_rfl⟩, ?_⟩, ?_⟩
  · change |iteratedDeriv k tan b| = Polynomial.aeval (tan b) (tanDerivPoly k)
    rw [iteratedDeriv_tan k (cos_pos_of_abs_le hb hbb).ne']
    exact abs_of_nonneg ((abs_nonneg _).trans (abs_aeval_le_aeval _ (abs_tan_le_tan hb hbb)))
  · rintro _ ⟨x, hx, rfl⟩
    exact abs_iteratedDeriv_tan_le k hb le_rfl (by rw [abs_of_nonneg hx.1]; exact hx.2)

/-- The derivatives of `a tan`: for `|x| ≤ b < π/2` and `T ≥ tan b`,
`|dᵏ/dβᵏ (a tan β)| ≤ |a| P_k (T)`. -/
theorem abs_iteratedDeriv_const_mul_tan_le (a : ℝ) (k : ℕ) {b T x : ℝ} (hb : b < π / 2)
    (hT : tan b ≤ T) (hx : |x| ≤ b) :
    |iteratedDeriv k (fun β ↦ a * tan β) x| ≤ |a| * Polynomial.aeval T (tanDerivPoly k) := by
  rw [iteratedDeriv_const_mul_field, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_iteratedDeriv_tan_le k hb hT hx) (abs_nonneg a)

/-- `P₁ (t) = 1 + t²`. -/
theorem aeval_tanDerivPoly_one (t : ℝ) : Polynomial.aeval t (tanDerivPoly 1) = 1 + t ^ 2 := by
  simp [tanDerivPoly]

/-- `P₂ (t) = 2t + 2t³`. -/
theorem aeval_tanDerivPoly_two (t : ℝ) :
    Polynomial.aeval t (tanDerivPoly 2) = 2 * t + 2 * t ^ 3 := by
  have h2 : Polynomial.aeval t (2 : Polynomial ℕ) = (2 : ℝ) := by
    rw [show (2 : Polynomial ℕ) = Polynomial.C 2 from rfl, Polynomial.aeval_C]
    simp
  simp [tanDerivPoly, h2]
  ring

/-! ### The weight `tan / cos` -/

/-- The derivative polynomials of `tan / cos`: `R₀ = X` and `R_{n+1} = X R_n + (1 + X²) R_n'`,
so that `(tan / cos)⁽ⁿ⁾ = R_n (tan) / cos` (`iteratedDeriv_tan_div_cos`). The coefficients are
natural numbers. -/
def tanSecDerivPoly : ℕ → ℕ[X]
  | 0 => Polynomial.X
  | n + 1 => Polynomial.X * tanSecDerivPoly n +
      (1 + Polynomial.X ^ 2) * Polynomial.derivative (tanSecDerivPoly n)

/-- `R₀ = X`. -/
theorem tanSecDerivPoly_zero : tanSecDerivPoly 0 = Polynomial.X := rfl

/-- `R_{n+1} = X R_n + (1 + X²) R_n'`. -/
theorem tanSecDerivPoly_succ (n : ℕ) :
    tanSecDerivPoly (n + 1) = Polynomial.X * tanSecDerivPoly n +
      (1 + Polynomial.X ^ 2) * Polynomial.derivative (tanSecDerivPoly n) :=
  rfl

/-- **The derivatives of `tan / cos`.** For every order `n` and every `x` with `cos x ≠ 0`,
`iteratedDeriv n (tan / cos) x = R_n (tan x) / cos x`. The proof is an induction on `n` with the
quotient rule, `tan' = 1 + tan²` and `sin = tan · cos`. -/
theorem iteratedDeriv_tan_div_cos (n : ℕ) {x : ℝ} (hx : cos x ≠ 0) :
    iteratedDeriv n (fun β ↦ tan β / cos β) x =
      Polynomial.aeval (tan x) (tanSecDerivPoly n) / cos x := by
  induction n generalizing x with
  | zero => simp only [iteratedDeriv_zero, tanSecDerivPoly_zero, Polynomial.aeval_X]
  | succ n ih =>
    have hev : iteratedDeriv n (fun β ↦ tan β / cos β) =ᶠ[𝓝 x]
        fun y ↦ Polynomial.aeval (tan y) (tanSecDerivPoly n) / cos y :=
      (continuous_cos.continuousAt.eventually_ne hx).mono fun y hy ↦ ih hy
    have hP : HasDerivAt (fun y ↦ Polynomial.aeval (tan y) (tanSecDerivPoly n))
        (Polynomial.aeval (tan x) (Polynomial.derivative (tanSecDerivPoly n)) *
          (1 / cos x ^ 2)) x :=
      ((tanSecDerivPoly n).hasDerivAt_aeval (tan x)).comp x (hasDerivAt_tan hx)
    have hd := hP.fun_div (hasDerivAt_cos x) hx
    have h1 : 1 / cos x ^ 2 = 1 + tan x ^ 2 := by
      rw [← inv_one_add_tan_sq hx, one_div, inv_inv]
    rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv, tanSecDerivPoly_succ, map_add, map_mul,
      map_mul, map_add, map_one, map_pow, Polynomial.aeval_X, h1, ← tan_mul_cos hx,
      div_eq_div_iff (pow_ne_zero 2 hx) hx]
    ring

/-- **The bound of the derivatives of `tan / cos`.** For `|x| ≤ b < π/2`, `T ≥ tan b` and
`S ≥ 1 / cos b`, `|iteratedDeriv n (tan / cos) x| ≤ S · R_n (T)`. The interval is symmetric, so
the bound also covers points to the left of `0`. -/
theorem abs_iteratedDeriv_tan_div_cos_le (n : ℕ) {b T S x : ℝ} (hb : b < π / 2)
    (hT : tan b ≤ T) (hS : (cos b)⁻¹ ≤ S) (hx : |x| ≤ b) :
    |iteratedDeriv n (fun β ↦ tan β / cos β) x| ≤
      S * Polynomial.aeval T (tanSecDerivPoly n) := by
  have hc : 0 < cos x := cos_pos_of_abs_le hb hx
  have hcb : 0 < cos b :=
    cos_pos_of_abs_le hb (abs_of_nonneg ((abs_nonneg x).trans hx)).le
  have hcos : cos b ≤ cos x := by
    rw [← cos_abs x]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [pi_pos]) hx
  have hsec : (cos x)⁻¹ ≤ S := (inv_anti₀ hcb hcos).trans hS
  have hR := abs_aeval_le_aeval (tanSecDerivPoly n) ((abs_tan_le_tan hb hx).trans hT)
  rw [iteratedDeriv_tan_div_cos n hc.ne', div_eq_mul_inv, abs_mul, abs_inv, abs_of_pos hc,
    mul_comm]
  exact mul_le_mul hsec hR (abs_nonneg _) ((inv_pos.mpr hc).le.trans hsec)

/-! ### Functions of `a tan β` -/

/-- **Derivatives in `β` of a function of `a tan β`.** Let `|x| ≤ b < π/2` and `T ≥ tan b`, let
`F` be `Cⁿ` at `a tan x`, and let `|F⁽ʲ⁾ (a tan x)| ≤ A j` for `j ≤ n`. Then

`|dⁿ/dβⁿ F (a tan β)| ≤ faaDiBrunoBound A (fun i ↦ |a| P_i (T)) n` at `β = x`.

This is `abs_iteratedDeriv_comp_le_faaDiBrunoBound` with the inner function `a tan` and the
bounds `abs_iteratedDeriv_const_mul_tan_le` of its derivatives. -/
theorem abs_iteratedDeriv_comp_const_mul_tan_le {F : ℝ → ℝ} {a b T x : ℝ} {n : ℕ}
    {A : ℕ → ℝ} (hb : b < π / 2) (hT : tan b ≤ T) (hx : |x| ≤ b)
    (hF : ContDiffAt ℝ n F (a * tan x))
    (hA : ∀ j ≤ n, |iteratedDeriv j F (a * tan x)| ≤ A j) :
    |iteratedDeriv n (fun β ↦ F (a * tan β)) x| ≤
      faaDiBrunoBound A (fun i ↦ |a| * Polynomial.aeval T (tanDerivPoly i)) n :=
  abs_iteratedDeriv_comp_le_faaDiBrunoBound (F := F) (g := fun β ↦ a * tan β) hF
    (contDiffAt_const.mul (contDiffAt_tan.mpr (cos_pos_of_abs_le hb hx).ne')) hA
    fun i _ _ ↦ abs_iteratedDeriv_const_mul_tan_le a i hb hT hx

/-- **The bound at order two.** With the inner bounds `|a| P_i (T)` the Bell bound of order `2`
is `A 2 (|a| (1 + T²))² + A 1 |a| (2T + 2T³)`: the terms `F'' (r) r'²` and `F' (r) r''` of the
second derivative, with `r' = a (1 + tan²)` and `r'' = a (2 tan + 2 tan³)`. -/
theorem faaDiBrunoBound_const_mul_tan_two (A : ℕ → ℝ) (a T : ℝ) :
    faaDiBrunoBound A (fun i ↦ |a| * Polynomial.aeval T (tanDerivPoly i)) 2 =
      A 2 * (|a| * (1 + T ^ 2)) ^ 2 + A 1 * (|a| * (2 * T + 2 * T ^ 3)) := by
  rw [faaDiBrunoBound_two, aeval_tanDerivPoly_one, aeval_tanDerivPoly_two]

end PDE.Analysis
