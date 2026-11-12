/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Exp
public import CAS.ExactTactic
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Derivative bounds for the normalized flat primitive kernel

The kernel is the integrand of the coefficient `B` in the proof of Lemma A.9. After the
substitution `u = x / √(1 + x² t)`, it is
`kernel c j b x t = ½ e^{-ct} (1 + x² t)^{(j-3)/2} b (x / √(1 + x² t))`, with `x` in the role of `δ`
and `t` in the role of `v`.

A small expression algebra `Expr` in `x`, `t`, the root, its inverse and the jets of `b` at the
transformed coordinate is closed under differentiation in `x`. Each expression is bounded by a
polynomial in `t`, uniformly for `|x| ≤ R`, using only finitely many jets of `b` on `[-R, R]`. Every
`x`-derivative of the kernel is therefore at most `e^{-ct}` times a polynomial in `t`, the bound
behind the dominated differentiation in Lemma A.9, and is continuous in `t ≥ 0`.

## Main definitions

* `Expr`: the expression algebra, with evaluation `Expr.eval` and derivative `Expr.diff`.
* `PolynomialBound`: a bound uniform in `x` and polynomial in `t`.
* `kernel`: the integrand of Lemma A.9.

## Main results

* `Expr.polynomialBound`: every expression has a polynomial bound.
* `kernel_iteratedDeriv_bound`: every `x`-derivative of the kernel is at most `C (1 + t)^N e^{-ct}`.
* `kernel_iteratedDeriv_continuousOn_t`: every `x`-derivative is continuous in `t ≥ 0`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma A.9: every derivative of the integrand of `B` is at most `e^{-cv}` times a
  polynomial in `v`.
-/

public section

noncomputable section

open Set
open scoped ContDiff

namespace NavierStokes.FlatKernelBounds

/-- The root `√(1 + x² t)`. -/
@[expose] def denominator (x t : ℝ) : ℝ := Real.sqrt (1 + x ^ 2 * t)

/-- The transformed coordinate `x / √(1 + x² t)`. -/
@[expose] def coordinate (x t : ℝ) : ℝ := x / denominator x t

/-- `1 + x² t` is positive for `t ≥ 0`. -/
theorem base_pos {x t : ℝ} (ht : 0 ≤ t) : 0 < 1 + x ^ 2 * t := by positivity

/-- The root is positive for `t ≥ 0`. -/
theorem denominator_pos {x t : ℝ} (ht : 0 ≤ t) : 0 < denominator x t :=
  Real.sqrt_pos.2 (base_pos ht)

/-- The root is nonzero for `t ≥ 0`. -/
private theorem denominator_ne_zero {x t : ℝ} (ht : 0 ≤ t) : denominator x t ≠ 0 :=
  (denominator_pos ht).ne'

/-- The square of the root is `1 + x² t`. -/
theorem denominator_sq {x t : ℝ} (ht : 0 ≤ t) :
    denominator x t ^ 2 = 1 + x ^ 2 * t :=
  Real.sq_sqrt (le_of_lt (base_pos ht))

/-- The root is at least one for `t ≥ 0`. -/
private theorem one_le_denominator {x t : ℝ} (ht : 0 ≤ t) : 1 ≤ denominator x t :=
  Real.one_le_sqrt.2 (le_add_of_nonneg_right (by positivity))

/-- The `x`-derivative of the root is `x t / √(1 + x² t)`. -/
private theorem hasDerivAt_denominator {x t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun y ↦ denominator y t)
      (x * t * (denominator x t)⁻¹) x := by
  unfold denominator
  cas

/-- The `x`-derivative of the inverse root. -/
private theorem hasDerivAt_inv_denominator {x t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun y ↦ (denominator y t)⁻¹)
      (-(x * t) * ((denominator x t)⁻¹) ^ 3) x := by cas

/-- The `x`-derivative of the transformed coordinate is `(1 + x² t)^{-3/2}`. -/
theorem hasDerivAt_coordinate {x t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun y ↦ coordinate y t) ((denominator x t)⁻¹ ^ 3) x := by
  unfold coordinate denominator
  cas

/-- Finite expressions in the variables needed by every kernel derivative. -/
inductive Expr where
  | const (c : ℝ)
  | x
  | t
  | root
  | invRoot
  | jet (k : ℕ)
  | add (e f : Expr)
  | mul (e f : Expr)

/-- Evaluation of an expression at a profile `b` and a point `(x, t)`. -/
@[expose] def Expr.eval : Expr → (ℝ → ℝ) → ℝ → ℝ → ℝ
  | .const c, _, _, _ => c
  | .x, _, xv, _ => xv
  | .t, _, _, tv => tv
  | .root, _, xv, tv => denominator xv tv
  | .invRoot, _, xv, tv => (denominator xv tv)⁻¹
  | .jet k, b, xv, tv => iteratedDeriv k b (coordinate xv tv)
  | .add e f, b, xv, tv => e.eval b xv tv + f.eval b xv tv
  | .mul e f, b, xv, tv => e.eval b xv tv * f.eval b xv tv

/-- Natural powers of an expression. -/
@[expose] def Expr.pow (e : Expr) : ℕ → Expr
  | 0 => .const 1
  | n + 1 => .mul (e.pow n) e

/-- Evaluation commutes with powers. -/
@[simp] theorem Expr.eval_pow (e : Expr) (n : ℕ) (b : ℝ → ℝ) (x t : ℝ) :
    (e.pow n).eval b x t = (e.eval b x t) ^ n := by
  induction n <;> simp [Expr.pow, Expr.eval, pow_succ, *]

/-- The formal `x`-derivative of an expression. -/
def Expr.diff : Expr → Expr
  | .const _ => .const 0
  | .x => .const 1
  | .t => .const 0
  | .root => .mul (.mul .x .t) .invRoot
  | .invRoot => .mul (.const (-1)) (.mul (.mul .x .t) (Expr.invRoot.pow 3))
  | .jet k => .mul (.jet (k + 1)) (Expr.invRoot.pow 3)
  | .add e f => .add e.diff f.diff
  | .mul e f => .add (.mul e.diff f) (.mul e f.diff)

/-- The formal derivative evaluates to the `x`-derivative. -/
private theorem Expr.hasDerivAt_eval (e : Expr) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) {x t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun y ↦ e.eval b y t) (e.diff.eval b x t) x := by
  induction e with
  | const c => exact hasDerivAt_const x c
  | x => exact hasDerivAt_id x
  | t => exact hasDerivAt_const x t
  | root => exact hasDerivAt_denominator ht
  | invRoot =>
      simpa [Expr.diff, Expr.eval, Expr.eval_pow, neg_mul] using
        (hasDerivAt_inv_denominator (x := x) ht)
  | jet k =>
      have hk : HasDerivAt (iteratedDeriv k b)
          (iteratedDeriv (k + 1) b (coordinate x t)) (coordinate x t) := by
        rw [iteratedDeriv_succ]
        exact ((hb.differentiable_iteratedDeriv k
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) _).hasDerivAt
      simpa only [Function.comp_def, Expr.diff, Expr.eval, Expr.eval_pow] using
        hk.comp x (hasDerivAt_coordinate ht)
  | add e f ihe ihf => exact HasDerivAt.add ihe ihf
  | mul e f ihe ihf => exact ihe.mul ihf

/-- The `n`-th `x`-derivative of an expression is the evaluation of its `n`-th formal derivative. -/
theorem Expr.iteratedDeriv_eval (e : Expr) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    iteratedDeriv n (fun x ↦ e.eval b x t) =
      fun x ↦ ((Expr.diff^[n]) e).eval b x t := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      ext x
      simpa only [Function.iterate_succ_apply'] using
        (((Expr.diff^[n]) e).hasDerivAt_eval hb ht).deriv

/-- Every expression is smooth in `x` for `t ≥ 0`. -/
theorem Expr.contDiff_eval (e : Expr) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (fun x ↦ e.eval b x t) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [e.iteratedDeriv_eval hb ht n]
  exact fun x ↦ (((Expr.diff^[n]) e).hasDerivAt_eval hb ht).differentiableAt

/-- The transformed coordinate is bounded by `|x|`. -/
theorem abs_coordinate_le {x t : ℝ} (ht : 0 ≤ t) :
    |coordinate x t| ≤ |x| := by
  rw [coordinate, abs_div, abs_of_pos (denominator_pos ht)]
  exact div_le_self (abs_nonneg x) (one_le_denominator ht)

/-- On `|x| ≤ R` the root is at most `(1 + R²)(1 + t)`. -/
private theorem denominator_le_polynomial {R x t : ℝ} (hR : 0 ≤ R)
    (hx : |x| ≤ R) (ht : 0 ≤ t) :
    denominator x t ≤ (1 + R ^ 2) * (1 + t) := by
  have hsq : x ^ 2 ≤ R ^ 2 := by
    nlinarith [sq_abs x,
      mul_nonneg (sub_nonneg.mpr hx) (add_nonneg hR (abs_nonneg x))]
  have hd : denominator x t ≤ 1 + x ^ 2 * t := by
    nlinarith [denominator_sq (x := x) ht, one_le_denominator (x := x) ht,
      sq_nonneg (denominator x t - 1)]
  exact hd.trans (by nlinarith [mul_le_mul_of_nonneg_right hsq ht, sq_nonneg R])

/-- The inverse root is at most one. -/
private theorem abs_inv_denominator_le_one {x t : ℝ} (ht : 0 ≤ t) :
    |(denominator x t)⁻¹| ≤ 1 := by
  rw [abs_of_pos (inv_pos.mpr (denominator_pos ht))]
  exact inv_le_one_of_one_le₀ (one_le_denominator ht)

/-- A bound uniform in a closed `x` interval and polynomial in nonnegative `t`. -/
@[expose] def PolynomialBound (R : ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧
    ∀ x t : ℝ, |x| ≤ R → 0 ≤ t → |F x t| ≤ C * (1 + t) ^ N

/-- Polynomial bounds are closed under addition. -/
theorem PolynomialBound.add {R : ℝ} {F G : ℝ → ℝ → ℝ}
    (hF : PolynomialBound R F) (hG : PolynomialBound R G) :
    PolynomialBound R (fun x t ↦ F x t + G x t) := by
  obtain ⟨C, N, hC, hF⟩ := hF
  obtain ⟨D, M, hD, hG⟩ := hG
  refine ⟨C + D, N + M, add_nonneg hC hD, fun x t hx ht ↦ ?_⟩
  calc
    |F x t + G x t| ≤ |F x t| + |G x t| := abs_add_le _ _
    _ ≤ C * (1 + t) ^ N + D * (1 + t) ^ M := add_le_add (hF x t hx ht) (hG x t hx ht)
    _ ≤ C * (1 + t) ^ (N + M) + D * (1 + t) ^ (N + M) := by
      gcongr <;> linarith
    _ = (C + D) * (1 + t) ^ (N + M) := by ring

/-- Polynomial bounds are closed under multiplication. -/
theorem PolynomialBound.mul {R : ℝ} {F G : ℝ → ℝ → ℝ}
    (hF : PolynomialBound R F) (hG : PolynomialBound R G) :
    PolynomialBound R (fun x t ↦ F x t * G x t) := by
  obtain ⟨C, N, hC, hF⟩ := hF
  obtain ⟨D, M, hD, hG⟩ := hG
  refine ⟨C * D, N + M, mul_nonneg hC hD, fun x t hx ht ↦ ?_⟩
  calc
    |F x t * G x t| = |F x t| * |G x t| := abs_mul _ _
    _ ≤ (C * (1 + t) ^ N) * (D * (1 + t) ^ M) :=
      mul_le_mul (hF x t hx ht) (hG x t hx ht) (abs_nonneg _)
        (mul_nonneg hC (pow_nonneg (by linarith) _))
    _ = (C * D) * (1 + t) ^ (N + M) := by rw [pow_add]; ring

/-- The greatest profile derivative order present in a finite expression. -/
def Expr.jetOrder : Expr → ℕ
  | .jet k => k
  | .add e f => max e.jetOrder f.jetOrder
  | .mul e f => max e.jetOrder f.jetOrder
  | _ => 0

/-- Only finitely many profile jets are needed for a given expression bound. -/
private theorem Expr.polynomialBound_of_jetBound (e : Expr) {b : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R)
    (hjets : ∀ k ≤ e.jetOrder, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : ℝ, |y| ≤ R → |iteratedDeriv k b y| ≤ C) :
    PolynomialBound R (e.eval b) := by
  induction e with
  | const c => exact ⟨|c|, 0, abs_nonneg c, by intro x t _ _; simp [Expr.eval]⟩
  | x => exact ⟨R, 0, hR, by intro x t hx _; simpa [Expr.eval] using hx⟩
  | t =>
      exact ⟨1, 1, by norm_num, by intro x t _ ht; simp [Expr.eval, abs_of_nonneg ht]⟩
  | root =>
      refine ⟨1 + R ^ 2, 1, by positivity, fun x t hx ht ↦ ?_⟩
      simpa [Expr.eval, abs_of_pos (denominator_pos ht)] using
        denominator_le_polynomial hR hx ht
  | invRoot =>
      refine ⟨1, 0, by norm_num, fun x t _ ht ↦ ?_⟩
      simpa [Expr.eval] using (abs_inv_denominator_le_one (x := x) ht)
  | jet k =>
      obtain ⟨C, hC, hbound⟩ := hjets k (le_refl _)
      refine ⟨C, 0, hC, fun x t hx ht ↦ ?_⟩
      simpa [Expr.eval] using hbound (coordinate x t) ((abs_coordinate_le ht).trans hx)
  | add e f ihe ihf =>
      exact (ihe (fun k hk ↦ hjets k (hk.trans (le_max_left _ _)))).add
        (ihf (fun k hk ↦ hjets k (hk.trans (le_max_right _ _))))
  | mul e f ihe ihf =>
      exact (ihe (fun k hk ↦ hjets k (hk.trans (le_max_left _ _)))).mul
        (ihf (fun k hk ↦ hjets k (hk.trans (le_max_right _ _))))

/-- Each jet of a smooth profile is bounded on `[-R, R]`. -/
private theorem bounded_profile_jet {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (R : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, |y| ≤ R → |iteratedDeriv k b y| ≤ C := by
  have hcont := hb.continuous_iteratedDeriv k
    (le_of_lt (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-R) R) hcont.continuousOn
  exact ⟨|C|, abs_nonneg C, fun y hy ↦ ((Real.norm_eq_abs _).symm.trans_le
    (hC y (abs_le.mp hy))).trans (le_abs_self C)⟩

/-- Every expression in a smooth profile has a polynomial bound. -/
theorem Expr.polynomialBound (e : Expr) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) {R : ℝ} (hR : 0 ≤ R) :
    PolynomialBound R (e.eval b) :=
  e.polynomialBound_of_jetBound hR (fun k _ ↦ bounded_profile_jet hb R k)

/-- The root is continuous in `t`. -/
private theorem continuous_denominator_t (x : ℝ) : Continuous (denominator x) :=
  (continuous_const.add (continuous_const.mul continuous_id)).sqrt

/-- The transformed coordinate is continuous in `t ≥ 0`. -/
private theorem continuousOn_coordinate_t (x : ℝ) :
    ContinuousOn (coordinate x) (Ici 0) :=
  continuous_const.continuousOn.div (continuous_denominator_t x).continuousOn
    fun _ ht ↦ denominator_ne_zero ht

/-- Every expression in a smooth profile is continuous in `t ≥ 0`. -/
private theorem Expr.continuousOn_eval_t (e : Expr) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (x : ℝ) :
    ContinuousOn (fun t ↦ e.eval b x t) (Ici 0) := by
  induction e with
  | const c => exact continuous_const.continuousOn
  | x => exact continuous_const.continuousOn
  | t => exact continuous_id.continuousOn
  | root => exact (continuous_denominator_t x).continuousOn
  | invRoot =>
      exact (continuous_denominator_t x).continuousOn.inv₀
        fun _ ht ↦ denominator_ne_zero ht
  | jet k =>
      exact (hb.continuous_iteratedDeriv k
        (le_of_lt (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)))).comp_continuousOn
          (continuousOn_coordinate_t x)
  | add e f ihe ihf => exact ihe.add ihf
  | mul e f ihe ihf => exact ihe.mul ihf

/-- Powers do not raise the jet order. -/
private theorem Expr.jetOrder_pow_le (e : Expr) (n : ℕ) :
    (e.pow n).jetOrder ≤ e.jetOrder := by
  induction n with
  | zero => simp [Expr.pow, Expr.jetOrder]
  | succ n ih => exact max_le ih le_rfl

/-- Formal differentiation raises the jet order by at most one. -/
private theorem Expr.jetOrder_diff_le (e : Expr) : e.diff.jetOrder ≤ e.jetOrder + 1 := by
  induction e <;> simp [Expr.diff, Expr.jetOrder, Expr.pow] <;> omega

/-- `n` formal derivatives raise the jet order by at most `n`. -/
private theorem Expr.jetOrder_iterate_diff_le (e : Expr) (n : ℕ) :
    ((Expr.diff^[n]) e).jetOrder ≤ e.jetOrder + n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ((Expr.diff^[n]) e).jetOrder_diff_le.trans (by omega)

/-- The kernel without its factor `½ e^{-ct}`, as an expression. -/
@[expose] def kernelExpr (j : ℕ) : Expr :=
  .mul (.mul (Expr.root.pow j) (Expr.invRoot.pow 3)) (.jet 0)

/-- The kernel expression uses only the zeroth jet. -/
private theorem kernelExpr_jetOrder (j : ℕ) : (kernelExpr j).jetOrder = 0 := by
  simp [kernelExpr, Expr.jetOrder, Nat.le_zero.mp (Expr.root.jetOrder_pow_le j),
    Nat.le_zero.mp (Expr.invRoot.jetOrder_pow_le 3)]

/-- The integrand `½ e^{-ct} (1 + x² t)^{(j-3)/2} b (x / √(1 + x² t))` of Lemma A.9, with the real
power written through natural powers of the root. -/
@[expose] def kernel (c : ℝ) (j : ℕ) (b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-c * t) *
    (denominator x t ^ j / denominator x t ^ 3) * b (coordinate x t)

/-- The kernel is `½ e^{-ct}` times the kernel expression. -/
private theorem kernel_eq_expr (c : ℝ) (j : ℕ) (b : ℝ → ℝ) (x t : ℝ) :
    kernel c j b x t = ((1 / 2 : ℝ) * Real.exp (-c * t)) * (kernelExpr j).eval b x t := by
  simp [kernel, kernelExpr, Expr.eval, Expr.eval_pow, div_eq_mul_inv, inv_pow, mul_assoc]

/-- The `n`-th `x`-derivative of the kernel is `½ e^{-ct}` times the `n`-th formal derivative. -/
private theorem iteratedDeriv_kernel {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (c : ℝ) (j n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    iteratedDeriv n (fun x ↦ kernel c j b x t) =
      fun x ↦ ((1 / 2 : ℝ) * Real.exp (-c * t)) *
        ((Expr.diff^[n]) (kernelExpr j)).eval b x t := by
  funext x
  simp_rw [kernel_eq_expr]
  rw [iteratedDeriv_const_mul_field, (kernelExpr j).iteratedDeriv_eval hb ht n]

/-- The kernel is smooth in `x`. -/
theorem kernel_contDiff_x {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (c : ℝ) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (fun x ↦ kernel c j b x t) := by
  simp_rw [kernel_eq_expr]
  exact contDiff_const.mul ((kernelExpr j).contDiff_eval hb ht)

/-- Every `x`-derivative of the kernel without its exponential factor has a polynomial bound in
`t`. -/
theorem unweighted_iteratedDeriv_bound {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (j n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ x t : ℝ, |x| ≤ R → 0 ≤ t →
      |iteratedDeriv n (fun y ↦ (denominator y t ^ j / denominator y t ^ 3) *
        b (coordinate y t)) x| ≤ C * (1 + t) ^ N := by
  obtain ⟨C, N, hC, hbound⟩ := ((Expr.diff^[n]) (kernelExpr j)).polynomialBound hb hR
  refine ⟨C, N, hC, fun x t hx ht ↦ ?_⟩
  have hcore : (fun y ↦ (denominator y t ^ j / denominator y t ^ 3) *
      b (coordinate y t)) = fun y ↦ (kernelExpr j).eval b y t := by
    funext y
    simp [kernelExpr, Expr.eval, div_eq_mul_inv, inv_pow]
  rw [hcore, (kernelExpr j).iteratedDeriv_eval hb ht n]
  exact hbound x t hx ht

/-- An order-`n` bound on the kernel derivatives uses only the first `n` profile jets on
`[-R, R]`. -/
private theorem kernel_iteratedDeriv_bound_of_jetBounds {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (c : ℝ) (j n : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hjets : ∀ k ≤ n, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : ℝ, |y| ≤ R → |iteratedDeriv k b y| ≤ C) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ x t : ℝ, |x| ≤ R → 0 ≤ t →
      |iteratedDeriv n (fun y ↦ kernel c j b y t) x| ≤
        C * (1 + t) ^ N * Real.exp (-c * t) := by
  have horder : ((Expr.diff^[n]) (kernelExpr j)).jetOrder ≤ n := by
    simpa only [kernelExpr_jetOrder, Nat.zero_add] using
      (kernelExpr j).jetOrder_iterate_diff_le n
  obtain ⟨C, N, hC, hbound⟩ :=
    ((Expr.diff^[n]) (kernelExpr j)).polynomialBound_of_jetBound hR
      (fun k hk ↦ hjets k (hk.trans horder))
  refine ⟨C / 2, N, by positivity, fun x t hx ht ↦ ?_⟩
  rw [iteratedDeriv_kernel hb c j n ht]
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (1 / 2 : ℝ) * Real.exp (-c * t) by positivity)]
  calc
    (1 / 2 * Real.exp (-c * t)) *
        |((Expr.diff^[n]) (kernelExpr j)).eval b x t| ≤
      (1 / 2 * Real.exp (-c * t)) * (C * (1 + t) ^ N) :=
        mul_le_mul_of_nonneg_left (hbound x t hx ht) (by positivity)
    _ = C / 2 * (1 + t) ^ N * Real.exp (-c * t) := by ring

/-- Every `x`-derivative of the kernel is at most `C (1 + t)^N e^{-ct}` on `|x| ≤ R`. -/
theorem kernel_iteratedDeriv_bound {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (c : ℝ) (j n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ x t : ℝ, |x| ≤ R → 0 ≤ t →
      |iteratedDeriv n (fun y ↦ kernel c j b y t) x| ≤
        C * (1 + t) ^ N * Real.exp (-c * t) :=
  kernel_iteratedDeriv_bound_of_jetBounds hb c j n hR
    (fun k _ ↦ bounded_profile_jet hb R k)

/-- Every `x`-derivative of the kernel is continuous in `t ≥ 0`. -/
theorem kernel_iteratedDeriv_continuousOn_t {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (c : ℝ) (j n : ℕ) (x : ℝ) :
    ContinuousOn (fun t ↦ iteratedDeriv n (fun y ↦ kernel c j b y t) x) (Ici 0) := by
  have hweight : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-c * t)) :=
    continuous_const.mul (continuous_const.mul continuous_id).rexp
  apply (hweight.continuousOn.mul
    (((Expr.diff^[n]) (kernelExpr j)).continuousOn_eval_t hb x)).congr
  intro t ht
  exact congrFun (iteratedDeriv_kernel hb c j n ht) x

end NavierStokes.FlatKernelBounds
