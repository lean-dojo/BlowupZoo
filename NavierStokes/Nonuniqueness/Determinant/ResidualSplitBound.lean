/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Rounding bounds for split forms whose parts cancel

The split rule writes the residual pairing as a form
`Φ(x, y; x', y') = ∑_n w_n ∑_i ∑_k (τ_i x x' + C_i y y' + M_i (x y' + x' y))`
in the values `x` of the velocity parts and `y` of the reduced pressure gradients at the nodes
(`splitForm`); its three parts are large and cancel, so the rows cannot be rounded part by part.
For `τ_i > 0` every term is `τ_i (x + a_i y)(x' + a_i y') + d_i y y'` with `a_i = M_i / τ_i` and
`d_i = C_i - M_i² / τ_i` (`splitDefect`): the rank-one part `Q⁺` (`qPlus`) is positive
semidefinite for nonnegative weights, and `d_i` is small when the rule is close to the
pointwise square. Hence `2 |Φ(u; v)| ≤ t Q⁺(u) + Q⁺(v) / t + D_{t'}(u, v)` for all `t, t' > 0`, with
`D_{t'}(u, v) = ∑ w_n |d_i| (t' |u_y|² + |v_y|² / t')` (`two_mul_abs_splitForm_le`), and
`Q⁺(v) = Φ(v; v) - ∑ w_n d_i |v_y|²` (`qPlus_eq`). Applied to a rounded row `v` and its error `u`
this bounds the change of `Φ` by the size of the errors times the square root of the small
`Φ(v; v)`, not of its parts.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open Finset

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

/-- The defect `d_i = C_i - M_i² / τ_i` of the node `i`. -/
def splitDefect (τ C M : ι → ℝ) (i : ι) : ℝ := C i - M i ^ 2 / τ i

/-- The split form `∑_n w_n ∑_i ∑_k (τ_i x x' + C_i y y' + M_i (x y' + x' y))`. -/
def splitForm (w : ν → ℝ) (τ C M : ι → ℝ) (x y x' y' : ν → ι → κ → ℝ) : ℝ :=
  ∑ n, w n * ∑ i, ∑ k, (τ i * (x n i k * x' n i k) + C i * (y n i k * y' n i k) +
    M i * (x n i k * y' n i k + x' n i k * y n i k))

/-- The rank-one part `∑_n w_n ∑_i ∑_k τ_i (x + a_i y)²`, `a_i = M_i / τ_i`. -/
def qPlus (w : ν → ℝ) (τ M : ι → ℝ) (x y : ν → ι → κ → ℝ) : ℝ :=
  ∑ n, w n * ∑ i, ∑ k, τ i * (x n i k + M i / τ i * y n i k) ^ 2

/-- The defect part `∑_n w_n ∑_i ∑_k d_i y y'`. -/
def defectForm (w : ν → ℝ) (τ C M : ι → ℝ) (y y' : ν → ι → κ → ℝ) : ℝ :=
  ∑ n, w n * ∑ i, ∑ k, splitDefect τ C M i * (y n i k * y' n i k)

/-- The bound of the defect part: `∑_n w_n ∑_i ∑_k |d_i| (t' y² + y'² / t')`. -/
def defectBound (w : ν → ℝ) (τ C M : ι → ℝ) (y y' : ν → ι → κ → ℝ) (t' : ℝ) : ℝ :=
  ∑ n, w n * ∑ i, ∑ k, |splitDefect τ C M i| * (t' * y n i k ^ 2 + y' n i k ^ 2 / t')

variable (w : ν → ℝ) (τ C M : ι → ℝ)

private theorem term_eq {τ C M x y x' y' : ℝ} (hτ : τ ≠ 0) :
    τ * (x * x') + C * (y * y') + M * (x * y' + x' * y) =
      τ * ((x + M / τ * y) * (x' + M / τ * y')) + (C - M ^ 2 / τ) * (y * y') := by
  field_simp
  ring

/-- `Q⁺(v) = Φ(v; v) - ∑ w_n d_i |v_y|²`. -/
theorem qPlus_eq (hτ : ∀ i, τ i ≠ 0) (x y : ν → ι → κ → ℝ) :
    qPlus w τ M x y = splitForm w τ C M x y x y - defectForm w τ C M y y := by
  simp only [qPlus, splitForm, defectForm, ← sum_sub_distrib, ← mul_sub]
  refine sum_congr rfl fun n _ ↦ ?_
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ ?_
  rw [term_eq (hτ i), splitDefect]
  ring

/-- Nonnegative angular and radial weights make the completed-square rank-one form nonnegative, even
when some radial weights vanish and division uses the total real-field convention. -/
theorem qPlus_nonneg (hw : ∀ n, 0 ≤ w n) (hτ : ∀ i, 0 ≤ τ i) (x y : ν → ι → κ → ℝ) :
    0 ≤ qPlus w τ M x y :=
  sum_nonneg fun n _ ↦ mul_nonneg (hw n) (sum_nonneg fun i _ ↦ sum_nonneg fun _ _ ↦
    mul_nonneg (hτ i) (sq_nonneg _))

private theorem two_mul_le {f g t : ℝ} (ht : 0 < t) : 2 * (f * g) ≤ t * f ^ 2 + g ^ 2 / t := by
  have h : 0 ≤ (t * f - g) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
  have e : (t * f - g) ^ 2 / t = t * f ^ 2 - 2 * (f * g) + g ^ 2 / t := by
    field_simp
    ring
  linarith

private theorem two_mul_term_le {τ d f g y y' t t' : ℝ} (hτ : 0 ≤ τ) (ht : 0 < t)
    (ht' : 0 < t') :
    2 * (τ * (f * g) + d * (y * y')) ≤
      t * (τ * f ^ 2) + τ * g ^ 2 / t + |d| * (t' * y ^ 2 + y' ^ 2 / t') := by
  have h1 := mul_le_mul_of_nonneg_left (two_mul_le (f := f) (g := g) ht) hτ
  have h2 : 2 * (d * (y * y')) ≤ |d| * (t' * y ^ 2 + y' ^ 2 / t') := by
    rcases le_total 0 d with hd | hd
    · rw [abs_of_nonneg hd]
      have := mul_le_mul_of_nonneg_left (two_mul_le (f := y) (g := y') ht') hd
      linarith
    · rw [abs_of_nonpos hd]
      have := mul_le_mul_of_nonneg_left (two_mul_le (f := -y) (g := y') ht')
        (neg_nonneg.mpr hd)
      have e : (-y) ^ 2 = y ^ 2 := neg_sq y
      rw [e] at this
      nlinarith
  have e : τ * g ^ 2 / t = τ * (g ^ 2 / t) := by ring
  rw [e]
  nlinarith [h1, h2]

private theorem two_mul_splitForm_le (hw : ∀ n, 0 ≤ w n) (hτ : ∀ i, 0 < τ i)
    (x y x' y' : ν → ι → κ → ℝ) {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') :
    2 * splitForm w τ C M x y x' y' ≤
      t * qPlus w τ M x y + qPlus w τ M x' y' / t + defectBound w τ C M y y' t' := by
  have hR : t * qPlus w τ M x y + qPlus w τ M x' y' / t + defectBound w τ C M y y' t' =
      ∑ n, w n * ∑ i, ∑ k, (t * (τ i * (x n i k + M i / τ i * y n i k) ^ 2) +
        τ i * (x' n i k + M i / τ i * y' n i k) ^ 2 / t +
          |splitDefect τ C M i| * (t' * y n i k ^ 2 + y' n i k ^ 2 / t')) := by
    simp only [qPlus, defectBound, mul_sum, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun n _ ↦ sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hR, splitForm, mul_sum]
  refine sum_le_sum fun n _ ↦ ?_
  rw [← mul_assoc, mul_comm 2 (w n), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hw n)
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  rw [term_eq (hτ i).ne']
  exact two_mul_term_le (hτ i).le ht ht'

/-- **The Cauchy-Schwarz bound of the split form.** For nonnegative weights `w_n`, `τ_i > 0`
and `t, t' > 0`: `2 |Φ(u; v)| ≤ t Q⁺(u) + Q⁺(v) / t + D_{t'}(u, v)`. -/
theorem two_mul_abs_splitForm_le (hw : ∀ n, 0 ≤ w n) (hτ : ∀ i, 0 < τ i)
    (x y x' y' : ν → ι → κ → ℝ) {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') :
    2 * |splitForm w τ C M x y x' y'| ≤
      t * qPlus w τ M x y + qPlus w τ M x' y' / t + defectBound w τ C M y y' t' := by
  have hneg : splitForm w τ C M (-x) (-y) x' y' = -splitForm w τ C M x y x' y' := by
    simp only [splitForm, Pi.neg_apply, ← sum_neg_distrib, ← mul_neg]
    refine sum_congr rfl fun n _ ↦ ?_
    congr 1
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ ?_
    ring
  have hq : qPlus w τ M (-x) (-y) = qPlus w τ M x y := by
    simp only [qPlus, Pi.neg_apply]
    refine sum_congr rfl fun n _ ↦ ?_
    congr 1
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ ?_
    ring
  have hd : defectBound w τ C M (-y) y' t' = defectBound w τ C M y y' t' := by
    simp only [defectBound, Pi.neg_apply, neg_sq]
  have h1 := two_mul_splitForm_le w τ C M hw hτ x y x' y' ht ht'
  have h2 := two_mul_splitForm_le w τ C M hw hτ (-x) (-y) x' y' ht ht'
  rw [hneg, hq, hd] at h2
  rw [show 2 * |splitForm w τ C M x y x' y'| = |2 * splitForm w τ C M x y x' y'| by
    rw [abs_mul, abs_two]]
  exact abs_le.mpr ⟨by linarith, h1⟩

end NavierStokes.Nonuniqueness.Determinant
