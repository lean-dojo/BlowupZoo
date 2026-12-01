/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Compensation.Calculus
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Quotient

/-!
# The quotient of the compensation matrix by `cos t`

## Motivation

"To verify `Q ⪰ 0`, we factor `Q(s, θ) = cos(π s / 2) Q̂(s, θ)`" (Hou, Wang and Yang,
arXiv:2509.25116v3, Section 7.4, p. 68). `Q` vanishes on the sphere `ρ = R₀`, so its smallest
eigenvalue has no margin there, and a grid cannot certify `Q ⪰ 0` directly in the cells that
touch the sphere. Which matrix is `Q̂`, and is it again a trigonometric expansion that a grid
can handle?

## The idea

All six entries of the November `Q` have the radial modes `cos((2m+1) t)`, `t = π ρ / (2 R₀)`.
Each is `cos t` times a cosine polynomial: the quotients `Dₘ = cos((2m+1) t) / cos t` satisfy
`D₀ = 1` and `Dₘ₊₁ = 2 cos((2m+2) t) - Dₘ`, by the product formula for cosines. So
`Dₘ = ∑ₖ w(k, m) cos(2k t)` with integer weights that follow the same recurrence, and `Q̂` is
the expansion with the radial modes `cos(2k t)` and the coefficients `q̂ₖₗ = ∑ₘ w(k, m) qₘₗ`.
The recurrence is also how a program gets the values of `Dₘ` at a node from the values of
`cos(2k t)`: `quotientSeq`.

## Main results

* `quotientSeq`, `quotientWeight`, `quotientSeq_eq_sum` (all sequences in a commutative ring):
  the recurrence and its weights.
* `quotientWeight_eq` (all `k`, `m`): the weights are those of PDEAtlas in closed form.
* `cos_mul_quotientSeq_cos` (all `t`, `m`): `cos t · Dₘ(t) = cos((2m+1) t)`.
* `Expansion.hat`, `Expansion.normalizedEntry_eq_cos_mul_hat`,
  `Expansion.normalizedMatrix_eq_cos_smul_hat` (all expansions whose six radial families are
  `cos((2m+1) t)`): `Q = cos t · Q̂` for the entries and for the matrix.
* `Expansion.dotProduct_normalizedMatrix_nonneg_of_hat` (the same expansions): `Q̂ ⪰ 0` on the
  quarter square gives `Q ⪰ 0` there.

## Relations

PDEAtlas has the same quotient for tables, `PDE.Analysis.TrigPoly2.divCosβ`, with the weights
`trigQuotientWeight` and `trigQuotientSign` in closed form. Here the weights are defined by the
recurrence that the certificate programs run, and `quotientWeight_eq` proves that they are the
same. The
derivative expansions and the matrix `normalizedMatrix` are those of `Calculus.lean`. The
certificate of (4.70) (`Compensation/Bands.lean` and the library of the certificates) applies the
grid estimate to `Q̂` of the November data.

## What stays open

Expansions with other radial families are not covered: the quotient by `cos t` exists for the
families that vanish at `t = π/2`, and only `cos((2m+1) t)` is needed for the November data.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3), Section 7.4, p. 68.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact

open NavierStokes.SpectralProfile Finset Matrix

/-! ### The recurrence of the quotients -/

/-- The sequence `a₀ = x₀`, `aₘ₊₁ = 2 xₘ₊₁ - aₘ`. For `xₖ = cos(2k t)` it is
`aₘ = cos((2m+1) t) / cos t`. -/
def quotientSeq {α : Type*} [Ring α] (x : ℕ → α) : ℕ → α
  | 0 => x 0
  | m + 1 => 2 * x (m + 1) - quotientSeq x m

/-- The weight of `xₖ` in `quotientSeq x m`: `1` or `2` times `(-1) ^ (m - k)` for `k ≤ m`, and
`0` for `k > m`, by the recurrence in `m`. -/
def quotientWeight (k : ℕ) : ℕ → ℤ
  | 0 => if k = 0 then 1 else 0
  | m + 1 => (if k = m + 1 then 2 else 0) - quotientWeight k m

/-- The weight of `xₖ` in `quotientSeq x m` vanishes for `k > m`. -/
theorem quotientWeight_eq_zero {k m : ℕ} (h : m < k) : quotientWeight k m = 0 := by
  induction m with
  | zero => simp [quotientWeight, Nat.pos_iff_ne_zero.mp h]
  | succ m ih =>
    rw [quotientWeight, ih (by omega), ite_eq_right (by omega)]
    rfl

/-- Every weight is at most `2` in absolute value. -/
theorem abs_quotientWeight_le (k m : ℕ) : |quotientWeight k m| ≤ 2 := by
  induction m with
  | zero =>
    rw [quotientWeight]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [quotientWeight]
    split_ifs with hk
    · rw [quotientWeight_eq_zero (by omega)]
      norm_num
    · rwa [zero_sub, abs_neg]

/-- The weight of `xₖ` in `quotientSeq x m` in closed form: `(-1) ^ (m - k)` times `1` for
`k = 0` and times `2` for `0 < k ≤ m`, and `0` for `k > m`. -/
theorem quotientWeight_eq_ite (k m : ℕ) :
    quotientWeight k m = if k ≤ m then (if k = 0 then 1 else 2) * (-1 : ℤ) ^ (m - k) else 0 := by
  induction m with
  | zero =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [quotientWeight]
    · simp [quotientWeight, hk.ne']
  | succ m ih =>
    rw [quotientWeight, ih]
    rcases Nat.lt_trichotomy k (m + 1) with h | h | h
    · have h1 : k ≤ m := Nat.lt_succ_iff.mp h
      have h2 : m + 1 - k = (m - k) + 1 := by omega
      rw [ite_eq_right h.ne, ite_eq_left h1, ite_eq_left h.le, h2, pow_succ]
      ring
    · subst h
      rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left le_rfl, ite_eq_right (by omega),
        Nat.sub_self]
      norm_num
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      norm_num

/-- **The weights of the division by `cos t` are those of PDEAtlas**: `quotientWeight k m`, the
weight of `cos(2k t)` in `cos((2m+1) t) / cos t`, is `trigQuotientWeight (2k) (2m+1)` with the
sign `trigQuotientSign (2k) (2m+1)`. -/
theorem quotientWeight_eq (k m : ℕ) :
    quotientWeight k m = PDE.Analysis.trigQuotientWeight (2 * k) (2 * m + 1) *
      PDE.Analysis.trigQuotientSign (2 * k) (2 * m + 1) := by
  rw [quotientWeight_eq_ite, PDE.Analysis.trigQuotientWeight, PDE.Analysis.trigQuotientSign]
  by_cases h : k ≤ m
  · have h1 : 2 * k < 2 * m + 1 ∧ (2 * m + 1 - 2 * k) % 2 = 1 := ⟨by omega, by omega⟩
    have h2 : (2 * m + 1 - 1 - 2 * k) / 2 = m - k := by omega
    rw [ite_eq_left h, ite_eq_left h1, h2]
    by_cases hk : k = 0
    · subst hk
      simp
    · rw [ite_eq_right hk, ite_eq_right (by omega)]
  · have h1 : ¬ (2 * k < 2 * m + 1 ∧ (2 * m + 1 - 2 * k) % 2 = 1) := fun h' ↦ h (by omega)
    rw [ite_eq_right h, ite_eq_right h1, zero_mul]

/-- **The recurrence as a weighted sum**: `quotientSeq x m = ∑_{k < M} w(k, m) xₖ` for
`m < M`. -/
theorem quotientSeq_eq_sum {α : Type*} [CommRing α] (x : ℕ → α) {M m : ℕ} (hm : m < M) :
    quotientSeq x m = ∑ k ∈ range M, (quotientWeight k m : α) * x k := by
  induction m with
  | zero =>
    have h : ∀ k ∈ range M, ((quotientWeight k 0 : ℤ) : α) * x k = if k = 0 then x k else 0 :=
      fun k _ ↦ by
        rw [quotientWeight]
        split_ifs <;> simp
    rw [sum_congr rfl h, sum_ite_eq' (range M) 0 x, ite_eq_left (mem_range.mpr hm)]
    rfl
  | succ m ih =>
    have h : ∀ k ∈ range M, ((quotientWeight k (m + 1) : ℤ) : α) * x k =
        (if k = m + 1 then 2 * x k else 0) - (quotientWeight k m : α) * x k := fun k _ ↦ by
      rw [quotientWeight]
      split_ifs <;> push_cast <;> ring
    rw [sum_congr rfl h, sum_sub_distrib, sum_ite_eq' (range M) (m + 1) fun k ↦ 2 * x k,
      ite_eq_left (mem_range.mpr hm), ← ih (by omega)]
    rfl

/-- **The quotients of the odd cosines by `cos t`**: `cos t · Dₘ(t) = cos((2m+1) t)` for
`Dₘ = quotientSeq (k ↦ cos(2k t)) m`. -/
theorem cos_mul_quotientSeq_cos (t : ℝ) (m : ℕ) :
    Real.cos t * quotientSeq (fun k ↦ Real.cos (2 * k * t)) m = Real.cos ((2 * m + 1) * t) := by
  induction m with
  | zero => simp [quotientSeq]
  | succ m ih =>
    rw [quotientSeq, mul_sub, ih]
    have h1 : (2 * ((m + 1 : ℕ) : ℝ) + 1) * t = 2 * ((m + 1 : ℕ) : ℝ) * t + t := by ring
    have h2 : (2 * (m : ℝ) + 1) * t = 2 * ((m + 1 : ℕ) : ℝ) * t - t := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring

/-- A sum of odd cosines is `cos t` times a sum of even cosines, with the coefficients
`q̂ₖ = ∑ₘ w(k, m) qₘ`. -/
theorem sum_mul_cos_odd_eq {M : ℕ} (q : Fin M → ℝ) (t : ℝ) :
    ∑ m : Fin M, q m * Real.cos ((2 * m + 1) * t) =
      Real.cos t * ∑ k : Fin M,
        (∑ m : Fin M, (quotientWeight k m : ℝ) * q m) * Real.cos (2 * k * t) := by
  have hD : ∀ m : Fin M,
      Real.cos t * ∑ k : Fin M, (quotientWeight k m : ℝ) * Real.cos (2 * k * t) =
        Real.cos ((2 * m + 1) * t) := fun m ↦ by
    rw [← cos_mul_quotientSeq_cos t m, quotientSeq_eq_sum _ m.isLt,
      Fin.sum_univ_eq_sum_range (fun k ↦ (quotientWeight k m : ℝ) * Real.cos (2 * k * t)) M]
  calc ∑ m : Fin M, q m * Real.cos ((2 * m + 1) * t)
      = ∑ m : Fin M, q m * (Real.cos t *
          ∑ k : Fin M, (quotientWeight k m : ℝ) * Real.cos (2 * k * t)) :=
        sum_congr rfl fun m _ ↦ by rw [hD m]
    _ = ∑ m : Fin M, ∑ k : Fin M,
          Real.cos t * ((quotientWeight k m : ℝ) * q m * Real.cos (2 * k * t)) :=
        sum_congr rfl fun m _ ↦ by
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : Fin M, ∑ m : Fin M,
          Real.cos t * ((quotientWeight k m : ℝ) * q m * Real.cos (2 * k * t)) := sum_comm
    _ = Real.cos t * ∑ k : Fin M,
          (∑ m : Fin M, (quotientWeight k m : ℝ) * q m) * Real.cos (2 * k * t) := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ ↦ by rw [sum_mul, mul_sum]

/-! ### The quotient of an expansion -/

namespace Expansion

variable {M L : ℕ} (Q : Expansion M L)

/-- **The quotient `Q̂` of an expansion by `cos t`** (Section 7.4 of v3, p. 68): the radial
modes `cos(2k t)` for all six entries, the angular families of `Q`, and the coefficients
`q̂ₖₗ = ∑ₘ w(k, m) qₘₗ`. It is the quotient when the radial modes of `Q` are `cos((2m+1) t)`
(`normalizedEntry_eq_cos_mul_hat`). -/
def hat : Expansion M L where
  radial _ := .cosEven
  angular := Q.angular
  coefficient s k l := ∑ m : Fin M, (quotientWeight k m : ℝ) * Q.coefficient s m l

/-- **`Q = cos t · Q̂`, entry by entry**, for an expansion whose radial modes are
`cos((2m+1) t)`. -/
theorem normalizedEntry_eq_cos_mul_hat (hQ : ∀ s, Q.radial s = .cosOdd) (s : Fin 6) (t θ : ℝ) :
    Q.normalizedEntry s t θ = Real.cos t * Q.hat.normalizedEntry s t θ := by
  have hL : Q.normalizedEntry s t θ = ∑ l : Fin L,
      (∑ m : Fin M, Q.coefficient s m l * Real.cos ((2 * m + 1) * t)) *
        (Q.angular s).mode l θ := by
    rw [normalizedEntry, sum_comm]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [hQ s]
    rfl
  have hR : Q.hat.normalizedEntry s t θ = ∑ l : Fin L,
      (∑ k : Fin M, (∑ m : Fin M, (quotientWeight k m : ℝ) * Q.coefficient s m l) *
        Real.cos (2 * k * t)) * (Q.angular s).mode l θ := by
    rw [normalizedEntry, sum_comm]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [sum_mul]
    rfl
  rw [hL, hR, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_mul_cos_odd_eq (fun m ↦ Q.coefficient s m l) t, mul_assoc]

/-- **`Q = cos t · Q̂`** for the matrices of the six entries. -/
theorem normalizedMatrix_eq_cos_smul_hat (hQ : ∀ s, Q.radial s = .cosOdd) (t θ : ℝ) :
    Q.normalizedMatrix t θ = Real.cos t • Q.hat.normalizedMatrix t θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalizedMatrix, symmetricMatrixFromSix, Q.normalizedEntry_eq_cos_mul_hat hQ]

/-- **`Q̂ ⪰ 0` gives `Q ⪰ 0` on the quarter square** ("Since the cosine factor is nonnegative,
it suffices to certify `Q̂ ⪰ 0`", p. 68). -/
theorem dotProduct_normalizedMatrix_nonneg_of_hat (hQ : ∀ s, Q.radial s = .cosOdd) {t θ : ℝ}
    (ht : t ∈ Set.Icc 0 (Real.pi / 2)) {x : Fin 3 → ℝ}
    (h : 0 ≤ x ⬝ᵥ Q.hat.normalizedMatrix t θ *ᵥ x) : 0 ≤ x ⬝ᵥ Q.normalizedMatrix t θ *ᵥ x := by
  rw [Q.normalizedMatrix_eq_cos_smul_hat hQ, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ht.1, Real.pi_pos])
    ht.2) h

end Expansion

end NavierStokes.Nonuniqueness.Exact
