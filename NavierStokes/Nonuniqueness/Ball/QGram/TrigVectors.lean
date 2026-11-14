/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import CAS.Analysis.SpecialFunctions.Trigonometric.CosineQuadrature
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigTerms
import PDE.Analysis.SpecialFunctions.Trigonometric.TrigLaurentParts

/-!
# Trigonometric sums with two-sided coefficient vectors

A vector `v : ℕ → ℝ` on `[0, 2K]` stands for the sum `∑_{q ≤ 2K} v q · cos ((q - K) θ)` (or with
`sin`), `trigSum K v`. For symmetric vectors (`v (2K - q) = v q`, the cosine sums) and
antisymmetric ones (`v (2K - q) = -v q`, the sine sums) a product of two sums is the sum of the
convolution of the vectors (`trigSum_mul_trigSum`): the product-to-sum identities produce the
sums and the differences of the frequencies, and the reflection of the second vector turns the
differences into sums. The integrals against `sin θ` on `(0, π)` are the moments
`trigMoment false` of the cosine sums and `π / 2` times two coefficients of the sine sums
(`integral_trigSum_mul_sin`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset

/-- The trigonometric function of type `isSin` (`sin` or `cos`). -/
def trigFun (isSin : Bool) (x : ℝ) : ℝ := if isSin then sin x else cos x

/-- The argument `(q - K) θ` of the term `q` of a two-sided sum. -/
def trigArg (K q : ℕ) (θ : ℝ) : ℝ := ((q : ℝ) - K) * θ

/-- The trigonometric sum `∑_{q ≤ 2K} v q · f ((q - K) θ)` of a two-sided vector. -/
def trigSum (K : ℕ) (v : ℕ → ℝ) (isSin : Bool) (θ : ℝ) : ℝ :=
  ∑ q ∈ range (2 * K + 1), v q * trigFun isSin (trigArg K q θ)

/-- `|∑_q v_q f ((q - K) θ)| ≤ ∑_q |v_q|`. -/
theorem abs_trigSum_le_sum_abs (K : ℕ) (v : ℕ → ℝ) (s : Bool) (θ : ℝ) :
    |trigSum K v s θ| ≤ ∑ q ∈ range (2 * K + 1), |v q| := by
  unfold trigSum
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ ↦ ?_)
  rw [abs_mul]
  have h : |trigFun s (trigArg K q θ)| ≤ 1 := by
    cases s
    · exact Real.abs_cos_le_one _
    · exact Real.abs_sin_le_one _
  exact mul_le_of_le_one_right (abs_nonneg _) h

/-- Sums with the same coefficients on the slots `q ≤ 2K` are equal. -/
theorem trigSum_congr {K : ℕ} {f g : ℕ → ℝ} (h : ∀ q < 2 * K + 1, f q = g q) (s : Bool)
    (θ : ℝ) : trigSum K f s θ = trigSum K g s θ := by
  unfold trigSum
  exact sum_congr rfl fun q hq ↦ by rw [h q (mem_range.mp hq)]

/-- A two-sided vector of the type of `isSin`: symmetric for cosines, antisymmetric for sines. -/
def IsTwoSided (K : ℕ) (isSin : Bool) (v : ℕ → ℝ) : Prop :=
  ∀ q ≤ 2 * K, v (2 * K - q) = if isSin then -v q else v q

/-- The convolution of two two-sided vectors. -/
def trigConv (K K' : ℕ) (u v : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ j ∈ range (2 * K + 1), ∑ l ∈ range (2 * K' + 1), if j + l = q then u j * v l else 0

/-- The sign `-1` of a product of two sines, `1` otherwise. -/
def trigSign (s t : Bool) : ℝ := if s && t then -1 else 1

/-- The sign of the difference term of the product of a cosine and a sine. -/
def trigSign' (s t : Bool) : ℝ := if !s && t then -1 else 1

/-- The product-to-sum identity in the form used for two-sided vectors. -/
theorem trigFun_mul_trigFun (s t : Bool) (A B : ℝ) :
    trigFun s A * trigFun t B =
      (trigSign s t * trigFun (s != t) (A + B) + trigSign' s t * trigFun (s != t) (A - B)) / 2 := by
  cases s <;> cases t <;> simp [trigFun, trigSign, trigSign', cos_add, cos_sub, sin_add,
    sin_sub] <;> try ring

/-- Reflecting an index inside a two-sided frequency vector negates its centred trigonometric
argument. -/
theorem trigArg_reflect {K l : ℕ} (hl : l ≤ 2 * K) (θ : ℝ) :
    trigArg K (2 * K - l) θ = -trigArg K l θ := by
  unfold trigArg
  rw [Nat.cast_sub hl]
  push_cast
  ring

/-- Adding centred arguments adds both frequency indices and their centres, matching the convolution
indexing of a product. -/
theorem trigArg_add (K K' j l : ℕ) (θ : ℝ) :
    trigArg K j θ + trigArg K' l θ = trigArg (K + K') (j + l) θ := by
  unfold trigArg
  push_cast
  ring

/-- **Products of two-sided sums.** For a two-sided second vector of type `t`, the product of
the sums is the sum of type `s xor t` of the convolution, with the sign `-1` for two sines. -/
theorem trigSum_mul_trigSum {K K' : ℕ} {s t : Bool} {u v : ℕ → ℝ} (hv : IsTwoSided K' t v)
    (θ : ℝ) :
    trigSum K u s θ * trigSum K' v t θ =
      trigSign s t * trigSum (K + K') (trigConv K K' u v) (s != t) θ := by
  have hsign : (if t then (-1 : ℝ) else 1) * trigSign' s t = trigSign s t := by
    cases s <;> cases t <;> simp [trigSign, trigSign']
  have hrefl (j : ℕ) : ∑ l ∈ range (2 * K' + 1), u j * v l *
      (trigSign' s t * trigFun (s != t) (trigArg K j θ - trigArg K' l θ)) =
      ∑ l ∈ range (2 * K' + 1), u j * v l *
        (trigSign s t * trigFun (s != t) (trigArg K j θ + trigArg K' l θ)) := by
    rw [← PDE.Analysis.sum_reflect_window K']
    refine sum_congr rfl fun l hl ↦ ?_
    have hl' : l ≤ 2 * K' := Nat.lt_succ_iff.mp (mem_range.mp hl)
    rw [hv l hl', trigArg_reflect hl', sub_neg_eq_add, ← hsign]
    split_ifs <;> ring
  have hrow (j : ℕ) : ∑ l ∈ range (2 * K' + 1), u j * trigFun s (trigArg K j θ) *
      (v l * trigFun t (trigArg K' l θ)) =
      ∑ l ∈ range (2 * K' + 1), u j * v l *
        (trigSign s t * trigFun (s != t) (trigArg K j θ + trigArg K' l θ)) := by
    have e : ∀ l ∈ range (2 * K' + 1), u j * trigFun s (trigArg K j θ) *
        (v l * trigFun t (trigArg K' l θ)) =
        (u j * v l * (trigSign s t * trigFun (s != t) (trigArg K j θ + trigArg K' l θ)) +
          u j * v l * (trigSign' s t * trigFun (s != t) (trigArg K j θ - trigArg K' l θ))) / 2 :=
      fun l _ ↦ by rw [mul_mul_mul_comm, trigFun_mul_trigFun]; ring
    rw [sum_congr rfl e, ← sum_div, sum_add_distrib, hrefl]
    ring
  unfold trigSum
  rw [sum_mul_sum]
  simp_rw [hrow, trigArg_add]
  unfold trigConv
  rw [mul_sum]
  symm
  calc ∑ q ∈ range (2 * (K + K') + 1), trigSign s t * ((∑ j ∈ range (2 * K + 1),
        ∑ l ∈ range (2 * K' + 1), if j + l = q then u j * v l else 0) *
          trigFun (s != t) (trigArg (K + K') q θ))
      = ∑ q ∈ range (2 * (K + K') + 1), ∑ j ∈ range (2 * K + 1), ∑ l ∈ range (2 * K' + 1),
          (if j + l = q then u j * v l * (trigSign s t *
            trigFun (s != t) (trigArg (K + K') (j + l) θ)) else 0) := by
        refine sum_congr rfl fun q _ ↦ ?_
        rw [sum_mul, mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [sum_mul, mul_sum]
        refine sum_congr rfl fun l _ ↦ ?_
        split_ifs with h
        · rw [h]; ring
        · simp
    _ = ∑ j ∈ range (2 * K + 1), ∑ l ∈ range (2 * K' + 1), ∑ q ∈ range (2 * (K + K') + 1),
          (if j + l = q then u j * v l * (trigSign s t *
            trigFun (s != t) (trigArg (K + K') (j + l) θ)) else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [sum_comm]
    _ = _ := by
        refine sum_congr rfl fun j hj ↦ sum_congr rfl fun l hl ↦ ?_
        rw [mem_range] at hj hl
        rw [sum_ite_eq (range (2 * (K + K') + 1)) (j + l)]
        simp only [mem_range, show j + l < 2 * (K + K') + 1 by omega, ↓reduceIte]

/-- The convolution of two two-sided vectors is two-sided, of the type `s xor t`. -/
theorem isTwoSided_trigConv {K K' : ℕ} {s t : Bool} {u v : ℕ → ℝ} (hu : IsTwoSided K s u)
    (hv : IsTwoSided K' t v) : IsTwoSided (K + K') (s != t) (trigConv K K' u v) := by
  intro q hq
  unfold trigConv
  have h : ∑ j ∈ range (2 * K + 1), ∑ l ∈ range (2 * K' + 1),
      (if j + l = 2 * (K + K') - q then u j * v l else 0) =
      ∑ j ∈ range (2 * K + 1), ∑ l ∈ range (2 * K' + 1),
        (if j + l = q then u (2 * K - j) * v (2 * K' - l) else 0) := by
    rw [← PDE.Analysis.sum_reflect_window K]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [← PDE.Analysis.sum_reflect_window K']
    refine sum_congr rfl fun l hl ↦ ?_
    have hj' : j ≤ 2 * K := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hl' : l ≤ 2 * K' := Nat.lt_succ_iff.mp (mem_range.mp hl)
    have : (2 * K - j + (2 * K' - l) = 2 * (K + K') - q) ↔ (j + l = q) := by omega
    simp only [this]
  rw [h]
  have h2 : ∀ j ∈ range (2 * K + 1), ∀ l ∈ range (2 * K' + 1),
      (if j + l = q then u (2 * K - j) * v (2 * K' - l) else 0) =
      (if s != t then -1 else 1) * (if j + l = q then u j * v l else 0) := by
    intro j hj l hl
    have hj' : j ≤ 2 * K := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hl' : l ≤ 2 * K' := Nat.lt_succ_iff.mp (mem_range.mp hl)
    rw [hu j hj', hv l hl']
    by_cases hjl : j + l = q
    · simp only [hjl, ↓reduceIte]
      cases s <;> cases t <;> simp
    · simp [hjl]
  rw [sum_congr rfl fun j hj ↦ sum_congr rfl fun l hl ↦ h2 j hj l hl]
  simp only [← mul_sum]
  cases s <;> cases t <;> simp

/-! ### Integrals against `sin θ` -/

/-- The moment `∫₀^π f (k θ) sin θ dθ` of the trigonometric function of type `isSin`. -/
def trigMoment (isSin : Bool) (k : ℤ) : ℝ :=
  if isSin then π * ((if k = 1 then 1 / 2 else 0) - (if k = -1 then 1 / 2 else 0))
  else (1 + (-1) ^ k.natAbs) / (1 - (k : ℝ) ^ 2)

/-- Either selected trigonometric type is continuous, so finite coefficient sums can be integrated
term by term. -/
theorem continuous_trigFun (isSin : Bool) : Continuous (trigFun isSin) := by
  cases isSin
  · exact continuous_cos
  · exact continuous_sin

/-- The centred natural-index argument is the real cast of the integer frequency `q - K`, including
negative frequencies. -/
theorem trigArg_eq_int (K q : ℕ) (θ : ℝ) : trigArg K q θ = (((q : ℤ) - K : ℤ) : ℝ) * θ := by
  unfold trigArg; push_cast; ring

/-- **Moments of two-sided sums.** -/
theorem integral_trigSum_mul_sin (K : ℕ) (v : ℕ → ℝ) (isSin : Bool) :
    ∫ θ in (0 : ℝ)..π, trigSum K v isSin θ * sin θ =
      ∑ q ∈ range (2 * K + 1), v q * trigMoment isSin ((q : ℤ) - K) := by
  unfold trigSum
  simp_rw [sum_mul]
  rw [intervalIntegral.integral_finsetSum (f := fun q θ ↦ v q * trigFun isSin (trigArg K q θ) *
    sin θ) fun q _ ↦ (((continuous_const.mul ((continuous_trigFun isSin).comp
      (continuous_const.mul continuous_id))).mul continuous_sin).intervalIntegrable _ _)]
  refine sum_congr rfl fun q _ ↦ ?_
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  simp_rw [trigArg_eq_int]
  cases isSin
  · simp only [trigFun, trigMoment, Bool.false_eq_true, ↓reduceIte]
    exact PDE.Analysis.integral_cos_int_mul_mul_sin _
  · simp only [trigFun, trigMoment, ↓reduceIte]
    exact PDE.Analysis.integral_sin_int_mul_mul_sin _

/-- The moments are at most `2` in absolute value. -/
theorem abs_trigMoment_le (isSin : Bool) (k : ℤ) : |trigMoment isSin k| ≤ 2 := by
  unfold trigMoment
  cases isSin
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases Nat.even_or_odd k.natAbs with he | ho
    · rw [he.neg_one_pow]
      by_cases hk : k = 0
      · subst hk; norm_num
      have hk1 : 1 ≤ k.natAbs := Nat.one_le_iff_ne_zero.mpr (by omega)
      have hk2 : 2 ≤ k.natAbs := by
        rcases he with ⟨m, hm⟩
        omega
      have hsq : (k : ℝ) ^ 2 = (k.natAbs : ℝ) ^ 2 := by
        rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
      have h4 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
        rw [hsq]
        have : (2 : ℝ) ≤ k.natAbs := by exact_mod_cast hk2
        nlinarith
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1 + 1), abs_of_neg (by linarith),
        div_le_iff₀ (by linarith)]
      linarith
    · rw [ho.neg_one_pow]; norm_num
  · simp only [↓reduceIte]
    have hpi := Real.pi_le_four
    have hpi0 := pi_pos
    split_ifs <;> simp_all <;> linarith

end NavierStokes.Nonuniqueness.Ball
