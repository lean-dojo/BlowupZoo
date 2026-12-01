/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Support
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Separable
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.CosineQuotientMaps

/-!
# Coefficient norms of derivatives and quotients of sums of single modes

## Motivation

A certificate bounds the `ℓ¹` norm of a table such as `(divSinθ (divSinβ p).dθ).dθ`, where `p`
is a sum of single modes with known coefficients. PDEAtlas bounds one derivative or one quotient
of a table with bounded frequencies. Is there one statement for every chain of derivatives and
quotients, so that a certificate with many factors does not prove one bound for each chain?

## The idea

Each of the maps `dβ`, `dθ`, `divSinβ`, `divSinθ` and `divCosβ` is additive. None of them raises
the frequencies of a table, in either variable. Each multiplies the `ℓ¹` norm of a table with
frequencies at most `K` in its own variable by at most `K`. `IsFrequencyOp a b Φ` states these
three facts for a map `Φ` of tables, with the factor `Kβ ^ a * Kθ ^ b` for a table with
frequencies at most `Kβ` in `β` and at most `Kθ` in `θ`. The five maps satisfy it with
`(a, b) = (1, 0)` or `(0, 1)`, and the composition of two such maps satisfies it with the sums of
the exponents. A single mode `monomial i j k l c` has the frequencies `k` and `l` and the norm
`|c|`. So a map with `IsFrequencyOp a b` sends a finite sum of single modes to a table whose norm
is at most the sum of the numbers `k ^ a * l ^ b * |c|`.

## Main results

All for tables of every degree over a field `R` with an algebra map to `ℝ` (scope: all).

* `SupportedThetaLE.dβ`, `SupportedBetaLE.dθ`, `SupportedThetaLE.divSinβ`,
  `SupportedBetaLE.divSinθ`, `SupportedBetaLE.divCosβ`, `SupportedThetaLE.divCosβ`: the maps keep
  the bounds of the frequencies.
* `divCosβ_sum`: `divCosβ` commutes with finite sums.
* `l1Norm_divCosβ_le_of_supported`: the quotient by `cos β` of a table with frequencies at most
  `K` in `β` has at most `K` times its norm.
* `IsFrequencyOp`, with `isFrequencyOp_id`, `isFrequencyOp_dβ`, `isFrequencyOp_dθ`,
  `isFrequencyOp_divSinβ`, `isFrequencyOp_divSinθ`, `isFrequencyOp_divCosβ`,
  `IsFrequencyOp.comp`, and the forms `IsFrequencyOp.dβ`, `IsFrequencyOp.dθ`,
  `IsFrequencyOp.divSinβ`, `IsFrequencyOp.divSinθ`, `IsFrequencyOp.divCosβ` that extend a chain
  of maps by one map.
* `IsFrequencyOp.l1Norm_apply_monomial_le`, `IsFrequencyOp.l1Norm_apply_sum_le`,
  `IsFrequencyOp.l1Norm_apply_sum_monomial_le`: the norm of the image of a single mode, of a
  finite sum of tables, and of a finite sum of single modes.

## Relations

Uses PDEAtlas's `SupportedBetaLE`, `SupportedThetaLE`, `l1Norm_dβ_le_of_supported`,
`l1Norm_dθ_le_of_supported`, `l1Norm_divSinβ_le_of_supported`,
`l1Norm_divSinθ_le_of_supported`, `supportedBetaLE_monomial`, `supportedThetaLE_monomial`
(`TrigPoly2Support`), `l1Norm_monomial`, `l1Norm_sum_le` (`TrigPoly2Bounds`), the additivity
lemmas `dβ_add`, `dθ_add`, `divSinβ_add`, `divSinθ_add` (`TrigPoly2Separable`) and the staged
`divCosβ_add`. The proof of `l1Norm_divCosβ_le_of_supported` follows that of
`l1Norm_divSinβ_le_of_supported`. The module belongs next to `TrigPoly2Support.lean`.
BlowupZoo's certificate of the eigenpair residual of Hou, Wang and Yang (arXiv:2509.25116v3,
(4.66)) applies `IsFrequencyOp.l1Norm_apply_sum_le` and
`IsFrequencyOp.l1Norm_apply_monomial_le` to the 29 factor tables of the stored odd field
(`EigenResidual.TableNorms`).

## What stays open

The quotient by `cos θ` (`divCosθ`) satisfies the same bounds; they are not written. The factor
`Kβ ^ a * Kθ ^ b` is not sharp for a quotient followed by a derivative, since a quotient lowers
the frequencies by one. Level 8 of BlowupZoo proves 26 bounds of this kind one by one
(`Profile/ResidualFactorNorms.lean`); they are not derived from the statement here.
-/

@[expose] public section

namespace PDE.Analysis.TrigPoly2

open Finset

variable {Mβ Mθ Nβ Nθ : ℕ} {R : Type} [Field R]

/-! ### The frequencies in the other variable -/

/-- A coefficient at natural frequencies of a table with frequencies at most `K` in `θ` vanishes
at every frequency `l > K` in `θ`, for every frequency `k` in `β`. -/
theorem SupportedThetaLE.coeffN_eq_zero {K : ℕ} {p : TrigPoly2 Mβ Mθ R}
    (h : SupportedThetaLE K p) (i j : Fin 2) (k : ℕ) {l : ℕ} (hl : K < l) :
    p.coeffN i j k l = 0 := by
  unfold coeffN
  split_ifs with hkl
  · exact h i j ⟨k, hkl.1⟩ ⟨l, hkl.2⟩ hl
  · rfl

/-- A coefficient at natural frequencies of a table with frequencies at most `K` in `β` vanishes
at every frequency `k > K` in `β`, for every frequency `l` in `θ`. -/
theorem SupportedBetaLE.coeffN_eq_zero {K : ℕ} {p : TrigPoly2 Mβ Mθ R}
    (h : SupportedBetaLE K p) (i j : Fin 2) {k : ℕ} (l : ℕ) (hk : K < k) :
    p.coeffN i j k l = 0 := by
  unfold coeffN
  split_ifs with hkl
  · exact h i j ⟨k, hkl.1⟩ ⟨l, hkl.2⟩ hk
  · rfl

/-- The `β`-derivative of a table with frequencies at most `K` in `θ` has frequencies at most
`K` in `θ`. -/
theorem SupportedThetaLE.dβ {K : ℕ} {p : TrigPoly2 Mβ Mθ R} (h : SupportedThetaLE K p) :
    SupportedThetaLE K p.dβ := by
  intro i j k l hl
  simp only [TrigPoly2.dβ]
  split_ifs <;> simp [h _ _ _ _ hl]

/-- The `θ`-derivative of a table with frequencies at most `K` in `β` has frequencies at most
`K` in `β`. -/
theorem SupportedBetaLE.dθ {K : ℕ} {p : TrigPoly2 Mβ Mθ R} (h : SupportedBetaLE K p) :
    SupportedBetaLE K p.dθ := by
  intro i j k l hk
  simp only [TrigPoly2.dθ]
  split_ifs <;> simp [h _ _ _ _ hk]

/-- The quotient by `sin β` of a table with frequencies at most `K` in `θ` has frequencies at
most `K` in `θ`. -/
theorem SupportedThetaLE.divSinβ {K : ℕ} {p : TrigPoly2 Mβ Mθ R} (h : SupportedThetaLE K p) :
    SupportedThetaLE K (TrigPoly2.divSinβ p) := by
  intro i j n l hl
  simp only [TrigPoly2.divSinβ]
  split_ifs
  · refine sum_eq_zero fun k _ ↦ ?_
    rw [h.coeffN_eq_zero 1 j k hl, mul_zero]
  · rfl

/-- The quotient by `sin θ` of a table with frequencies at most `K` in `β` has frequencies at
most `K` in `β`. -/
theorem SupportedBetaLE.divSinθ {K : ℕ} {p : TrigPoly2 Mβ Mθ R} (h : SupportedBetaLE K p) :
    SupportedBetaLE K (TrigPoly2.divSinθ p) := by
  intro i j k n hk
  simp only [TrigPoly2.divSinθ]
  split_ifs
  · refine sum_eq_zero fun l _ ↦ ?_
    rw [h.coeffN_eq_zero i 1 l hk, mul_zero]
  · rfl

/-- The quotient by `cos β` of a table with frequencies at most `K` in `β` has frequencies at
most `K` in `β`: the weight of the frequency `n` in the quotient of the frequency `k` vanishes
for `k ≤ n`. -/
theorem SupportedBetaLE.divCosβ {K : ℕ} {p : TrigPoly2 Mβ Mθ R} (h : SupportedBetaLE K p) :
    SupportedBetaLE K (TrigPoly2.divCosβ p) := by
  intro i j n l hn
  simp only [TrigPoly2.divCosβ]
  refine sum_eq_zero fun k _ ↦ ?_
  by_cases hnk : (n : ℕ) < k
  · rw [h.coeffN_eq_zero i j (l : ℕ) (hn.trans hnk), mul_zero]
  · rw [trigQuotientWeight_eq_zero (not_lt.mp hnk), zero_mul, Int.cast_zero, zero_mul]

/-- The quotient by `cos β` of a table with frequencies at most `K` in `θ` has frequencies at
most `K` in `θ`. -/
theorem SupportedThetaLE.divCosβ {K : ℕ} {p : TrigPoly2 Mβ Mθ R} (h : SupportedThetaLE K p) :
    SupportedThetaLE K (TrigPoly2.divCosβ p) := by
  intro i j n l hl
  simp only [TrigPoly2.divCosβ]
  refine sum_eq_zero fun k _ ↦ ?_
  rw [h.coeffN_eq_zero i j k hl, mul_zero]

/-! ### The quotient by `cos β` -/

/-- The operation `divCosβ` commutes with finite sums:
`divCosβ (∑ x ∈ s, f x) = ∑ x ∈ s, divCosβ (f x)`. -/
theorem divCosβ_sum {ι : Type*} (s : Finset ι) (f : ι → TrigPoly2 Mβ Mθ R) :
    divCosβ (∑ x ∈ s, f x) = ∑ x ∈ s, divCosβ (f x) :=
  _root_.map_sum
    (AddMonoidHom.mk' (divCosβ : TrigPoly2 Mβ Mθ R → TrigPoly2 (Mβ - 1) Mθ R) divCosβ_add) f s

/-- The sign `trigQuotientSign n k` is `1` or `-1`: its absolute value is `1`. -/
theorem abs_trigQuotientSign (n k : ℕ) : |trigQuotientSign n k| = 1 := by
  rw [trigQuotientSign, abs_pow, abs_neg, abs_one, one_pow]

/-- The signed weight `trigQuotientWeight n k * trigQuotientSign n k` of the quotient by the
cosine has the absolute value `trigQuotientWeight n k`, as real numbers. -/
theorem abs_cast_trigQuotientWeight_mul_trigQuotientSign (n k : ℕ) :
    |((trigQuotientWeight n k * trigQuotientSign n k : ℤ) : ℝ)| =
      ((trigQuotientWeight n k : ℤ) : ℝ) := by
  rw [← Int.cast_abs, abs_mul, abs_trigQuotientSign, mul_one,
    abs_of_nonneg (trigQuotientWeight_nonneg n k)]

variable [Algebra R ℝ]

/-- The quotient by `cos β` of a table with frequencies at most `K` in `β` has `ℓ¹` norm at most
`K` times that of the table. The signed weights of a frequency `k` have absolute values that sum
to at most `k`, as for the quotient by `sin β`. -/
theorem l1Norm_divCosβ_le_of_supported {K : ℕ} {p : TrigPoly2 Mβ Mθ R}
    (h : SupportedBetaLE K p) : (divCosβ p).l1Norm ≤ K * p.l1Norm := by
  have hcN : ∀ (i j : Fin 2) (k l : ℕ),
      |algebraMap R ℝ (p.coeffN i j k l)| * k ≤ K * |algebraMap R ℝ (p.coeffN i j k l)| := by
    intro i j k l
    by_cases hkK : k ≤ K
    · rw [mul_comm]
      gcongr
    · rw [h.coeffN_eq_zero i j l (not_le.mp hkK)]
      simp
  have hterm : ∀ (i j : Fin 2) (l : Fin (Mθ + 1)),
      ∑ n : Fin (Mβ - 1 + 1), |algebraMap R ℝ ((divCosβ p).coeff i j n l)| ≤
        K * ∑ k : Fin (Mβ + 1), |algebraMap R ℝ (p.coeff i j k l)| := by
    intro i j l
    calc ∑ n : Fin (Mβ - 1 + 1), |algebraMap R ℝ ((divCosβ p).coeff i j n l)|
        ≤ ∑ n : Fin (Mβ - 1 + 1), ∑ k ∈ range (Mβ + 1),
            ((trigQuotientWeight n k : ℤ) : ℝ) * |algebraMap R ℝ (p.coeffN i j k l)| := by
          refine sum_le_sum fun n _ ↦ ?_
          simp only [divCosβ, _root_.map_sum, _root_.map_mul, map_intCast]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
          rw [abs_mul, abs_cast_trigQuotientWeight_mul_trigQuotientSign]
      _ = ∑ k ∈ range (Mβ + 1), |algebraMap R ℝ (p.coeffN i j k l)| *
            ∑ n : Fin (Mβ - 1 + 1), ((trigQuotientWeight n k : ℤ) : ℝ) := by
          rw [sum_comm]
          exact sum_congr rfl fun k _ ↦ by rw [mul_sum]; exact sum_congr rfl fun n _ ↦ by ring
      _ ≤ ∑ k ∈ range (Mβ + 1), |algebraMap R ℝ (p.coeffN i j k l)| * k := by
          refine sum_le_sum fun k hk ↦ ?_
          gcongr
          exact sum_trigQuotientWeight_le (Nat.lt_succ_iff.mp (mem_range.mp hk))
      _ ≤ ∑ k ∈ range (Mβ + 1), K * |algebraMap R ℝ (p.coeffN i j k l)| :=
          sum_le_sum fun k _ ↦ hcN i j k l
      _ = K * ∑ k : Fin (Mβ + 1), |algebraMap R ℝ (p.coeff i j k l)| := by
          rw [← mul_sum, ← Fin.sum_univ_eq_sum_range (fun k ↦ |algebraMap R ℝ (p.coeffN i j k l)|)]
          simp
  unfold l1Norm
  calc ∑ i, ∑ j, ∑ n : Fin (Mβ - 1 + 1), ∑ l : Fin (Mθ + 1),
        |algebraMap R ℝ ((divCosβ p).coeff i j n l)|
      = ∑ i, ∑ j, ∑ l : Fin (Mθ + 1), ∑ n : Fin (Mβ - 1 + 1),
          |algebraMap R ℝ ((divCosβ p).coeff i j n l)| :=
        sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_comm
    _ ≤ ∑ i, ∑ j, ∑ l : Fin (Mθ + 1), K * ∑ k : Fin (Mβ + 1),
          |algebraMap R ℝ (p.coeff i j k l)| :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ sum_le_sum fun l _ ↦ hterm i j l
    _ = K * ∑ i, ∑ j, ∑ k : Fin (Mβ + 1), ∑ l : Fin (Mθ + 1),
          |algebraMap R ℝ (p.coeff i j k l)| := by
        simp only [← mul_sum]
        exact congrArg _ (sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_comm)

/-! ### Maps that are bounded by powers of the frequencies -/

/-- A map `Φ` of tables is a frequency operator of type `(a, b)` if it is additive, keeps every
bound of the frequencies of a table in `β` and in `θ`, and multiplies the `ℓ¹` norm of a table
with frequencies at most `Kβ` in `β` and at most `Kθ` in `θ` by at most `Kβ ^ a * Kθ ^ b`. The
derivatives and the quotients by `sin` and `cos` are of the types `(1, 0)` and `(0, 1)`, and the
types add under composition. -/
structure IsFrequencyOp (a b : ℕ) (Φ : TrigPoly2 Mβ Mθ R → TrigPoly2 Nβ Nθ R) : Prop where
  /-- The map is additive. -/
  map_add' : ∀ p q : TrigPoly2 Mβ Mθ R, Φ (p + q) = Φ p + Φ q
  /-- The map keeps every bound of the frequencies in `β`. -/
  supportedBetaLE : ∀ {K : ℕ} {p : TrigPoly2 Mβ Mθ R},
    SupportedBetaLE K p → SupportedBetaLE K (Φ p)
  /-- The map keeps every bound of the frequencies in `θ`. -/
  supportedThetaLE : ∀ {K : ℕ} {p : TrigPoly2 Mβ Mθ R},
    SupportedThetaLE K p → SupportedThetaLE K (Φ p)
  /-- The norm of the image of a table with frequencies at most `Kβ` in `β` and at most `Kθ` in
  `θ` is at most `Kβ ^ a * Kθ ^ b` times the norm of the table. -/
  l1Norm_le : ∀ {Kβ Kθ : ℕ} {p : TrigPoly2 Mβ Mθ R}, SupportedBetaLE Kβ p →
    SupportedThetaLE Kθ p → (Φ p).l1Norm ≤ (Kβ : ℝ) ^ a * (Kθ : ℝ) ^ b * p.l1Norm

/-- The identity is a frequency operator of type `(0, 0)`. -/
theorem isFrequencyOp_id : IsFrequencyOp 0 0 (fun p : TrigPoly2 Mβ Mθ R ↦ p) where
  map_add' _ _ := rfl
  supportedBetaLE h := h
  supportedThetaLE h := h
  l1Norm_le := by
    intro Kβ Kθ p _ _
    simp

/-- The derivative in `β` is a frequency operator of type `(1, 0)`. -/
theorem isFrequencyOp_dβ :
    IsFrequencyOp 1 0 (TrigPoly2.dβ : TrigPoly2 Mβ Mθ R → TrigPoly2 Mβ Mθ R) where
  map_add' := dβ_add
  supportedBetaLE h := h.dβ
  supportedThetaLE h := h.dβ
  l1Norm_le := by
    intro Kβ Kθ p hβ _
    rw [pow_one, pow_zero, mul_one]
    exact l1Norm_dβ_le_of_supported hβ

/-- The derivative in `θ` is a frequency operator of type `(0, 1)`. -/
theorem isFrequencyOp_dθ :
    IsFrequencyOp 0 1 (TrigPoly2.dθ : TrigPoly2 Mβ Mθ R → TrigPoly2 Mβ Mθ R) where
  map_add' := dθ_add
  supportedBetaLE h := h.dθ
  supportedThetaLE h := h.dθ
  l1Norm_le := by
    intro Kβ Kθ p _ hθ
    rw [pow_zero, pow_one, one_mul]
    exact l1Norm_dθ_le_of_supported hθ

/-- The quotient by `sin β` is a frequency operator of type `(1, 0)`. -/
theorem isFrequencyOp_divSinβ :
    IsFrequencyOp 1 0 (TrigPoly2.divSinβ : TrigPoly2 Mβ Mθ R → TrigPoly2 (Mβ - 1) Mθ R) where
  map_add' := divSinβ_add
  supportedBetaLE h := h.divSinβ
  supportedThetaLE h := h.divSinβ
  l1Norm_le := by
    intro Kβ Kθ p hβ _
    rw [pow_one, pow_zero, mul_one]
    exact l1Norm_divSinβ_le_of_supported hβ

/-- The quotient by `sin θ` is a frequency operator of type `(0, 1)`. -/
theorem isFrequencyOp_divSinθ :
    IsFrequencyOp 0 1 (TrigPoly2.divSinθ : TrigPoly2 Mβ Mθ R → TrigPoly2 Mβ (Mθ - 1) R) where
  map_add' := divSinθ_add
  supportedBetaLE h := h.divSinθ
  supportedThetaLE h := h.divSinθ
  l1Norm_le := by
    intro Kβ Kθ p _ hθ
    rw [pow_zero, pow_one, one_mul]
    exact l1Norm_divSinθ_le_of_supported hθ

/-- The quotient by `cos β` is a frequency operator of type `(1, 0)`. -/
theorem isFrequencyOp_divCosβ :
    IsFrequencyOp 1 0 (TrigPoly2.divCosβ : TrigPoly2 Mβ Mθ R → TrigPoly2 (Mβ - 1) Mθ R) where
  map_add' := divCosβ_add
  supportedBetaLE h := h.divCosβ
  supportedThetaLE h := h.divCosβ
  l1Norm_le := by
    intro Kβ Kθ p hβ _
    rw [pow_one, pow_zero, mul_one]
    exact l1Norm_divCosβ_le_of_supported hβ

/-- The composition of a frequency operator `Φ` of type `(a, b)` with a frequency operator `Ψ`
of type `(a', b')` is a frequency operator of type `(a + a', b + b')`. -/
theorem IsFrequencyOp.comp {Pβ Pθ a b a' b' : ℕ} {Ψ : TrigPoly2 Nβ Nθ R → TrigPoly2 Pβ Pθ R}
    {Φ : TrigPoly2 Mβ Mθ R → TrigPoly2 Nβ Nθ R} (hΨ : IsFrequencyOp a' b' Ψ)
    (hΦ : IsFrequencyOp a b Φ) : IsFrequencyOp (a + a') (b + b') (fun p ↦ Ψ (Φ p)) where
  map_add' p q := (congrArg Ψ (hΦ.map_add' p q)).trans (hΨ.map_add' (Φ p) (Φ q))
  supportedBetaLE h := hΨ.supportedBetaLE (hΦ.supportedBetaLE h)
  supportedThetaLE h := hΨ.supportedThetaLE (hΦ.supportedThetaLE h)
  l1Norm_le := by
    intro Kβ Kθ p hβ hθ
    calc (Ψ (Φ p)).l1Norm
        ≤ (Kβ : ℝ) ^ a' * (Kθ : ℝ) ^ b' * (Φ p).l1Norm :=
          hΨ.l1Norm_le (hΦ.supportedBetaLE hβ) (hΦ.supportedThetaLE hθ)
      _ ≤ (Kβ : ℝ) ^ a' * (Kθ : ℝ) ^ b' * ((Kβ : ℝ) ^ a * (Kθ : ℝ) ^ b * p.l1Norm) :=
          mul_le_mul_of_nonneg_left (hΦ.l1Norm_le hβ hθ)
            (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _))
      _ = (Kβ : ℝ) ^ (a + a') * (Kθ : ℝ) ^ (b + b') * p.l1Norm := by ring

/-- A frequency operator of type `(a, b)` followed by the derivative in `β` is a frequency
operator of type `(a + 1, b)`. -/
theorem IsFrequencyOp.dβ {a b : ℕ} {Φ : TrigPoly2 Mβ Mθ R → TrigPoly2 Nβ Nθ R}
    (h : IsFrequencyOp a b Φ) : IsFrequencyOp (a + 1) b (fun p ↦ (Φ p).dβ) :=
  isFrequencyOp_dβ.comp h

/-- A frequency operator of type `(a, b)` followed by the derivative in `θ` is a frequency
operator of type `(a, b + 1)`. -/
theorem IsFrequencyOp.dθ {a b : ℕ} {Φ : TrigPoly2 Mβ Mθ R → TrigPoly2 Nβ Nθ R}
    (h : IsFrequencyOp a b Φ) : IsFrequencyOp a (b + 1) (fun p ↦ (Φ p).dθ) :=
  isFrequencyOp_dθ.comp h

/-- A frequency operator of type `(a, b)` followed by the quotient by `sin β` is a frequency
operator of type `(a + 1, b)`. -/
theorem IsFrequencyOp.divSinβ {a b : ℕ} {Φ : TrigPoly2 Mβ Mθ R → TrigPoly2 Nβ Nθ R}
    (h : IsFrequencyOp a b Φ) :
    IsFrequencyOp (a + 1) b (fun p ↦ TrigPoly2.divSinβ (Φ p)) :=
  isFrequencyOp_divSinβ.comp h

/-- A frequency operator of type `(a, b)` followed by the quotient by `sin θ` is a frequency
operator of type `(a, b + 1)`. -/
theorem IsFrequencyOp.divSinθ {a b : ℕ} {Φ : TrigPoly2 Mβ Mθ R → TrigPoly2 Nβ Nθ R}
    (h : IsFrequencyOp a b Φ) :
    IsFrequencyOp a (b + 1) (fun p ↦ TrigPoly2.divSinθ (Φ p)) :=
  isFrequencyOp_divSinθ.comp h

/-- A frequency operator of type `(a, b)` followed by the quotient by `cos β` is a frequency
operator of type `(a + 1, b)`. -/
theorem IsFrequencyOp.divCosβ {a b : ℕ} {Φ : TrigPoly2 Mβ Mθ R → TrigPoly2 Nβ Nθ R}
    (h : IsFrequencyOp a b Φ) :
    IsFrequencyOp (a + 1) b (fun p ↦ TrigPoly2.divCosβ (Φ p)) :=
  isFrequencyOp_divCosβ.comp h

/-! ### Sums of single modes -/

/-- A frequency operator commutes with finite sums of tables. -/
theorem IsFrequencyOp.apply_sum {a b : ℕ} {Φ : TrigPoly2 Mβ Mθ R → TrigPoly2 Nβ Nθ R}
    (h : IsFrequencyOp a b Φ) {ι : Type*} (s : Finset ι) (f : ι → TrigPoly2 Mβ Mθ R) :
    Φ (∑ x ∈ s, f x) = ∑ x ∈ s, Φ (f x) :=
  _root_.map_sum (AddMonoidHom.mk' Φ h.map_add') f s

/-- The norm of the image of a finite sum of tables under a frequency operator is at most the sum
of the norms of the images. -/
theorem IsFrequencyOp.l1Norm_apply_sum_le {a b : ℕ}
    {Φ : TrigPoly2 Mβ Mθ R → TrigPoly2 Nβ Nθ R} (h : IsFrequencyOp a b Φ) {ι : Type*}
    (s : Finset ι) (f : ι → TrigPoly2 Mβ Mθ R) :
    (Φ (∑ x ∈ s, f x)).l1Norm ≤ ∑ x ∈ s, (Φ (f x)).l1Norm := by
  rw [h.apply_sum]
  exact l1Norm_sum_le s fun x ↦ Φ (f x)

/-- The image of the single mode `monomial i j k l c` under a frequency operator of type `(a, b)`
has `ℓ¹` norm at most `k ^ a * l ^ b * |c|`, with `|c|` the absolute value of the image of `c`
in `ℝ`. -/
theorem IsFrequencyOp.l1Norm_apply_monomial_le {a b : ℕ}
    {Φ : TrigPoly2 Mβ Mθ R → TrigPoly2 Nβ Nθ R} (h : IsFrequencyOp a b Φ) (i j : Fin 2)
    (k : Fin (Mβ + 1)) (l : Fin (Mθ + 1)) (c : R) :
    (Φ (monomial i j k l c)).l1Norm ≤
      ((k : ℕ) : ℝ) ^ a * ((l : ℕ) : ℝ) ^ b * |algebraMap R ℝ c| := by
  have hc := h.l1Norm_le (supportedBetaLE_monomial i j k l c) (supportedThetaLE_monomial i j k l c)
  rwa [l1Norm_monomial] at hc

/-- **The norm of a chain of derivatives and quotients of a sum of single modes.** The image of
the finite sum of the single modes `monomial (i x) (j x) (k x) (l x) (c x)`, `x ∈ s`, under a
frequency operator of type `(a, b)` has `ℓ¹` norm at most the sum of
`(k x) ^ a * (l x) ^ b * |c x|`. -/
theorem IsFrequencyOp.l1Norm_apply_sum_monomial_le {a b : ℕ}
    {Φ : TrigPoly2 Mβ Mθ R → TrigPoly2 Nβ Nθ R} (h : IsFrequencyOp a b Φ) {ι : Type*}
    (s : Finset ι) (i j : ι → Fin 2) (k : ι → Fin (Mβ + 1)) (l : ι → Fin (Mθ + 1))
    (c : ι → R) :
    (Φ (∑ x ∈ s, monomial (i x) (j x) (k x) (l x) (c x))).l1Norm ≤
      ∑ x ∈ s, ((k x : ℕ) : ℝ) ^ a * ((l x : ℕ) : ℝ) ^ b * |algebraMap R ℝ (c x)| :=
  (h.l1Norm_apply_sum_le s _).trans
    (sum_le_sum fun x _ ↦ h.l1Norm_apply_monomial_le (i x) (j x) (k x) (l x) (c x))

end PDE.Analysis.TrigPoly2
