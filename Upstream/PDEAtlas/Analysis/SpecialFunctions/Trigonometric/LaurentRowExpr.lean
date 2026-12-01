/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.SymLean.Numerics.RowExpr
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigLaurentProduct

/-!
# Row expressions and the row operations of trigonometric series

## Motivation

A row expression (`CAS.Numerics.RowExpr`) multiplies two rows by the convolution over the pairs
of slots `(i, j)` with `i + j = q` and moves a row up by `d` slots. The coefficient rows of
products of trigonometric series are written with `laurentConv` and `laurentShift`. Are the
entries of a product and of a shift of expressions these two operations on the entries?

## The idea

`laurentConv T S φ ψ` is a sum over the slots `i ≤ 2T` of `φ` of `φ i` times the entry `q - i`
of `ψ`, if that slot is on the window `S`. For a fixed `i` this is the sum over the slots `j` of
`ψ` of the pairs with `i + j = q`, since at most one `j` qualifies. So the two convolutions
agree when the factors have `2T + 1` and `2S + 1` slots. A shift of an expression is
`laurentShift` on a window that holds the expression, because the entries past the length of an
expression vanish. Both operations read their rows on the windows only, so a leaf, which is cut
at its length, can be replaced by its row.

## Main results

All for every expression, every length function and all real leaves and scalars (scope: all).

* `sum_ite_add_eq_mul_ite`, `laurentConv_eq_sum_sum`: the convolution of PDEAtlas as the double
  sum over the pairs with `i + j = q`.
* `laurentConv_congr`, `laurentShift_congr`: the two operations read their rows on the windows
  only.
* `RowExpr.coeff_add`, `RowExpr.coeff_smul`, `RowExpr.coeff_leaf_of_lt`: the entries of a sum,
  of a multiple and of a leaf below its length.
* `coeff_mul_eq_laurentConv`: for factors with `2T + 1` and `2S + 1` slots, the entries of a
  product are `laurentConv T S` of the entries of the factors.
* `coeff_shift_eq_laurentShift`: for an expression with at most `2T + 1` slots, the entries of a
  shift by `d` are `laurentShift T d` of its entries.
* `coeff_mul_leaf_eq_laurentConv`, `coeff_shift_leaf_eq_laurentShift`: the same for leaves, with
  the rows of the leaves in place of their entries.

## Relations

`CAS.Numerics.RowExpr`, `RowExpr.coeff`, `RowExpr.len`, `RowExpr.coeff_eq_zero`
(`Upstream/SymLean/Numerics/RowExpr.lean`); `laurentConv`, `laurentShift` (PDEAtlas,
`TrigLaurentProduct.lean`). `NavierStokes/Nonuniqueness/Exact/InverseResidual/OperatorRowsNear.lean`
uses the bridges for the velocity rows of (4.77) of arXiv:2509.25116v3 (p. 43).
`RowExpr.coeff_add` and `RowExpr.coeff_smul` hold over every commutative ring and belong next to
`RowExpr.coeff`; they are declared in its namespace.

## What stays open

A product whose factors have fewer slots than their windows is not stated: the chains of the
first user have factors of exactly `2T + 1` and `2S + 1` slots.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open CAS.Numerics Finset

/-! ### The convolution as a double sum -/

/-- For a fixed slot `i` of the first row, the sum over the slots `j < m` of the second row of
the pairs with `i + j = q` has one term: the entry `q - i`, if `i ≤ q` and `q - i < m`. -/
theorem sum_ite_add_eq_mul_ite (x : ℝ) (ψ : ℕ → ℝ) (m i q : ℕ) :
    ∑ j ∈ range m, (if i + j = q then x * ψ j else 0) =
      x * (if i ≤ q ∧ q - i < m then ψ (q - i) else 0) := by
  by_cases h : i ≤ q ∧ q - i < m
  · rw [ite_eq_left h, sum_eq_single_of_mem (f := fun j ↦ if i + j = q then x * ψ j else 0) (q - i)
      (mem_range.mpr h.2) fun j _ hj ↦ ite_eq_right (by omega)]
    exact ite_eq_left (by omega)
  · rw [ite_eq_right h, mul_zero]
    exact sum_eq_zero fun j hj ↦ ite_eq_right (by have := mem_range.mp hj; omega)

/-- **The convolution of two rows as a double sum**: `laurentConv T S φ ψ q` is the sum of
`φ i * ψ j` over the pairs `i ≤ 2T`, `j ≤ 2S` with `i + j = q`. -/
theorem laurentConv_eq_sum_sum (T S : ℕ) (φ ψ : ℕ → ℝ) (q : ℕ) :
    laurentConv T S φ ψ q = ∑ i ∈ range (2 * T + 1), ∑ j ∈ range (2 * S + 1),
      if i + j = q then φ i * ψ j else 0 := by
  unfold laurentConv
  exact sum_congr rfl fun i _ ↦ (sum_ite_add_eq_mul_ite (φ i) ψ (2 * S + 1) i q).symm

/-- A convolution reads its two rows on their windows only. -/
theorem laurentConv_congr {T S : ℕ} {φ φ' ψ ψ' : ℕ → ℝ} (hφ : ∀ i < 2 * T + 1, φ i = φ' i)
    (hψ : ∀ j < 2 * S + 1, ψ j = ψ' j) : laurentConv T S φ ψ = laurentConv T S φ' ψ' := by
  funext k
  unfold laurentConv
  refine sum_congr rfl fun i hi ↦ ?_
  rw [hφ i (mem_range.mp hi)]
  by_cases h : i ≤ k ∧ k - i < 2 * S + 1
  · rw [ite_eq_left h, ite_eq_left h, hψ _ h.2]
  · rw [ite_eq_right h, ite_eq_right h]

/-- A shift reads its row on its window only. -/
theorem laurentShift_congr {T : ℕ} {φ φ' : ℕ → ℝ} (h : ∀ i < 2 * T + 1, φ i = φ' i) (d : ℕ) :
    laurentShift T d φ = laurentShift T d φ' := by
  funext i
  unfold laurentShift
  by_cases hc : d ≤ i ∧ i - d < 2 * T + 1
  · rw [ite_eq_left hc, ite_eq_left hc, h _ hc.2]
  · rw [ite_eq_right hc, ite_eq_right hc]

/-! ### The entries of an expression -/

variable {ι κ : Type}

/-- The entries of a sum of two expressions are the sums of the entries. -/
theorem _root_.CAS.Numerics.RowExpr.coeff_add (n : ι → ℕ) (ρ : ι → ℕ → ℝ) (ζ : κ → ℝ)
    (a b : RowExpr ι κ) (q : ℕ) :
    RowExpr.coeff n ρ ζ (.add a b) q = RowExpr.coeff n ρ ζ a q + RowExpr.coeff n ρ ζ b q := by
  simp only [RowExpr.coeff]

/-- The entries of a multiple of an expression are the scalar times the entries. -/
theorem _root_.CAS.Numerics.RowExpr.coeff_smul (n : ι → ℕ) (ρ : ι → ℕ → ℝ) (ζ : κ → ℝ) (k : κ)
    (a : RowExpr ι κ) (q : ℕ) :
    RowExpr.coeff n ρ ζ (.smul k a) q = ζ k * RowExpr.coeff n ρ ζ a q := by
  simp only [RowExpr.coeff]

/-- Below its length a leaf has the entries of its row. -/
theorem _root_.CAS.Numerics.RowExpr.coeff_leaf_of_lt (n : ι → ℕ) (ρ : ι → ℕ → ℝ) (ζ : κ → ℝ)
    (i : ι) {q : ℕ} (hq : q < n i) : RowExpr.coeff n ρ ζ (.leaf i) q = ρ i q := by
  have e : RowExpr.coeff n ρ ζ (.leaf i) q = if q < n i then ρ i q else 0 := by
    simp only [RowExpr.coeff]
  rw [e, ite_eq_left hq]

/-- **The entries of a product are the convolution of the entries of the factors**, when the
factors have `2T + 1` and `2S + 1` slots. -/
theorem coeff_mul_eq_laurentConv (n : ι → ℕ) (ρ : ι → ℕ → ℝ) (ζ : κ → ℝ) (a b : RowExpr ι κ)
    {T S : ℕ} (ha : RowExpr.len n a = 2 * T + 1) (hb : RowExpr.len n b = 2 * S + 1) :
    RowExpr.coeff n ρ ζ (.mul a b) =
      laurentConv T S (RowExpr.coeff n ρ ζ a) (RowExpr.coeff n ρ ζ b) := by
  funext q
  have e : RowExpr.coeff n ρ ζ (.mul a b) q =
      ∑ i ∈ range (RowExpr.len n a), ∑ j ∈ range (RowExpr.len n b),
        if i + j = q then RowExpr.coeff n ρ ζ a i * RowExpr.coeff n ρ ζ b j else 0 := by
    simp only [RowExpr.coeff]
  rw [e, ha, hb, laurentConv_eq_sum_sum]

/-- **The entries of a shift are the shift of the entries**, on every window that holds the
expression: the entries past the length of the expression vanish. -/
theorem coeff_shift_eq_laurentShift (n : ι → ℕ) (ρ : ι → ℕ → ℝ) (ζ : κ → ℝ) (a : RowExpr ι κ)
    {T : ℕ} (ha : RowExpr.len n a ≤ 2 * T + 1) (d : ℕ) :
    RowExpr.coeff n ρ ζ (.shift d a) = laurentShift T d (RowExpr.coeff n ρ ζ a) := by
  funext q
  have e : RowExpr.coeff n ρ ζ (.shift d a) q =
      if d ≤ q then RowExpr.coeff n ρ ζ a (q - d) else 0 := by
    simp only [RowExpr.coeff]
  rw [e]
  unfold laurentShift
  by_cases h1 : d ≤ q
  · by_cases h2 : q - d < 2 * T + 1
    · rw [ite_eq_left h1, ite_eq_left (show d ≤ q ∧ q - d < 2 * T + 1 from ⟨h1, h2⟩)]
    · rw [ite_eq_left h1, ite_eq_right (show ¬ (d ≤ q ∧ q - d < 2 * T + 1) from fun h ↦ h2 h.2)]
      exact RowExpr.coeff_eq_zero n ρ ζ a (by omega)
  · rw [ite_eq_right h1, ite_eq_right (show ¬ (d ≤ q ∧ q - d < 2 * T + 1) from fun h ↦ h1 h.1)]

/-- **The product of two leaves is the convolution of their rows**, for leaves of `2T + 1` and
`2S + 1` slots. -/
theorem coeff_mul_leaf_eq_laurentConv (n : ι → ℕ) (ρ : ι → ℕ → ℝ) (ζ : κ → ℝ) (f p : ι)
    {T S : ℕ} (hf : n f = 2 * T + 1) (hp : n p = 2 * S + 1) :
    RowExpr.coeff n ρ ζ (.mul (.leaf f) (.leaf p)) = laurentConv T S (ρ f) (ρ p) := by
  rw [coeff_mul_eq_laurentConv n ρ ζ (.leaf f) (.leaf p) hf hp]
  exact laurentConv_congr
    (fun i hi ↦ RowExpr.coeff_leaf_of_lt n ρ ζ f (lt_of_lt_of_eq hi hf.symm))
    (fun j hj ↦ RowExpr.coeff_leaf_of_lt n ρ ζ p (lt_of_lt_of_eq hj hp.symm))

/-- **A shifted leaf is the shift of its row**, for a leaf of `2T + 1` slots. -/
theorem coeff_shift_leaf_eq_laurentShift (n : ι → ℕ) (ρ : ι → ℕ → ℝ) (ζ : κ → ℝ) (f : ι)
    {T : ℕ} (hf : n f = 2 * T + 1) (d : ℕ) :
    RowExpr.coeff n ρ ζ (.shift d (.leaf f)) = laurentShift T d (ρ f) := by
  rw [coeff_shift_eq_laurentShift n ρ ζ (.leaf f) (le_of_eq hf) d]
  exact laurentShift_congr
    (fun i hi ↦ RowExpr.coeff_leaf_of_lt n ρ ζ f (lt_of_lt_of_eq hi hf.symm)) d

end PDE.Analysis
