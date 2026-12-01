/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2RowParity

/-!
# The Laurent rows of a table: linear in the table, and moved on a wider window

## Motivation

At a fixed `β` a table in `(β, θ)` has two Laurent rows on a window `T`
(`cosLaurentRowθ`, `sinLaurentRowθ`). A program forms the row of a combination `p - c q` of two
tables from the rows of `p` and of `q`, where `q` has a smaller degree in `θ` and its row was
computed on a smaller window. Which row of `p - c q` is that, slot by slot?

## The idea

The Laurent row is linear in the table, and it does not see a padding of the table to larger
degrees: the padded coefficients are zero. On a window `T + d` the row of a table of degree
at most `T` is its row on the window `T` moved up by `d` slots, and zero at the other slots
(`laurentShift`): the mode `a cos (f θ)` sits at the slots `T ± f`, which move with the centre
of the window. So the row of `p - c q` on the window of `p` is the row of `p` minus `c` times
the moved row of `q`.

## Main results

All for every table over a field `R` with an algebra map to `ℝ`, all modes in `β`, all windows
and all slots (scope: all).

* `cosLaurent_add_eq_laurentShift`, `sinLaurent_add_eq_laurentShift`: for a frequency
  `f ≤ T`, the coefficients of one mode on the window `T + d` are `laurentShift T d` of those
  on the window `T`, at every slot.
* `cosLaurent_sub`, `cosLaurent_mul`, `cosLaurent_zero`, `sinLaurent_sub`, `sinLaurent_mul`,
  `sinLaurent_zero`: the coefficients of one mode are linear in its amplitude.
* `cosLaurentRowθ_sub`, `cosLaurentRowθ_smul`, `cosLaurentRowθ_resize`, and the same for
  `sinLaurentRowθ`: the rows are linear in the table and do not change under padding.
* `cosLaurentRowθ_add_eq_laurentShift`, `sinLaurentRowθ_add_eq_laurentShift`: for `Mθ ≤ T`,
  the row on the window `T + d` is `laurentShift T d` of the row on the window `T`, at every
  slot.
* `sum_laurentShift`, `sum_add_eq_laurentShift`, `sum_rowθ_resize`: the three facts about
  sums that the cosine and the sine rows share (a sum of moved rows is the moved sum; a sum of
  modes on a wider window; a sum over a padded row).

## Relations

`cosLaurentRowθ`, `sinLaurentRowθ`, `rowθ_sub`, `rowθ_smul`, `rowθ_resize`,
`rowθ_eq_zero_of_lt` (staged, `TrigPoly2Rows.lean`); `cosLaurent`, `sinLaurent` (PDEAtlas,
`TrigLaurent.lean`); `laurentShift` (PDEAtlas, `TrigLaurentProduct.lean`).
`cosLaurentRowθ_add_right` and `sinLaurentRowθ_add_right` (staged, `TrigPoly2RowParity.lean`)
give the slots `i + d` of the wider window without a bound on the degree; the statements here
add the slots outside `[d, d + 2T]`, where the row is zero when `Mθ ≤ T`. BlowupZoo uses them
for the rows of the columns `R_j - μ_j v` of the odd residual
(`NavierStokes/Nonuniqueness/Exact/RowPairing/DifferenceRows.lean`).

## What stays open

The rows of a sum `p + q` are not stated (`p - (-1) • q` is not a substitute for a lemma; add
`cosLaurentRowθ_add` when a user needs it). A window that is not of the form `T + d` with
`Mθ ≤ T` is not treated.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open Finset

/-! ### One mode -/

/-- For a frequency `f ≤ T`, the coefficients of `a cos (f θ)` on the window `T + d` are those
on the window `T` moved up by `d` slots, and zero at the other slots (all `d`, `a`, all
slots). -/
theorem cosLaurent_add_eq_laurentShift {T f : ℕ} (hf : f ≤ T) (d : ℕ) (a : ℝ) :
    cosLaurent (T + d) f a = laurentShift T d (cosLaurent T f a) := by
  funext i
  unfold laurentShift cosLaurent
  split_ifs <;> first | rfl | omega

/-- For a frequency `f ≤ T`, the coefficients of `a sin (f θ)` on the window `T + d` are those
on the window `T` moved up by `d` slots, and zero at the other slots (all `d`, `a`, all
slots). -/
theorem sinLaurent_add_eq_laurentShift {T f : ℕ} (hf : f ≤ T) (d : ℕ) (a : ℝ) :
    sinLaurent (T + d) f a = laurentShift T d (sinLaurent T f a) := by
  funext i
  unfold laurentShift sinLaurent
  split_ifs <;> first | rfl | omega

/-- The coefficients of a cosine mode are additive in its amplitude (difference). -/
theorem cosLaurent_sub (T f : ℕ) (a b : ℝ) (i : ℕ) :
    cosLaurent T f (a - b) i = cosLaurent T f a i - cosLaurent T f b i := by
  unfold cosLaurent
  split_ifs <;> ring

/-- The coefficients of a cosine mode are homogeneous in its amplitude. -/
theorem cosLaurent_mul (T f : ℕ) (c a : ℝ) (i : ℕ) :
    cosLaurent T f (c * a) i = c * cosLaurent T f a i := by
  unfold cosLaurent
  split_ifs <;> ring

/-- The coefficients of a cosine mode of amplitude zero vanish. -/
theorem cosLaurent_zero (T f i : ℕ) : cosLaurent T f 0 i = 0 := by
  unfold cosLaurent
  split_ifs <;> ring

/-- The coefficients of a sine mode are additive in its amplitude (difference). -/
theorem sinLaurent_sub (T f : ℕ) (a b : ℝ) (i : ℕ) :
    sinLaurent T f (a - b) i = sinLaurent T f a i - sinLaurent T f b i := by
  unfold sinLaurent
  split_ifs <;> ring

/-- The coefficients of a sine mode are homogeneous in its amplitude. -/
theorem sinLaurent_mul (T f : ℕ) (c a : ℝ) (i : ℕ) :
    sinLaurent T f (c * a) i = c * sinLaurent T f a i := by
  unfold sinLaurent
  split_ifs <;> ring

/-- The coefficients of a sine mode of amplitude zero vanish. -/
theorem sinLaurent_zero (T f i : ℕ) : sinLaurent T f 0 i = 0 := by
  unfold sinLaurent
  split_ifs <;> ring

/-! ### Sums of moved rows -/

/-- A finite sum of rows moved up by `d` slots is the moved sum of the rows, at every slot. -/
theorem sum_laurentShift {ι : Type*} (T d : ℕ) (s : Finset ι) (φ : ι → ℕ → ℝ) (i : ℕ) :
    ∑ l ∈ s, laurentShift T d (φ l) i = laurentShift T d (fun q ↦ ∑ l ∈ s, φ l q) i := by
  by_cases h : d ≤ i ∧ i - d < 2 * T + 1
  · rw [show laurentShift T d (fun q ↦ ∑ l ∈ s, φ l q) i = ∑ l ∈ s, φ l (i - d) from
      ite_eq_left h]
    exact sum_congr rfl fun l _ ↦ ite_eq_left h
  · rw [show laurentShift T d (fun q ↦ ∑ l ∈ s, φ l q) i = 0 from ite_eq_right h]
    exact sum_eq_zero fun l _ ↦ ite_eq_right h

/-- **A sum of modes on a wider window.** Let `ψ T f a` be the coefficients on the window `T`
of a mode of frequency `f` and amplitude `a`, with `ψ (T + d) f a = laurentShift T d (ψ T f a)`
for `f ≤ T` (the cosine and the sine modes have it). Then the sum of the modes of the
frequencies `l ≤ M` with amplitudes `a l`, on the window `T + d` with `M ≤ T`, is the sum on
the window `T` moved up by `d` slots, at every slot. -/
theorem sum_add_eq_laurentShift {ψ : ℕ → ℕ → ℝ → ℕ → ℝ}
    (hψ : ∀ {T f : ℕ}, f ≤ T → ∀ (d : ℕ) (a : ℝ), ψ (T + d) f a = laurentShift T d (ψ T f a))
    (a : ℕ → ℝ) {M T : ℕ} (hT : M ≤ T) (d i : ℕ) :
    ∑ l ∈ range (M + 1), ψ (T + d) l (a l) i =
      laurentShift T d (fun q ↦ ∑ l ∈ range (M + 1), ψ T l (a l) q) i := by
  have e : ∀ l ∈ range (M + 1), ψ (T + d) l (a l) i = laurentShift T d (ψ T l (a l)) i :=
    fun l hl ↦ congrFun (hψ ((Nat.lt_succ_iff.mp (mem_range.mp hl)).trans hT) d (a l)) i
  rw [sum_congr rfl e]
  exact sum_laurentShift T d _ _ i

end PDE.Analysis

namespace PDE.Analysis.TrigPoly2

open Finset

variable {Mβ Mθ : ℕ} {R : Type} [Field R] [Algebra R ℝ]

/-! ### The rows are linear in the table -/

/-- The cosine row of a difference of two tables is the difference of the cosine rows (all
tables of one pair of degrees, all modes, windows and slots). -/
theorem cosLaurentRowθ_sub (p q : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (T i : ℕ) :
    (p - q).cosLaurentRowθ A T i = p.cosLaurentRowθ A T i - q.cosLaurentRowθ A T i := by
  simp only [cosLaurentRowθ, rowθ_sub, cosLaurent_sub, sum_sub_distrib]

/-- The sine row of a difference of two tables is the difference of the sine rows. -/
theorem sinLaurentRowθ_sub (p q : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (T i : ℕ) :
    (p - q).sinLaurentRowθ A T i = p.sinLaurentRowθ A T i - q.sinLaurentRowθ A T i := by
  simp only [sinLaurentRowθ, rowθ_sub, sinLaurent_sub, sum_sub_distrib]

/-- The cosine row of a multiple of a table is the multiple of the cosine row. -/
theorem cosLaurentRowθ_smul (c : R) (p : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (T i : ℕ) :
    (c • p).cosLaurentRowθ A T i = algebraMap R ℝ c * p.cosLaurentRowθ A T i := by
  simp only [cosLaurentRowθ, rowθ_smul, cosLaurent_mul, mul_sum]

/-- The sine row of a multiple of a table is the multiple of the sine row. -/
theorem sinLaurentRowθ_smul (c : R) (p : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) (T i : ℕ) :
    (c • p).sinLaurentRowθ A T i = algebraMap R ℝ c * p.sinLaurentRowθ A T i := by
  simp only [sinLaurentRowθ, rowθ_smul, sinLaurent_mul, mul_sum]

/-! ### Padding -/

/-- **A sum over the padded row is the sum over the row.** For a family `ψ l` of functions of
the entry `l` of a row with `ψ l 0 = 0`, the sum of `ψ l` over the row `j` of a table padded
to larger degrees is the sum over the row of the table: the padded entries are zero. -/
theorem sum_rowθ_resize {Nβ Nθ : ℕ} (p : TrigPoly2 Mβ Mθ R) (h₁ : Mβ ≤ Nβ) (h₂ : Mθ ≤ Nθ)
    (A : Fin 2 → ℕ → ℝ) (j : Fin 2) {ψ : ℕ → ℝ → ℝ} (hψ : ∀ l, ψ l 0 = 0) :
    ∑ l ∈ range (Nθ + 1), ψ l ((p.resize : TrigPoly2 Nβ Nθ R).rowθ A j l) =
      ∑ l ∈ range (Mθ + 1), ψ l (p.rowθ A j l) := by
  have e : ∀ l ∈ range (Nθ + 1), ψ l ((p.resize : TrigPoly2 Nβ Nθ R).rowθ A j l) =
      ψ l (p.rowθ A j l) := fun l _ ↦ by rw [rowθ_resize p h₁ h₂]
  have z : ∀ l ∈ range (Nθ + 1), l ∉ range (Mθ + 1) → ψ l (p.rowθ A j l) = 0 :=
    fun l _ hl ↦ by
      have hl' : Mθ < l := by
        rw [mem_range] at hl
        omega
      rw [rowθ_eq_zero_of_lt p A j hl', hψ]
  rw [sum_congr rfl e]
  exact (sum_subset (range_subset_range.2 (by omega)) z).symm

/-- Padding a table to larger degrees keeps its cosine row, on every window and at every
slot: `sum_rowθ_resize` for the coefficients of the cosine modes. -/
theorem cosLaurentRowθ_resize {Nβ Nθ : ℕ} (p : TrigPoly2 Mβ Mθ R) (h₁ : Mβ ≤ Nβ)
    (h₂ : Mθ ≤ Nθ) (A : Fin 2 → ℕ → ℝ) (T i : ℕ) :
    (p.resize : TrigPoly2 Nβ Nθ R).cosLaurentRowθ A T i = p.cosLaurentRowθ A T i :=
  sum_rowθ_resize p h₁ h₂ A 0 (ψ := fun l a ↦ cosLaurent T l a i) fun l ↦ cosLaurent_zero T l i

/-- Padding a table to larger degrees keeps its sine row, on every window and at every slot. -/
theorem sinLaurentRowθ_resize {Nβ Nθ : ℕ} (p : TrigPoly2 Mβ Mθ R) (h₁ : Mβ ≤ Nβ)
    (h₂ : Mθ ≤ Nθ) (A : Fin 2 → ℕ → ℝ) (T i : ℕ) :
    (p.resize : TrigPoly2 Nβ Nθ R).sinLaurentRowθ A T i = p.sinLaurentRowθ A T i :=
  sum_rowθ_resize p h₁ h₂ A 1 (ψ := fun l a ↦ sinLaurent T l a i) fun l ↦ sinLaurent_zero T l i

/-! ### A wider window -/

/-- **The cosine row on a wider window.** For a window `T ≥ Mθ` and every `d`, the cosine row
of a table on the window `T + d` is its cosine row on the window `T` moved up by `d` slots:
`laurentShift T d` of it, at every slot (zero below the slot `d` and from the slot
`d + 2T + 1` on). -/
theorem cosLaurentRowθ_add_eq_laurentShift (p : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) {T : ℕ}
    (hT : Mθ ≤ T) (d i : ℕ) :
    p.cosLaurentRowθ A (T + d) i = laurentShift T d (p.cosLaurentRowθ A T) i :=
  sum_add_eq_laurentShift cosLaurent_add_eq_laurentShift (fun l ↦ p.rowθ A 0 l) hT d i

/-- **The sine row on a wider window.** For a window `T ≥ Mθ` and every `d`, the sine row of a
table on the window `T + d` is `laurentShift T d` of its sine row on the window `T`, at every
slot. -/
theorem sinLaurentRowθ_add_eq_laurentShift (p : TrigPoly2 Mβ Mθ R) (A : Fin 2 → ℕ → ℝ) {T : ℕ}
    (hT : Mθ ≤ T) (d i : ℕ) :
    p.sinLaurentRowθ A (T + d) i = laurentShift T d (p.sinLaurentRowθ A T) i :=
  sum_add_eq_laurentShift sinLaurent_add_eq_laurentShift (fun l ↦ p.rowθ A 1 l) hT d i

end PDE.Analysis.TrigPoly2
