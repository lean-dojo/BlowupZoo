/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.Matrix.DeflatedCertificate
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Eigenvalue counts in max-min form: the next eigenvalue and the retained ones

## Motivation

Let the deflated matrix `τ B - A + (A V) Λ⁻¹ (A V)ᵀ` of two form matrices and `m` columns `V`
have a nonnegative form. It bounds the quotient `uᵀ A u / uᵀ B u` by `τ` on the vectors with
`Vᵀ Aᵀ u = 0`. What does this say about the eigenvalues of the problem `A u = λ B u`, without
computing them, what does a lower bound of the quotient on the span of the columns say, and what
does one more vector add?

## The idea

The constraint `u ᵥ* (A * V) = 0` is `m` linear equations. A subspace of dimension above `m`
contains a nonzero solution, and there the quotient is at most `τ`. In the max-min form of the
eigenvalues, `λ_{m+1} = max over the subspaces W of dimension m + 1 of min over u in W of
uᵀ A u / uᵀ B u`, this is `λ_{m+1} ≤ τ`: at most `m` eigenvalues exceed `τ`. For the reading
as eigenvalues, `A` is symmetric and `B` is symmetric and positive definite. The first two
theorems do not assume this. The third assumes that `A - τ B` is symmetric, and not that `B` is
positive definite.

In the other direction, let the columns of `V` be linearly independent and let
`uᵀ A u ≥ τ uᵀ B u` on their span. The span is then a subspace of dimension `m` on which the
quotient is at least `τ`. In max-min form this is `λ_m ≥ τ`: at least `m` eigenvalues are at
least `τ`.

For one more eigenvalue, let `A - τ B` be symmetric and add one vector `x` to the columns. Let
the form of `A - τ B` have the margin `∑ j, w j d j²` at `V d`, with weights `w j > 0`, a value
at least `μ` at `x`, and cross terms `c j` with the columns such that `∑ j, c j² / w j < μ`.
Completing the square in each `d j` shows that the form is nonnegative on the span of the
columns and `x`, and that `x` is independent of the columns: `λ_{m+1} ≥ τ`.

## Main results

* `exists_dotProduct_mulVec_le_of_deflatedMatrix_nonneg` (all matrices, columns, weights and
  subspaces): if the deflated matrix has a nonnegative form, every subspace of dimension above
  the number of columns contains a nonzero `u` with `uᵀ A u ≤ τ uᵀ B u`.
* `exists_submodule_le_dotProduct_mulVec_of_columns` (all matrices and all linearly independent
  columns): if `uᵀ A u ≥ τ uᵀ B u` for every combination `u` of the columns, there is a subspace
  of dimension the number of columns on which this holds.
* `exists_submodule_le_dotProduct_mulVec_of_columns_cons` (all matrices with `A - τ B`
  symmetric, columns with a positive margin, and one more vector with small cross terms): there
  is a subspace of dimension one more than the number of columns on which `uᵀ A u ≥ τ uᵀ B u`.

## Relations

The bound on the constrained vectors is `dotProduct_mulVec_le_of_deflatedMatrix_nonneg`
(`DeflatedCertificate.lean`); the nonzero solution is Mathlib's
`LinearMap.ker_ne_bot_of_finrank_lt`. The dimension of the span is Mathlib's
`LinearMap.finrank_range_of_inj`. The columns with one more vector are Mathlib's
`Matrix.fromCols` with `Matrix.fromCols_mulVec`, and the third theorem is the second on these
columns. The symmetry of a form is `CAS.Numerics.dotProduct_mulVec_comm_of_isSymm`
(`Upstream/SymLean/Numerics/MatrixPerturbation.lean`).

The certificate of (4.74) and (4.75) of arXiv:2509.25116v3 uses the first theorem for the
claims "`λ^U_19 ≈ 0.449`" and "`λ^v_26 ≈ 0.444`" of p. 64, from above
(`exists_even_rayleigh_le`, `exists_odd_rayleigh_le`), the second for the claim that the
retained eigenvalues are at least `0.45` (`exists_even_rayleigh_ge`, `exists_odd_rayleigh_ge`),
and the third for the next eigenvalues from below (`exists_even_next_rayleigh_ge`,
`exists_odd_next_rayleigh_ge`), with one more vector for each sector. All six are in
`NavierStokes/Nonuniqueness/ExactCert/Capture/Final.lean`.

## What stays open

The eigenvalues are not defined here, so the statements are in max-min form. A lower bound of
the next eigenvalue is not a consequence of the deflated matrix: it needs one more vector
(`exists_submodule_le_dotProduct_mulVec_of_columns_cons`).
-/

@[expose] public section

open Finset Matrix

namespace PDE.Analysis.Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **The next eigenvalue from a deflated matrix, in max-min form.** If the deflated matrix
`τ B - A + (A V) Λ⁻¹ (A V)ᵀ` has a nonnegative form, every subspace `W` of dimension above the
number of columns of `V` contains a nonzero `u` with `uᵀ A u ≤ τ uᵀ B u`. So, for a symmetric
`A` and a positive definite `B`, at most as many eigenvalues of `A u = λ B u` as `V` has columns
exceed `τ`. The proof takes a nonzero `u` in `W`
with `u ᵥ* (A * V) = 0`, which exists by the dimensions, and applies the constrained bound. -/
theorem exists_dotProduct_mulVec_le_of_deflatedMatrix_nonneg
    {A B : _root_.Matrix ι ι ℝ} {V : _root_.Matrix ι κ ℝ} {μ : κ → ℝ} {τ : ℝ}
    (hS : ∀ u : ι → ℝ, 0 ≤ u ⬝ᵥ deflatedMatrix A B V μ τ *ᵥ u) (W : Submodule ℝ (ι → ℝ))
    (hW : Fintype.card κ < Module.finrank ℝ W) :
    ∃ u ∈ W, u ≠ 0 ∧ u ⬝ᵥ A *ᵥ u ≤ τ * (u ⬝ᵥ B *ᵥ u) := by
  have hker : LinearMap.ker ((A * V).vecMulLinear.comp W.subtype) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_fintype_fun_eq_card]; exact hW)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hker
  have horth : (x : ι → ℝ) ᵥ* (A * V) = 0 := LinearMap.mem_ker.mp hx
  exact ⟨x, x.2, fun h ↦ hx0 (Subtype.ext h),
    dotProduct_mulVec_le_of_deflatedMatrix_nonneg hS horth⟩

omit [DecidableEq κ] in
/-- **The retained eigenvalues from the span of the columns, in max-min form.** Let the columns
of `V` be linearly independent, and let `uᵀ A u ≥ τ uᵀ B u` for every combination `u = V d` of
them. Then there is a subspace of dimension the number of columns on which `uᵀ A u ≥ τ uᵀ B u`.
So, for a symmetric `A` and a positive definite `B`, at least as many eigenvalues of
`A u = λ B u` as `V` has columns are at least `τ`. The
subspace is the range of `d ↦ V d`, whose dimension is the number of columns because the map is
injective. -/
theorem exists_submodule_le_dotProduct_mulVec_of_columns
    {A B : _root_.Matrix ι ι ℝ} {V : _root_.Matrix ι κ ℝ} {τ : ℝ}
    (hV : ∀ d : κ → ℝ, V *ᵥ d = 0 → d = 0)
    (h : ∀ d : κ → ℝ, τ * ((V *ᵥ d) ⬝ᵥ B *ᵥ (V *ᵥ d)) ≤ (V *ᵥ d) ⬝ᵥ A *ᵥ (V *ᵥ d)) :
    ∃ W : Submodule ℝ (ι → ℝ), Module.finrank ℝ W = Fintype.card κ ∧
      ∀ u ∈ W, τ * (u ⬝ᵥ B *ᵥ u) ≤ u ⬝ᵥ A *ᵥ u := by
  refine ⟨LinearMap.range V.mulVecLin, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj, Module.finrank_fintype_fun_eq_card]
    exact (injective_iff_map_eq_zero V.mulVecLin).mpr fun d hd ↦ hV d hd
  · rintro _ ⟨d, rfl⟩
    exact h d

omit [DecidableEq κ] in
/-- **One more eigenvalue from one more vector, in max-min form.** Let `A - τ B` be symmetric,
let the columns of `V` satisfy `uᵀ A u ≥ τ uᵀ B u + ∑ j, w j d j²` for `u = V d`, with weights
`w j > 0`, and let `x` be a vector with `xᵀ (A - τ B) x ≥ μ` whose cross terms with the columns
are small: `|V_jᵀ (A - τ B) x| ≤ c j` and `∑ j, c j² / w j < μ`. Then there is a subspace of
dimension one more than the number of columns on which `uᵀ A u ≥ τ uᵀ B u`. So, for a symmetric
`A` and a positive definite `B`, one more eigenvalue of `A u = λ B u` is at least `τ`. The
subspace is spanned by the columns and `x`, as the range of Mathlib's `Matrix.fromCols` of the
column `x` and `V`: the form of `A - τ B` at `t x + V d` is at least
`t² (μ - ∑ j, c j² / w j)`, by completing the square in each `d j`. In the margin of
`gramMatrix_signs_dotProduct` the weights are `w j = θ λ j`. -/
theorem exists_submodule_le_dotProduct_mulVec_of_columns_cons
    {A B : _root_.Matrix ι ι ℝ} {V : _root_.Matrix ι κ ℝ} {x : ι → ℝ} {w c : κ → ℝ} {τ μ : ℝ}
    (hM : (A - τ • B).IsSymm) (hw : ∀ j, 0 < w j)
    (h1 : ∀ d : κ → ℝ, τ * ((V *ᵥ d) ⬝ᵥ B *ᵥ (V *ᵥ d)) + ∑ j, w j * d j ^ 2 ≤
      (V *ᵥ d) ⬝ᵥ A *ᵥ (V *ᵥ d))
    (h2 : ∀ j, |(fun i ↦ V i j) ⬝ᵥ (A - τ • B) *ᵥ x| ≤ c j)
    (h3 : μ ≤ x ⬝ᵥ (A - τ • B) *ᵥ x)
    (h4 : ∑ j, c j ^ 2 / w j < μ) :
    ∃ W : Submodule ℝ (ι → ℝ), Module.finrank ℝ W = Fintype.card κ + 1 ∧
      ∀ u ∈ W, τ * (u ⬝ᵥ B *ᵥ u) ≤ u ⬝ᵥ A *ᵥ u := by
  classical
  set M : _root_.Matrix ι ι ℝ := A - τ • B with hMdef
  have hQ : ∀ u : ι → ℝ, u ⬝ᵥ M *ᵥ u = u ⬝ᵥ A *ᵥ u - τ * (u ⬝ᵥ B *ᵥ u) := fun u ↦ by
    rw [hMdef, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hexp : ∀ (t : ℝ) (u : ι → ℝ), (t • x + u) ⬝ᵥ M *ᵥ (t • x + u) =
      t ^ 2 * (x ⬝ᵥ M *ᵥ x) + 2 * t * (u ⬝ᵥ M *ᵥ x) + u ⬝ᵥ M *ᵥ u := fun t u ↦ by
    rw [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul,
      CAS.Numerics.dotProduct_mulVec_comm_of_isSymm hM u x]
    simp only [smul_eq_mul]
    ring
  have hcross' : ∀ (d : κ → ℝ) (u : ι → ℝ), (V *ᵥ d) ⬝ᵥ u =
      ∑ j, d j * ((fun i ↦ V i j) ⬝ᵥ u) := fun d u ↦ by
    simp only [dotProduct, mulVec, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by ring
  have hcross : ∀ d : κ → ℝ, (V *ᵥ d) ⬝ᵥ M *ᵥ x =
      ∑ j, d j * ((fun i ↦ V i j) ⬝ᵥ M *ᵥ x) := fun d ↦ hcross' d _
  have hS : 0 < μ - ∑ j, c j ^ 2 / w j := sub_pos.mpr h4
  have key : ∀ (t : ℝ) (d : κ → ℝ), t ^ 2 * (μ - ∑ j, c j ^ 2 / w j) ≤
      (t • x + V *ᵥ d) ⬝ᵥ M *ᵥ (t • x + V *ᵥ d) := by
    intro t d
    rw [hexp, hcross]
    have hterm : ∀ j, -(t ^ 2 * (c j ^ 2 / w j)) ≤
        w j * d j ^ 2 + 2 * t * (d j * ((fun i ↦ V i j) ⬝ᵥ M *ᵥ x)) := fun j ↦ by
      have hp : 0 < w j := hw j
      set cj := (fun i ↦ V i j) ⬝ᵥ M *ᵥ x
      have hc : cj ^ 2 ≤ c j ^ 2 := sq_le_sq' (by linarith [abs_le.mp (h2 j)]) (abs_le.mp (h2 j)).2
      have hsq : 0 ≤ (w j * d j + t * cj) ^ 2 / w j := by positivity
      have e : (w j * d j + t * cj) ^ 2 / w j =
          w j * d j ^ 2 + 2 * t * (d j * cj) + t ^ 2 * (cj ^ 2 / w j) := by
        have hl := hp.ne'
        field_simp
        ring
      have hle : t ^ 2 * (cj ^ 2 / w j) ≤ t ^ 2 * (c j ^ 2 / w j) := by
        gcongr
      linarith
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ univ) ↦ hterm j
    rw [sum_neg_distrib, ← mul_sum, sum_add_distrib, ← mul_sum] at hsum
    have hV := h1 d
    have hq := hQ (V *ᵥ d)
    have hmul : t ^ 2 * μ ≤ t ^ 2 * (x ⬝ᵥ M *ᵥ x) := mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
    linarith
  -- the columns `x` and `V` side by side, indexed by `Unit ⊕ κ`
  set V' : _root_.Matrix ι (Unit ⊕ κ) ℝ := fromCols (replicateCol Unit x) V with hV'
  have hcons : ∀ d' : Unit ⊕ κ → ℝ,
      V' *ᵥ d' = d' (Sum.inl ()) • x + V *ᵥ fun j ↦ d' (Sum.inr j) := fun d' ↦ by
    rw [hV', fromCols_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct, mul_comm]
  have hform : ∀ d' : Unit ⊕ κ → ℝ, 0 ≤ (V' *ᵥ d') ⬝ᵥ M *ᵥ (V' *ᵥ d') := fun d' ↦ by
    rw [hcons]
    exact le_trans (mul_nonneg (sq_nonneg _) hS.le)
      (key (d' (Sum.inl ())) fun j ↦ d' (Sum.inr j))
  have h := exists_submodule_le_dotProduct_mulVec_of_columns (A := A) (B := B) (V := V') (τ := τ)
    ?_ (fun d' ↦ by linarith [hform d', hQ (V' *ᵥ d')])
  · rwa [Fintype.card_sum, Fintype.card_unit, add_comm] at h
  · intro d' hd'
    have hk := key (d' (Sum.inl ())) fun j ↦ d' (Sum.inr j)
    rw [← hcons, hd', zero_dotProduct] at hk
    have ht : d' (Sum.inl ()) = 0 := by
      by_contra hne
      have : 0 < d' (Sum.inl ()) ^ 2 * (μ - ∑ j, c j ^ 2 / w j) :=
        mul_pos (by positivity) hS
      linarith
    have hVd : V *ᵥ (fun j ↦ d' (Sum.inr j)) = 0 := by
      have := hd'
      rw [hcons, ht, zero_smul, zero_add] at this
      exact this
    have hd := h1 fun j ↦ d' (Sum.inr j)
    rw [hVd] at hd
    simp only [zero_dotProduct, mul_zero, zero_add] at hd
    have hnn : ∀ j, 0 ≤ w j * d' (Sum.inr j) ^ 2 := fun j ↦
      mul_nonneg (hw j).le (sq_nonneg _)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp
      (le_antisymm hd (Finset.sum_nonneg fun j _ ↦ hnn j))
    funext o
    rcases o with ⟨⟩ | j
    · exact ht
    · have hj := hz j (mem_univ j)
      rcases mul_eq_zero.mp hj with h0 | h0
      · exact absurd h0 (hw j).ne'
      · exact pow_eq_zero_iff (by norm_num) |>.mp h0

end PDE.Analysis.Matrix
