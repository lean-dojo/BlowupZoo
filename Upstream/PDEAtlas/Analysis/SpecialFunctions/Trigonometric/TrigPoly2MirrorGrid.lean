/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.Approximation.FrequencyClosureNorm
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Mesh

/-!
# The sampled bound for tables with no parity about `β = 0`

## Motivation

The grid bound (7.2) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 67) bounds one
trigonometric function on the plane by its values at the nodes of a grid of a period or of a
domain reduced by symmetries. Its form for the Euclidean norm of finitely many tables
(`sum_sq_eval_le_of_quadrant_grid`) takes the nodes of a grid of the quarter period
`[0, π/2]²`, when every table has a parity about `0` and about `π/2` in each variable. Which
nodes are needed when the tables have no parity about `β = 0`?

## The idea

The nodes of the quarter period and their images under `β ↦ -β`. A table with a parity about
`β = π/2` keeps its absolute value under `β ↦ π - β`, and it has the period `2π`, so every
value of the sum of squares is taken at a point with `-π/2 ≤ β ≤ π/2`. With the two parities in
`θ` the rectangle `[-π/2, π/2] × [0, π/2]` carries every value, and the grid bound on a
rectangle applies with twice as many steps in `β`. The nodes with `β < 0` are the images of
the nodes of the quarter period. When the tables are sums of an even and an odd part in `β`,
the values at `-β` are those of the difference of the two parts at `β`, so the second family of
nodes is a second family of tables on the same nodes.

## Main results

* `PDE.Analysis.exists_mem_Icc_neg_half_eq` (all functions with `g (π - x) = g x` and the
  period `2π`): every value is taken on `[-π/2, π/2]`.
* `PDE.Analysis.TrigPoly2.sum_sq_eval_le_of_mirror_grid` (all finite families of real tables
  with a parity about `β = π/2`, `θ = 0` and `θ = π/2`, all grids): if the sum of the squares
  is at most `S²` at the nodes of the quarter period and at their images under `β ↦ -β`, it is
  at most `(S / (1 - ρ))²` at every point, with `ρ = ((Mβ hβ)² + (Mθ hθ)²)/8 < 1`.
* An `example` at the end of the module (all finite families of real tables with the four
  parities): the form for the quarter period is a case of the statement.

## Relations

The grid bound on a rectangle is `Approximation.sqrt_sum_sq_le_of_grid_of_mem_trigSums`, and
the form for the quarter period is `TrigPoly2.sum_sq_eval_le_of_quadrant_grid` (both in
`Approximation/FrequencyClosureNorm.lean`): for tables with a parity about `β = 0` the second
family of nodes repeats the first, by `ParityAtβ.abs_eval_neg`, which the example at the end
of the module proves for real tables. The reflections in one variable are
`exists_mem_Icc_quarter_eq` and `exists_mem_Icc_half_eq` of `Reflection.lean`, of which the
first lemma here is a third case. The period is PDEAtlas's `TrigPoly2.eval_add_two_pi_β`.
BlowupZoo applies the statement to the nine gradient tables of the eigenfunction of
arXiv:2509.25116v3, whose part of the first angular column is odd about `β = 0` and whose
other part is even.

## What stays open

The statement is for real tables, since PDEAtlas has the period of a table for real
coefficients only.
-/

@[expose] public section

open Set Finset

namespace PDE.Analysis

/-- **The half period about `0` carries every value.** If `g (π - x) = g x` for all `x` and `g`
has the period `2π`, then every value of `g` is taken on `[-π/2, π/2]`. This is the rule for a
function with a parity about `π/2` only. -/
theorem exists_mem_Icc_neg_half_eq {α : Type*} {g : ℝ → α} (hπ : ∀ x, g (Real.pi - x) = g x)
    (hper : Function.Periodic g (2 * Real.pi)) (x : ℝ) :
    ∃ y ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), g x = g y := by
  obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico Real.two_pi_pos x (-(Real.pi / 2))
  rcases le_or_gt y (Real.pi / 2) with h | h
  · exact ⟨y, ⟨hy.1, h⟩, hxy⟩
  · exact ⟨Real.pi - y, ⟨by linarith [hy.2], by linarith⟩, by rw [hπ]; exact hxy⟩

end PDE.Analysis

namespace PDE.Analysis.TrigPoly2

variable {Mβ Mθ : ℕ}

/-- **(7.2) for the sum of the squares of finitely many tables with no parity about `β = 0`.**
Let `p i`, `i` in a finite type, be real tables of degree `(Mβ, Mθ)`, each with a parity about
`β = π/2`, about `θ = 0` and about `θ = π/2`. The parities may differ from table to table. Let
`∑ᵢ (p i)² ≤ S²` at the nodes `(a hβ, b hθ)` and at the nodes `(-a hβ, b hθ)`, `a ≤ Nβ`,
`b ≤ Nθ`, of the grid with `hβ = π/(2Nβ)` and `hθ = π/(2Nθ)`, and let `S ≥ 0`. If
`ρ = ((Mβ hβ)² + (Mθ hθ)²)/8 < 1`, then `∑ᵢ (p i)² ≤ (S/(1 - ρ))²` at every point.

The proof is `Approximation.sqrt_sum_sq_le_of_grid_of_mem_trigSums` on the rectangle
`[-π/2, π/2] × [0, π/2]` with `2 Nβ` steps in `β`: the reflection `β ↦ π - β` and the period
move every `β` into `[-π/2, π/2]`, and the two reflections in `θ` move `θ` into `[0, π/2]`. -/
theorem sum_sq_eval_le_of_mirror_grid {ι : Type*} [Fintype ι] (p : ι → TrigPoly2 Mβ Mθ ℝ)
    (hβπ : ∀ i, ∃ e, (p i).ParityAtβ (Real.pi / 2) e)
    (hθ0 : ∀ i, ∃ e, (p i).ParityAtθ 0 e) (hθπ : ∀ i, ∃ e, (p i).ParityAtθ (Real.pi / 2) e)
    {Nβ Nθ : ℕ} (hNβ : 0 < Nβ) (hNθ : 0 < Nθ) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ a : ℕ, a ≤ Nβ → ∀ b : ℕ, b ≤ Nθ →
      ∑ i, (p i).eval (a * (Real.pi / 2 / Nβ)) (b * (Real.pi / 2 / Nθ)) ^ 2 ≤ S ^ 2)
    (hS' : ∀ a : ℕ, a ≤ Nβ → ∀ b : ℕ, b ≤ Nθ →
      ∑ i, (p i).eval (-(a * (Real.pi / 2 / Nβ))) (b * (Real.pi / 2 / Nθ)) ^ 2 ≤ S ^ 2)
    (hden : ((Mβ * (Real.pi / 2 / Nβ)) ^ 2 + (Mθ * (Real.pi / 2 / Nθ)) ^ 2) / 8 < 1)
    (β θ : ℝ) :
    ∑ i, (p i).eval β θ ^ 2 ≤
      (S / (1 - ((Mβ * (Real.pi / 2 / Nβ)) ^ 2 + (Mθ * (Real.pi / 2 / Nθ)) ^ 2) / 8)) ^ 2 := by
  have hNβ' : (0 : ℝ) < Nβ := Nat.cast_pos.mpr hNβ
  have hNθ' : (0 : ℝ) < Nθ := Nat.cast_pos.mpr hNθ
  have hLβ : (Nβ : ℝ) * (Real.pi / 2 / Nβ) = Real.pi / 2 := mul_div_cancel₀ _ hNβ'.ne'
  have hLθ : (Nθ : ℝ) * (Real.pi / 2 / Nθ) = Real.pi / 2 := mul_div_cancel₀ _ hNθ'.ne'
  have hend : -(Real.pi / 2) + ((2 * Nβ : ℕ) : ℝ) * (Real.pi / 2 / Nβ) = Real.pi / 2 := by
    push_cast
    rw [mul_assoc, hLβ]
    ring
  -- the rectangle `[-π/2, π/2] × [0, π/2]` carries every value of the sum of squares
  have hdom : ∀ β θ, ∃ β' ∈ Icc (-(Real.pi / 2))
      (-(Real.pi / 2) + ((2 * Nβ : ℕ) : ℝ) * (Real.pi / 2 / Nβ)),
      ∃ θ' ∈ Icc (0 : ℝ) (0 + Nθ * (Real.pi / 2 / Nθ)),
      ∑ i, (p i).eval β θ ^ 2 ≤ ∑ i, (p i).eval β' θ' ^ 2 := fun β θ ↦ by
    obtain ⟨β', hβ', h₁⟩ := exists_mem_Icc_neg_half_eq (g := fun b ↦ ∑ i, (p i).eval b θ ^ 2)
      (fun b ↦ Finset.sum_congr rfl fun i _ ↦ by
        obtain ⟨e, he⟩ := hβπ i
        exact (sq_eq_sq_iff_abs_eq_abs _ _).mpr (he.abs_eval_pi_sub b θ))
      (fun b ↦ Finset.sum_congr rfl fun i _ ↦ by rw [eval_add_two_pi_β]) β
    obtain ⟨θ', hθ', h₂⟩ := exists_mem_Icc_quarter_eq (g := fun t ↦ ∑ i, (p i).eval β' t ^ 2)
      (fun t ↦ Finset.sum_congr rfl fun i _ ↦ by
        obtain ⟨e, he⟩ := hθ0 i
        exact (sq_eq_sq_iff_abs_eq_abs _ _).mpr (he.abs_eval_neg β' t))
      (fun t ↦ Finset.sum_congr rfl fun i _ ↦ by
        obtain ⟨e, he⟩ := hθπ i
        exact (sq_eq_sq_iff_abs_eq_abs _ _).mpr (he.abs_eval_pi_sub β' t)) θ
    exact ⟨β', by rwa [hend], θ', by rwa [zero_add, hLθ], (h₁.trans h₂).le⟩
  have key := Approximation.sqrt_sum_sq_le_of_grid_of_mem_trigSums (f := fun i ↦ (p i).eval)
    (β₀ := -(Real.pi / 2)) (θ₀ := 0) (hβ := Real.pi / 2 / Nβ) (hθ := Real.pi / 2 / Nθ)
    (Nβ := 2 * Nβ) (Nθ := Nθ) (S := S) (Nat.cast_nonneg Mβ) (Nat.cast_nonneg Mθ)
    (by positivity) (by positivity) (by omega) hNθ (fun i ↦ (p i).eval_mem_trigSums_β)
    (fun i ↦ (p i).eval_mem_trigSums_θ)
    ⟨∑ i, (p i).l1Norm ^ 2, fun β θ ↦ Finset.sum_le_sum fun i _ ↦ by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((p i).abs_eval_le_l1Norm β θ) 2⟩
    hdom hS0 (fun a ha b hb ↦ ?_) hden β θ
  · exact (Real.sqrt_le_left (div_nonneg hS0 (sub_pos.mpr hden).le)).mp key
  · -- a node of the rectangle is a node of the quarter period or the image of one
    rw [zero_add]
    rcases le_total Nβ a with h | h
    · have e : -(Real.pi / 2) + (a : ℝ) * (Real.pi / 2 / Nβ) =
          ((a - Nβ : ℕ) : ℝ) * (Real.pi / 2 / Nβ) := by
        rw [Nat.cast_sub h, sub_mul, hLβ]
        ring
      rw [e]
      exact hS (a - Nβ) (by omega) b hb
    · have e : -(Real.pi / 2) + (a : ℝ) * (Real.pi / 2 / Nβ) =
          -(((Nβ - a : ℕ) : ℝ) * (Real.pi / 2 / Nβ)) := by
        rw [Nat.cast_sub h, sub_mul, hLβ]
        ring
      rw [e]
      exact hS' (Nβ - a) (by omega) b hb

/-- The form of (7.2) for the quarter period, `sum_sq_eval_le_of_quadrant_grid` for real
tables, is a case of `sum_sq_eval_le_of_mirror_grid`: tables with a parity about `β = 0` have
the same squares at a node and at its image under `β ↦ -β`. -/
example {ι : Type*} [Fintype ι] (p : ι → TrigPoly2 Mβ Mθ ℝ)
    (hβ0 : ∀ i, ∃ e, (p i).ParityAtβ 0 e) (hβπ : ∀ i, ∃ e, (p i).ParityAtβ (Real.pi / 2) e)
    (hθ0 : ∀ i, ∃ e, (p i).ParityAtθ 0 e) (hθπ : ∀ i, ∃ e, (p i).ParityAtθ (Real.pi / 2) e)
    {Nβ Nθ : ℕ} (hNβ : 0 < Nβ) (hNθ : 0 < Nθ) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ a : ℕ, a ≤ Nβ → ∀ b : ℕ, b ≤ Nθ →
      ∑ i, (p i).eval (a * (Real.pi / 2 / Nβ)) (b * (Real.pi / 2 / Nθ)) ^ 2 ≤ S ^ 2)
    (hden : ((Mβ * (Real.pi / 2 / Nβ)) ^ 2 + (Mθ * (Real.pi / 2 / Nθ)) ^ 2) / 8 < 1)
    (β θ : ℝ) :
    ∑ i, (p i).eval β θ ^ 2 ≤
      (S / (1 - ((Mβ * (Real.pi / 2 / Nβ)) ^ 2 + (Mθ * (Real.pi / 2 / Nθ)) ^ 2) / 8)) ^ 2 :=
  sum_sq_eval_le_of_mirror_grid p hβπ hθ0 hθπ hNβ hNθ hS0 hS
    (fun a ha b hb ↦ (Finset.sum_congr rfl fun i _ ↦ by
      obtain ⟨e, he⟩ := hβ0 i
      exact (sq_eq_sq_iff_abs_eq_abs _ _).mpr (he.abs_eval_neg _ _)).trans_le (hS a ha b hb))
    hden β θ

end PDE.Analysis.TrigPoly2
