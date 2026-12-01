/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Interpolation
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Bernstein

/-!
# Second derivatives of a table from second differences at the nodes of a grid

## Motivation

A table `TrigPoly2 Mβ Mθ` is known at the nodes of a grid on the quarter period `[0, π/2]²`. How
large can its pure second derivatives be anywhere, and how large on one cell of a grid?

## The idea

The centred second difference of a section at a node is its second derivative there up to
`h² / 12` times a fourth derivative, and Bernstein's inequality bounds the fourth derivative by
the square of the frequency times the second. With the cell estimate between the nodes, `h² / 8`
times the same fourth derivative along the section and `h'² / 8` times a second derivative
across it, this closes: if the second differences at all nodes are at most `S`, the second
derivative is at most `S / (1 - ρ)` on the plane, with
`ρ = (1/12 + 1/8) (M h)² + (M' h')² / 8 = (5/24) (M h)² + (M' h')² / 8`. A table with a
parity about `0` and about `π/2` in each variable takes every absolute value of its second
derivative on `[0, π/2]²`, so the nodes of the quarter period are enough. At the nodes of the
two ends the stencil leaves the quarter period by one step; the parity gives these values.

On one cell the same two steps give a bound without the closure, when a bound `Γ` of the second
derivative on the plane is known: the largest of the four second differences at the corners,
plus `ρ Γ`. With a fine step `ρ` is small, so the bound on a cell follows the differences at its
own corners and not the largest value on the plane.

## Main results

* `Approximation.centralDiff_two` (all functions): the centred second difference is
  `(f(c - h) - 2 f(c) + f(c + h)) / h²`.
* `Approximation.abs_iteratedDeriv_le_of_centralDiff_of_bound_of_mem_trigSums` (all functions
  whose sections are trigonometric sums, all orders `m`, all cells): the derivative of order `m`
  on a cell from the four centred differences at its corners and a bound on the plane.
* `TrigPoly2.abs_eval_dβ_dβ_le_add_of_cell_differences`,
  `TrigPoly2.abs_eval_dθ_dθ_le_add_of_cell_differences` (all real tables, all cells): the two
  pure second derivatives on a cell, `S + ρ Γ`.
* `TrigPoly2.abs_eval_dβ_dβ_le_div_of_quadrant_differences`,
  `TrigPoly2.abs_eval_dθ_dθ_le_div_of_quadrant_differences` (all real tables with parities at
  `0` and `π/2`): the bound of `dβ (dβ p)` and of `dθ (dθ p)` on the plane from the second
  differences at the nodes `(i π/(2Nβ), j π/(2Nθ))`, `i ≤ Nβ`, `j ≤ Nθ`.

## Relations

Both are `Approximation.abs_iteratedDeriv_le_of_centralDiff_of_mem_trigSums` at order `2` with
the domain condition from `TrigPoly2.exists_quadrant_abs_eval_eq`, as
`TrigPoly2.abs_eval_le_div_of_quadrant_grid` is the case of order `0`. The derivative tables
keep the parities of the table in the other variable and, after two derivatives, in their own.
This is the closure of Section 7.3 of Hou, Wang and Yang (arXiv:2509.25116v3, p. 67) at order
two. The paper prints the case of order zero, (7.2); the form for order `m` is that of the
authors' code (see `FrequencyClosure`). BlowupZoo uses it for the bounds `D_ss`, `D_θθ` of
Section 7.4. `Approximation.centralDiff_two` belongs next to `centralDiff_zero` and
`centralDiff_one` of `FiniteDifference`. The bound on a cell,
`abs_iteratedDeriv_le_of_centralDiff_of_bound_of_mem_trigSums`, is
`abs_le_of_corners_of_bound_of_mem_trigSums` with the stencil error `abs_centralDiff_sub_le`;
it belongs in `FrequencyClosure`, where the proof of the closure repeats its corner step and
should use it.

## What stays open

The first derivative needs samples at the midpoints of the cells, or a step of two cells; it
is not stated. The two bounds of a second derivative on a cell,
`TrigPoly2.abs_eval_dβ_dβ_le_add_of_cell_differences` and its twin, have no user: the
certificate of the bound (4.71) of Hou, Wang and Yang inside the ball, where the bound on the
plane is more than twice the largest second difference, uses the bounds against a constant of
`TrigPoly2CellModel` instead. The bound at every order,
`abs_iteratedDeriv_le_of_centralDiff_of_bound_of_mem_trigSums`, is a step of the mixed closure
of `TrigPoly2CellModel`.
-/

@[expose] public section

open Set Real

namespace PDE.Analysis

namespace Approximation

/-- The centred second difference with step `h` at `c` is
`(f(c - h) - 2 f(c) + f(c + h)) / h²`. -/
theorem centralDiff_two (h : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    centralDiff h 2 f c = (f (c - h) - 2 * f c + f (c + h)) / h ^ 2 := by
  have e0 : c + ((0 : ℕ) - (2 : ℕ) / 2 : ℝ) * h = c - h := by norm_num; ring
  have e1 : c + ((1 : ℕ) - (2 : ℕ) / 2 : ℝ) * h = c := by norm_num
  have e2 : c + ((2 : ℕ) - (2 : ℕ) / 2 : ℝ) * h = c + h := by norm_num
  simp only [centralDiff, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [e0, e1, e2]
  norm_num
  ring

/-- **A derivative on a cell from centred differences at its corners, for a known bound.** Let
the sections `x ↦ f x y` be trigonometric sums with frequencies at most `M₀`, let the sections
`y ↦ ∂_x^m f(x, y)` be trigonometric sums with frequencies at most `M₁`, and let
`|∂_x^m f| ≤ Γ` on the plane. If the four centred differences of order `m` in `x` with the step
`h₀`, at the centres `a`, `a + h₀` on the lines `y = c`, `y = c + h₁`, are at most `S` in
absolute value, then on the cell `[a, a + h₀] × [c, c + h₁]`
`|∂_x^m f| ≤ S + (((m + 3) / 24) (M₀ h₀)² + (M₁ h₁)² / 8) Γ`.

Only the bound `Γ` is global. The corner values of `∂_x^m f` are within `(m h₀² / 24) M₀² Γ` of
the differences, by `abs_centralDiff_sub_le` and Bernstein's inequality, and
`abs_le_of_corners_of_bound_of_mem_trigSums` is the cell estimate. -/
theorem abs_iteratedDeriv_le_of_centralDiff_of_bound_of_mem_trigSums {f : ℝ → ℝ → ℝ} {m : ℕ}
    {M₀ M₁ a c h₀ h₁ S Γ x y : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hh₀ : 0 < h₀)
    (hf₀ : ∀ y, (fun x ↦ f x y) ∈ trigSums M₀ ℝ)
    (hf₁ : ∀ x, (fun y ↦ iteratedDeriv m (fun z ↦ f z y) x) ∈ trigSums M₁ ℝ)
    (hΓ : ∀ x y, |iteratedDeriv m (fun z ↦ f z y) x| ≤ Γ)
    (hS : ∀ u ∈ ({a, a + h₀} : Set ℝ), ∀ v ∈ ({c, c + h₁} : Set ℝ),
      |centralDiff h₀ m (fun z ↦ f z v) u| ≤ S)
    (hx : x ∈ Icc a (a + h₀)) (hy : y ∈ Icc c (c + h₁)) :
    |iteratedDeriv m (fun z ↦ f z y) x| ≤
      S + ((m + 3) / 24 * (M₀ * h₀) ^ 2 + (M₁ * h₁) ^ 2 / 8) * Γ := by
  refine (abs_le_of_corners_of_bound_of_mem_trigSums
    (g := fun x y ↦ iteratedDeriv m (fun z ↦ f z y) x)
    (B := S + (m : ℝ) / 24 * (M₀ * h₀) ^ 2 * Γ) (G := Γ) (h₀ := h₀) (h₁ := h₁) hM₀ hM₁
    (fun y ↦ iteratedDeriv_mem_trigSums (hf₀ y) m) hf₁ hΓ (fun u hu v hv ↦ ?_) hx hy).trans_eq
    (by ring)
  -- the corner value of the derivative is the difference up to the stencil error
  have hst := abs_centralDiff_sub_le (F := fun k ↦ iteratedDeriv k fun z ↦ f z v) (c := u)
    (B := M₀ ^ 2 * Γ) m hh₀
    (fun k _ w _ ↦ hasDerivAt_iteratedDeriv_of_mem_trigSums (hf₀ v) k w)
    (fun w _ ↦ abs_iteratedDeriv_add_two_le_of_mem_trigSums hM₀ (hf₀ v) m (fun z ↦ hΓ z v) w)
  simp only [iteratedDeriv_zero] at hst
  have hs := abs_le.mp hst
  have hd := abs_le.mp (hS u hu v hv)
  change |iteratedDeriv m (fun z ↦ f z v) u| ≤ S + (m : ℝ) / 24 * (M₀ * h₀) ^ 2 * Γ
  exact abs_le.mpr ⟨by linarith [hs.2, hd.1], by linarith [hs.1, hd.2]⟩

end Approximation

namespace TrigPoly2

open Approximation

variable {Mβ Mθ : ℕ}

/-- **The second derivative in `β` from second differences on the quarter period.** Let `p` be
a real table of degree `(Mβ, Mθ)` with a parity about `0` and about `π/2` in each variable, and
let the centred second differences in `β`, with the step `hβ = π/(2Nβ)`, of the sections at
`θ = j hθ`, `hθ = π/(2Nθ)`, be at most `S` in absolute value at the nodes `i hβ`, `i ≤ Nβ`,
`j ≤ Nθ`. If `ρ = (5/24) (Mβ hβ)² + (Mθ hθ)² / 8 < 1`, then `|dβ (dβ p)| ≤ S / (1 - ρ)` at
every point. The quarter period carries every absolute value of `dβ (dβ p)` by the reflections,
and the closure at order two applies. -/
theorem abs_eval_dβ_dβ_le_div_of_quadrant_differences (p : TrigPoly2 Mβ Mθ ℝ)
    {e₀ e₁ e₂ e₃ : Bool} (hβ0 : p.ParityAtβ 0 e₀) (hβπ : p.ParityAtβ (π / 2) e₁)
    (hθ0 : p.ParityAtθ 0 e₂) (hθπ : p.ParityAtθ (π / 2) e₃)
    {Nβ Nθ : ℕ} (hNβ : 0 < Nβ) (hNθ : 0 < Nθ) {S : ℝ}
    (hS : ∀ i ≤ Nβ, ∀ j ≤ Nθ, |centralDiff (π / 2 / Nβ) 2
      (fun z ↦ p.eval z (j * (π / 2 / Nθ))) (i * (π / 2 / Nβ))| ≤ S)
    (hden : 5 / 24 * (Mβ * (π / 2 / Nβ)) ^ 2 + (Mθ * (π / 2 / Nθ)) ^ 2 / 8 < 1) (β θ : ℝ) :
    |(dβ (dβ p)).eval β θ| ≤
      S / (1 - (5 / 24 * (Mβ * (π / 2 / Nβ)) ^ 2 + (Mθ * (π / 2 / Nθ)) ^ 2 / 8)) := by
  have hNβ' : (0 : ℝ) < Nβ := Nat.cast_pos.mpr hNβ
  have hNθ' : (0 : ℝ) < Nθ := Nat.cast_pos.mpr hNθ
  have eβ : (0 : ℝ) + Nβ * (π / 2 / Nβ) = π / 2 := by
    rw [zero_add, mul_div_cancel₀ _ hNβ'.ne']
  have eθ : (0 : ℝ) + Nθ * (π / 2 / Nθ) = π / 2 := by
    rw [zero_add, mul_div_cancel₀ _ hNθ'.ne']
  have e5 : (((2 : ℕ) : ℝ) + 3) / 24 = 5 / 24 := by norm_num
  have key := abs_iteratedDeriv_le_of_centralDiff_of_mem_trigSums (f := p.eval) (m := 2)
    (M₀ := Mβ) (M₁ := Mθ) (h₀ := π / 2 / Nβ) (h₁ := π / 2 / Nθ) (S := S) (Nat.cast_nonneg Mβ)
    (Nat.cast_nonneg Mθ) (div_pos pi_div_two_pos hNβ') p.eval_mem_trigSums_β
    (fun x ↦ by
      have e : (fun y ↦ iteratedDeriv 2 (fun z ↦ p.eval z y) x) = (dβ (dβ p)).eval x :=
        funext fun y ↦ iteratedDeriv_two_eval_β p x y
      rw [e]
      exact (dβ (dβ p)).eval_mem_trigSums_θ x)
    ⟨p.l1Norm, p.abs_eval_le_l1Norm⟩
    (fun x y ↦ by
      obtain ⟨x', hx', y', hy', h⟩ := exists_quadrant_abs_eval_eq
        ((hβ0.dβ rfl).dβ (Bool.not_not e₀).symm) ((hβπ.dβ rfl).dβ (Bool.not_not e₁).symm)
        hθ0.dβ.dβ hθπ.dβ.dβ x y
      obtain ⟨i, hi, hxi⟩ := exists_uniform_cell (x₀ := 0) (h := π / 2 / Nβ) (x := x') hNβ
        (div_pos pi_div_two_pos hNβ') (by rwa [eβ])
      obtain ⟨j, hj, hyj⟩ := exists_uniform_cell (x₀ := 0) (h := π / 2 / Nθ) (x := y') hNθ
        (div_pos pi_div_two_pos hNθ') (by rwa [eθ])
      refine ⟨i * (π / 2 / Nβ), j * (π / 2 / Nθ), x', y', ⟨by linarith [hxi.1], by
        linarith [hxi.2]⟩, ⟨by linarith [hyj.1], by linarith [hyj.2]⟩, ?_, fun u hu v hv ↦ ?_⟩
      · rw [iteratedDeriv_two_eval_β, iteratedDeriv_two_eval_β]
        exact h.le
      · have hv' : ∃ j' ≤ Nθ, v = j' * (π / 2 / Nθ) := by
          rcases hv with rfl | rfl
          · exact ⟨j, hj.le, rfl⟩
          · exact ⟨j + 1, hj, by push_cast; ring⟩
        have hu' : ∃ i' ≤ Nβ, u = i' * (π / 2 / Nβ) := by
          rcases hu with rfl | rfl
          · exact ⟨i, hi.le, rfl⟩
          · exact ⟨i + 1, hi, by push_cast; ring⟩
        obtain ⟨j', hj', rfl⟩ := hv'
        obtain ⟨i', hi', rfl⟩ := hu'
        exact hS i' hi' j' hj')
    (by rwa [e5]) β θ
  rwa [iteratedDeriv_two_eval_β, e5] at key

/-- **The second derivative in `θ` from second differences on the quarter period.** Let `p` be
a real table of degree `(Mβ, Mθ)` with a parity about `0` and about `π/2` in each variable, and
let the centred second differences in `θ`, with the step `hθ = π/(2Nθ)`, of the sections at
`β = i hβ`, `hβ = π/(2Nβ)`, be at most `S` in absolute value at the nodes `j hθ`, `i ≤ Nβ`,
`j ≤ Nθ`. If `ρ = (5/24) (Mθ hθ)² + (Mβ hβ)² / 8 < 1`, then `|dθ (dθ p)| ≤ S / (1 - ρ)` at
every point. The quarter period carries every absolute value of `dθ (dθ p)` by the reflections,
and the closure at order two applies. -/
theorem abs_eval_dθ_dθ_le_div_of_quadrant_differences (p : TrigPoly2 Mβ Mθ ℝ)
    {e₀ e₁ e₂ e₃ : Bool} (hβ0 : p.ParityAtβ 0 e₀) (hβπ : p.ParityAtβ (π / 2) e₁)
    (hθ0 : p.ParityAtθ 0 e₂) (hθπ : p.ParityAtθ (π / 2) e₃)
    {Nβ Nθ : ℕ} (hNβ : 0 < Nβ) (hNθ : 0 < Nθ) {S : ℝ}
    (hS : ∀ i ≤ Nβ, ∀ j ≤ Nθ, |centralDiff (π / 2 / Nθ) 2
      (p.eval (i * (π / 2 / Nβ))) (j * (π / 2 / Nθ))| ≤ S)
    (hden : 5 / 24 * (Mθ * (π / 2 / Nθ)) ^ 2 + (Mβ * (π / 2 / Nβ)) ^ 2 / 8 < 1) (β θ : ℝ) :
    |(dθ (dθ p)).eval β θ| ≤
      S / (1 - (5 / 24 * (Mθ * (π / 2 / Nθ)) ^ 2 + (Mβ * (π / 2 / Nβ)) ^ 2 / 8)) := by
  have hNβ' : (0 : ℝ) < Nβ := Nat.cast_pos.mpr hNβ
  have hNθ' : (0 : ℝ) < Nθ := Nat.cast_pos.mpr hNθ
  have eβ : (0 : ℝ) + Nβ * (π / 2 / Nβ) = π / 2 := by
    rw [zero_add, mul_div_cancel₀ _ hNβ'.ne']
  have eθ : (0 : ℝ) + Nθ * (π / 2 / Nθ) = π / 2 := by
    rw [zero_add, mul_div_cancel₀ _ hNθ'.ne']
  have e5 : (((2 : ℕ) : ℝ) + 3) / 24 = 5 / 24 := by norm_num
  have key := abs_iteratedDeriv_le_of_centralDiff_of_mem_trigSums (f := fun x y ↦ p.eval y x)
    (m := 2) (M₀ := Mθ) (M₁ := Mβ) (h₀ := π / 2 / Nθ) (h₁ := π / 2 / Nβ) (S := S)
    (Nat.cast_nonneg Mθ) (Nat.cast_nonneg Mβ) (div_pos pi_div_two_pos hNθ') p.eval_mem_trigSums_θ
    (fun x ↦ by
      have e : (fun y ↦ iteratedDeriv 2 (fun z ↦ p.eval y z) x) = fun y ↦ (dθ (dθ p)).eval y x :=
        funext fun y ↦ iteratedDeriv_two_eval_θ p y x
      rw [e]
      exact (dθ (dθ p)).eval_mem_trigSums_β x)
    ⟨p.l1Norm, fun x y ↦ p.abs_eval_le_l1Norm y x⟩
    (fun x y ↦ by
      obtain ⟨y', hy', x', hx', h⟩ := exists_quadrant_abs_eval_eq hβ0.dθ.dθ hβπ.dθ.dθ
        ((hθ0.dθ rfl).dθ (Bool.not_not e₂).symm) ((hθπ.dθ rfl).dθ (Bool.not_not e₃).symm) y x
      obtain ⟨i, hi, hyi⟩ := exists_uniform_cell (x₀ := 0) (h := π / 2 / Nβ) (x := y') hNβ
        (div_pos pi_div_two_pos hNβ') (by rwa [eβ])
      obtain ⟨j, hj, hxj⟩ := exists_uniform_cell (x₀ := 0) (h := π / 2 / Nθ) (x := x') hNθ
        (div_pos pi_div_two_pos hNθ') (by rwa [eθ])
      refine ⟨j * (π / 2 / Nθ), i * (π / 2 / Nβ), x', y', ⟨by linarith [hxj.1], by
        linarith [hxj.2]⟩, ⟨by linarith [hyi.1], by linarith [hyi.2]⟩, ?_, fun u hu v hv ↦ ?_⟩
      · rw [iteratedDeriv_two_eval_θ, iteratedDeriv_two_eval_θ]
        exact h.le
      · have hv' : ∃ i' ≤ Nβ, v = i' * (π / 2 / Nβ) := by
          rcases hv with rfl | rfl
          · exact ⟨i, hi.le, rfl⟩
          · exact ⟨i + 1, hi, by push_cast; ring⟩
        have hu' : ∃ j' ≤ Nθ, u = j' * (π / 2 / Nθ) := by
          rcases hu with rfl | rfl
          · exact ⟨j, hj.le, rfl⟩
          · exact ⟨j + 1, hj, by push_cast; ring⟩
        obtain ⟨i', hi', rfl⟩ := hv'
        obtain ⟨j', hj', rfl⟩ := hu'
        exact hS i' hi' j' hj')
    (by rwa [e5]) θ β
  rwa [iteratedDeriv_two_eval_θ, e5] at key

/-! ### On one cell, for a known bound on the plane -/

/-- **The second derivative in `β` on a cell from second differences at its corners.** Let `p`
be a real table of degree `(Mβ, Mθ)` with `|dβ (dβ p)| ≤ Γ` on the plane. If the centred second
differences in `β` with the step `hβ`, at the four corners of the cell
`[a, a + hβ] × [c, c + hθ]`, are at most `S` in absolute value, then on the cell
`|dβ (dβ p)| ≤ S + ((5/24) (Mβ hβ)² + (Mθ hθ)² / 8) Γ`. No parity is needed, and a fine step
makes the second term small where the bound `Γ` of the whole plane is large. -/
theorem abs_eval_dβ_dβ_le_add_of_cell_differences (p : TrigPoly2 Mβ Mθ ℝ) {a c hβ hθ S Γ : ℝ}
    (hhβ : 0 < hβ) (hΓ : ∀ β θ, |(dβ (dβ p)).eval β θ| ≤ Γ)
    (hS : ∀ u ∈ ({a, a + hβ} : Set ℝ), ∀ v ∈ ({c, c + hθ} : Set ℝ),
      |centralDiff hβ 2 (fun z ↦ p.eval z v) u| ≤ S)
    {β θ : ℝ} (hβ' : β ∈ Icc a (a + hβ)) (hθ' : θ ∈ Icc c (c + hθ)) :
    |(dβ (dβ p)).eval β θ| ≤ S + (5 / 24 * (Mβ * hβ) ^ 2 + (Mθ * hθ) ^ 2 / 8) * Γ := by
  have e5 : (((2 : ℕ) : ℝ) + 3) / 24 = 5 / 24 := by norm_num
  have key := abs_iteratedDeriv_le_of_centralDiff_of_bound_of_mem_trigSums (f := p.eval) (m := 2)
    (M₀ := Mβ) (M₁ := Mθ) (Nat.cast_nonneg Mβ) (Nat.cast_nonneg Mθ) hhβ p.eval_mem_trigSums_β
    (fun x ↦ by
      have e : (fun y ↦ iteratedDeriv 2 (fun z ↦ p.eval z y) x) = (dβ (dβ p)).eval x :=
        funext fun y ↦ iteratedDeriv_two_eval_β p x y
      rw [e]
      exact (dβ (dβ p)).eval_mem_trigSums_θ x)
    (fun x y ↦ by rw [iteratedDeriv_two_eval_β]; exact hΓ x y) hS hβ' hθ'
  rwa [iteratedDeriv_two_eval_β, e5] at key

/-- **The second derivative in `θ` on a cell from second differences at its corners.** Let `p`
be a real table of degree `(Mβ, Mθ)` with `|dθ (dθ p)| ≤ Γ` on the plane. If the centred second
differences in `θ` with the step `hθ`, at the four corners of the cell
`[a, a + hβ] × [c, c + hθ]`, are at most `S` in absolute value, then on the cell
`|dθ (dθ p)| ≤ S + ((5/24) (Mθ hθ)² + (Mβ hβ)² / 8) Γ`. -/
theorem abs_eval_dθ_dθ_le_add_of_cell_differences (p : TrigPoly2 Mβ Mθ ℝ) {a c hβ hθ S Γ : ℝ}
    (hhθ : 0 < hθ) (hΓ : ∀ β θ, |(dθ (dθ p)).eval β θ| ≤ Γ)
    (hS : ∀ u ∈ ({a, a + hβ} : Set ℝ), ∀ v ∈ ({c, c + hθ} : Set ℝ),
      |centralDiff hθ 2 (p.eval u) v| ≤ S)
    {β θ : ℝ} (hβ' : β ∈ Icc a (a + hβ)) (hθ' : θ ∈ Icc c (c + hθ)) :
    |(dθ (dθ p)).eval β θ| ≤ S + (5 / 24 * (Mθ * hθ) ^ 2 + (Mβ * hβ) ^ 2 / 8) * Γ := by
  have e5 : (((2 : ℕ) : ℝ) + 3) / 24 = 5 / 24 := by norm_num
  have key := abs_iteratedDeriv_le_of_centralDiff_of_bound_of_mem_trigSums
    (f := fun x y ↦ p.eval y x) (m := 2) (M₀ := Mθ) (M₁ := Mβ) (Nat.cast_nonneg Mθ)
    (Nat.cast_nonneg Mβ) hhθ p.eval_mem_trigSums_θ
    (fun x ↦ by
      have e : (fun y ↦ iteratedDeriv 2 (fun z ↦ p.eval y z) x) = fun y ↦ (dθ (dθ p)).eval y x :=
        funext fun y ↦ iteratedDeriv_two_eval_θ p y x
      rw [e]
      exact (dθ (dθ p)).eval_mem_trigSums_β x)
    (fun x y ↦ by rw [iteratedDeriv_two_eval_θ]; exact hΓ y x)
    (fun u hu v hv ↦ hS v hv u hu) hθ' hβ'
  rwa [iteratedDeriv_two_eval_θ, e5] at key

end TrigPoly2

end PDE.Analysis
