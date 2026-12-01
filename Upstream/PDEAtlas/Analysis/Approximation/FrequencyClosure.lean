/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.Approximation.FiniteDifference
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.Bernstein

/-!
# Closing a sampled bound with Bernstein's inequality

## Motivation

The interpolation bound `sup |g| ≤ max |samples| + (h² / 8) sup |g''|` needs a bound of `g''`.
For a trigonometric sum, can the samples alone bound `sup |g|`?

## The idea

Bernstein's inequality bounds the second derivative by the function: `|g''| ≤ M² sup |g|` for a
trigonometric sum `g` with frequencies at most `M`. Put this into the interpolation bound. Every
bound `G` of `|g|` then gives the new bound `S + a G`, with `S` the largest sample and
`a = (M h)² / 8`. The supremum of `|g|` is itself such a `G`, so `sup |g| ≤ S + a sup |g|`, and
for `a < 1` this is `sup |g| ≤ S / (1 - a)`.

The same step works for a derivative `g = ∂_x^m f` read off centred differences of order `m`
(module `FiniteDifference`), with `a₀ = (m + 3) h₀² / 24` in the direction of the difference and
`a₁ = h₁² / 8` across it. In each direction the correction is either an explicit bound `B_j`,
which stays in the numerator, or a frequency `M_j`, which moves to the denominator:
`sup |g| ≤ (S + a₀ B₀ + a₁ B₁) / (1 - a₀ M₀² - a₁ M₁²)`.

Bernstein's inequality compares suprema over the whole line. The samples cover a bounded
rectangle. So every theorem here asks that each value `|g|` on the plane is at most a value on
a sampled cell. For a full period this is periodicity, and for a quarter period it is the
reflection lemmas of the module `Reflection`.

## Main results

* `abs_le_div_one_sub_of_forall_bound` (all functions on a set, all `a < 1`): if every bound
  `G` of `|g|` can be replaced by `S + a G`, then `|g| ≤ S / (1 - a)`.
  `abs_le_div_of_forall_bound_slots` is the form with two directions.
* `abs_le_of_corners_of_bound_of_mem_trigSums` (all functions of two variables whose sections
  are trigonometric sums, all cells): `|g| ≤ B + ((M₀ h₀)² + (M₁ h₁)²) / 8 · G` on a cell with
  corner values at most `B`, when `|g| ≤ G` on the plane. This is the local form.
* `abs_le_of_vertices_of_mem_trigSums` (all functions of two variables whose sections are
  trigonometric sums): the bound (7.2) of Hou, Wang and Yang,
  `|f| ≤ S / (1 - ((M_β h_β)² + (M_θ h_θ)²) / 8)`, from cells with vertex values at most `S`.
  `abs_le_of_grid_of_mem_trigSums` is the same on a uniform grid.
* `abs_iteratedDeriv_le_of_centralDiff_of_mem_trigSums` (all orders `m`):
  `|∂_x^m f| ≤ S / (1 - ((m + 3) / 24) (M₀ h₀)² - (M₁ h₁)² / 8)` from centred differences.
  `abs_iteratedDeriv_le_of_centralDiff_of_mem_trigSums₁` is the case of one variable.
* `abs_le_of_centralDiff_of_transverse_mem_trigSums` (all orders `m`): an explicit bound `B₀`
  in the direction of the difference and a frequency `M₁` across it,
  `|∂_x^m f| ≤ (S + ((m + 3) / 24) h₀² B₀) / (1 - (M₁ h₁)² / 8)`.

## Relations

The first part of the module holds facts about `trigSums` that belong next to Bernstein's
inequality `norm_iteratedDeriv_le_of_mem_trigSums`: iterated derivatives stay in `trigSums`
(`iteratedDeriv_mem_trigSums`), and the second derivative form
`abs_deriv_deriv_le_of_mem_trigSums`.

`abs_le_of_corners_of_mem_trigSums` is the common source of (7.2) and of its extension to order
`m`. It is the cell estimate (7.1) in the form `abs_le_of_abs_corner_le`, Bernstein's
inequality in both variables, and the closure step. (7.2) is the case where the corner values
are the samples. The order `m` case bounds the corner values by `abs_centralDiff_sub_le`.
The estimate with an explicit bound uses `abs_le_of_centralDiff_cell₂`.

The four theorems are the cases of the routine `estimate_Wk∞_norm` of the code of Hou, Wang and
Yang for arXiv:2509.25116v3 (`src/Matrix_Func.jl`, commit `1e20aa4`): `["freq", M]` in both
slots at order zero is (7.2) (`norm_lst` in mode `"LInf"`), `["freq", M]` in the first slot
alone is the case of one variable (`int_θ_bound`), and `["Wk∞", B]` with `["freq", M]` is the
recursive mode of `Linf_to_paras`. The paper prints (7.2) only (Section 7.3, p. 67).

## What stays open

The hypothesis that `f` is bounded on the plane is asked, not proved from the sections. For a
finite double sum it holds with the sum of the absolute values of the coefficients. The cases
with a frequency in the direction of the difference and an explicit bound across it, and with
no correction in one direction, are not stated. They follow from
`abs_le_div_of_forall_bound_slots` and `abs_le_of_centralDiff_cell₂` in the same way.
-/

@[expose] public section

namespace PDE.Analysis

/-! ### Trigonometric sums: facts next to Bernstein's inequality

These statements use only the interface of the module `Bernstein` and belong there. -/

section TrigSums

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : ℝ} {T : ℝ → E}

/-- A trigonometric sum has the chain of its iterated derivatives: `iteratedDeriv (k + 1) T` is
the derivative of `iteratedDeriv k T` at every point. -/
theorem hasDerivAt_iteratedDeriv_of_mem_trigSums (hT : T ∈ trigSums σ E) (k : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv k T) (iteratedDeriv (k + 1) T x) x := by
  rw [iteratedDeriv_succ]
  exact (differentiable_of_mem_trigSums (iteratedDeriv_mem_trigSums hT k) x).hasDerivAt

/-- **Bernstein's inequality for the second derivative**: `|T''| ≤ σ² C` for a real
trigonometric sum `T` with frequencies at most `σ` and `|T| ≤ C` on the line. -/
theorem abs_deriv_deriv_le_of_mem_trigSums {σ C : ℝ} {T : ℝ → ℝ} (hσ : 0 ≤ σ)
    (hT : T ∈ trigSums σ ℝ) (hC : ∀ y, |T y| ≤ C) (x : ℝ) : |deriv (deriv T) x| ≤ σ ^ 2 * C := by
  have h := norm_iteratedDeriv_le_of_mem_trigSums hσ hT
    (fun y ↦ (Real.norm_eq_abs _).trans_le (hC y)) 2 x
  rwa [iteratedDeriv_succ, iteratedDeriv_one, Real.norm_eq_abs] at h

/-- Bernstein's inequality two orders up: `|T⁽ᵐ⁺²⁾| ≤ σ² G` when `|T⁽ᵐ⁾| ≤ G` on the line. -/
theorem abs_iteratedDeriv_add_two_le_of_mem_trigSums {σ G : ℝ} {T : ℝ → ℝ} (hσ : 0 ≤ σ)
    (hT : T ∈ trigSums σ ℝ) (m : ℕ) (hG : ∀ y, |iteratedDeriv m T y| ≤ G) (x : ℝ) :
    |iteratedDeriv (m + 2) T x| ≤ σ ^ 2 * G := by
  have h := abs_deriv_deriv_le_of_mem_trigSums hσ (iteratedDeriv_mem_trigSums hT m) hG x
  rwa [show m + 2 = m + 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ]

end TrigSums

end PDE.Analysis

namespace PDE.Analysis.Approximation

open Set

/-! ### The closure step -/

/-- If `G ≤ S + a G` and `a < 1`, then `G ≤ S / (1 - a)`. -/
theorem le_div_one_sub_of_le_add_mul {G S a : ℝ} (ha : a < 1) (h : G ≤ S + a * G) :
    G ≤ S / (1 - a) := by
  rw [le_div_iff₀ (sub_pos.mpr ha)]
  linarith

/-- **The closure step.** Let `|g|` be bounded on a set `D`. Suppose that every bound `G` of
`|g|` on `D` can be replaced by `S + a G`, with `a < 1`. Then `|g| ≤ S / (1 - a)` on `D`.

This is how a sampled maximum `S` becomes a bound of a trigonometric sum: the step from `G` to
`S + a G` is an interpolation estimate whose derivative bounds come from Bernstein's
inequality with `G`. The proof applies the hypothesis to the supremum of `|g|` on `D`. -/
theorem abs_le_div_one_sub_of_forall_bound {X : Type*} {D : Set X} {g : X → ℝ} {S a : ℝ}
    (ha : a < 1) (hbdd : ∃ C, ∀ x ∈ D, |g x| ≤ C)
    (hstep : ∀ G, (∀ x ∈ D, |g x| ≤ G) → ∀ x ∈ D, |g x| ≤ S + a * G) :
    ∀ x ∈ D, |g x| ≤ S / (1 - a) := by
  intro x hx
  obtain ⟨C, hC⟩ := hbdd
  have : Nonempty D := ⟨⟨x, hx⟩⟩
  have hbd : BddAbove (Set.range fun p : D ↦ |g p|) :=
    ⟨C, by rintro _ ⟨p, rfl⟩; exact hC p p.2⟩
  -- the supremum bounds `|g|` on `D`, so it can be replaced by `S + a` times itself
  have hle : ∀ y ∈ D, |g y| ≤ ⨆ p : D, |g p| := fun y hy ↦ le_ciSup hbd ⟨y, hy⟩
  have hG : (⨆ p : D, |g p|) ≤ S + a * ⨆ p : D, |g p| :=
    ciSup_le fun p ↦ hstep _ hle p p.2
  exact (hle x hx).trans (le_div_one_sub_of_le_add_mul ha hG)

/-- **The closure step with two directions.** Suppose that every bound `G` of `|g|` on `D` can
be replaced by `S + a₀ (B₀ + M₀² G) + a₁ (B₁ + M₁² G)`, and that `a₀ M₀² + a₁ M₁² < 1`. Then on
`D`
`|g| ≤ (S + a₀ B₀ + a₁ B₁) / (1 - a₀ M₀² - a₁ M₁²)`.

This is the value that `estimate_Wk∞_norm` returns: an explicit correction is `M_j = 0`, a
frequency correction is `B_j = 0`, and a direction without correction is `a_j = 0`. The code
checks that the denominator is positive. -/
theorem abs_le_div_of_forall_bound_slots {X : Type*} {D : Set X} {g : X → ℝ}
    {S a₀ a₁ B₀ B₁ M₀ M₁ : ℝ} (hden : a₀ * M₀ ^ 2 + a₁ * M₁ ^ 2 < 1)
    (hbdd : ∃ C, ∀ x ∈ D, |g x| ≤ C)
    (hstep : ∀ G, (∀ x ∈ D, |g x| ≤ G) →
      ∀ x ∈ D, |g x| ≤ S + a₀ * (B₀ + M₀ ^ 2 * G) + a₁ * (B₁ + M₁ ^ 2 * G)) :
    ∀ x ∈ D, |g x| ≤ (S + a₀ * B₀ + a₁ * B₁) / (1 - a₀ * M₀ ^ 2 - a₁ * M₁ ^ 2) := by
  have key := abs_le_div_one_sub_of_forall_bound (S := S + a₀ * B₀ + a₁ * B₁) hden hbdd
    (fun G hG x hx ↦ (hstep G hG x hx).trans_eq (by ring))
  intro x hx
  have h := key x hx
  rwa [show 1 - (a₀ * M₀ ^ 2 + a₁ * M₁ ^ 2) = 1 - a₀ * M₀ ^ 2 - a₁ * M₁ ^ 2 by ring] at h

/-! ### Both directions closed by frequencies -/

/-- **A cell with bounded corners, for a known bound of the function.** Let the sections of `g`
in the first variable be trigonometric sums with frequencies at most `M₀`, and those in the
second variable with frequencies at most `M₁`, and let `|g| ≤ G` on the plane. If the four corner
values of a cell `[a, a + h₀] × [c, c + h₁]` are at most `B` in absolute value, then on the cell
`|g| ≤ B + ((M₀ h₀)² + (M₁ h₁)²) / 8 · G`.

This is the cell estimate (7.1) of Hou, Wang and Yang in the form `abs_le_of_abs_corner_le`,
with Bernstein's inequality for the two second derivatives. It is local: only the bound `G` is
global. -/
theorem abs_le_of_corners_of_bound_of_mem_trigSums {g : ℝ → ℝ → ℝ} {M₀ M₁ a c h₀ h₁ B G x y : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hg₀ : ∀ y, (fun x ↦ g x y) ∈ trigSums M₀ ℝ) (hg₁ : ∀ x, g x ∈ trigSums M₁ ℝ)
    (hG : ∀ x y, |g x y| ≤ G)
    (hcorner : ∀ u ∈ ({a, a + h₀} : Set ℝ), ∀ v ∈ ({c, c + h₁} : Set ℝ), |g u v| ≤ B)
    (hx : x ∈ Icc a (a + h₀)) (hy : y ∈ Icc c (c + h₁)) :
    |g x y| ≤ B + ((M₀ * h₀) ^ 2 + (M₁ * h₁) ^ 2) / 8 * G := by
  have hcell := abs_le_of_abs_corner_le (f := g)
    (fx := fun u v ↦ deriv (fun z ↦ g z v) u) (fxx := fun u v ↦ deriv (deriv fun z ↦ g z v) u)
    (fy := fun u v ↦ deriv (g u) v) (fyy := fun u v ↦ deriv (deriv (g u)) v)
    (a := a) (b := a + h₀) (c := c) (d := c + h₁) (Mx := M₀ ^ 2 * G) (My := M₁ ^ 2 * G)
    (B := B)
    (fun v _ ↦ (differentiable_of_mem_trigSums (hg₀ v)).continuous.continuousOn)
    (fun v _ u _ ↦ (differentiable_of_mem_trigSums (hg₀ v) u).hasDerivAt)
    (fun v _ u _ ↦ (differentiable_of_mem_trigSums (deriv_mem_trigSums (hg₀ v)) u).hasDerivAt)
    (fun v _ u _ ↦ abs_deriv_deriv_le_of_mem_trigSums hM₀ (hg₀ v) (fun z ↦ hG z v) u)
    (fun u _ ↦ (differentiable_of_mem_trigSums (hg₁ u)).continuous.continuousOn)
    (fun u _ v _ ↦ (differentiable_of_mem_trigSums (hg₁ u) v).hasDerivAt)
    (fun u _ v _ ↦ (differentiable_of_mem_trigSums (deriv_mem_trigSums (hg₁ u)) v).hasDerivAt)
    (fun u _ v _ ↦ abs_deriv_deriv_le_of_mem_trigSums hM₁ (hg₁ u) (fun w ↦ hG u w) v)
    (hcorner a (by simp) c (by simp)) (hcorner a (by simp) (c + h₁) (by simp))
    (hcorner (a + h₀) (by simp) c (by simp)) (hcorner (a + h₀) (by simp) (c + h₁) (by simp))
    hx hy
  exact hcell.trans_eq (by ring)

/-- **Cells with bounded corners.** Let the sections of `g` in the first variable be
trigonometric sums with frequencies at most `M₀`, and those in the second variable with
frequencies at most `M₁`, and let `g` be bounded. Suppose that for every bound `G` of `|g|` on
the plane, every value `|g x y|` is at most a value `|g x' y'|` at a point of a cell
`[a, a + h₀] × [c, c + h₁]` whose four corner values are at most `S + e G`. If
`e + ((M₀ h₀)² + (M₁ h₁)²) / 8 < 1`, then on the plane
`|g| ≤ S / (1 - (e + ((M₀ h₀)² + (M₁ h₁)²) / 8))`.

With `e = 0` this is (7.2) of Hou, Wang and Yang. With corner values read off finite differences
it is the closure of the code at order `m`.

On the cell, `|g| ≤ S + e G + (M₀² G h₀² + M₁² G h₁²) / 8` by the cell estimate with
Bernstein's inequality, `abs_le_of_corners_of_bound_of_mem_trigSums`. The closure step
`abs_le_div_one_sub_of_forall_bound` on the plane finishes. -/
theorem abs_le_of_corners_of_mem_trigSums {g : ℝ → ℝ → ℝ} {M₀ M₁ h₀ h₁ S e : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hg₀ : ∀ y, (fun x ↦ g x y) ∈ trigSums M₀ ℝ) (hg₁ : ∀ x, g x ∈ trigSums M₁ ℝ)
    (hbdd : ∃ C, ∀ x y, |g x y| ≤ C)
    (hcover : ∀ G, (∀ x y, |g x y| ≤ G) → ∀ x y, ∃ a c x' y',
      x' ∈ Icc a (a + h₀) ∧ y' ∈ Icc c (c + h₁) ∧ |g x y| ≤ |g x' y'| ∧
      ∀ u ∈ ({a, a + h₀} : Set ℝ), ∀ v ∈ ({c, c + h₁} : Set ℝ), |g u v| ≤ S + e * G)
    (hden : e + ((M₀ * h₀) ^ 2 + (M₁ * h₁) ^ 2) / 8 < 1) (x y : ℝ) :
    |g x y| ≤ S / (1 - (e + ((M₀ * h₀) ^ 2 + (M₁ * h₁) ^ 2) / 8)) := by
  obtain ⟨C, hC⟩ := hbdd
  refine abs_le_div_one_sub_of_forall_bound (D := Set.univ) (g := fun p : ℝ × ℝ ↦ g p.1 p.2)
    hden ⟨C, fun p _ ↦ hC p.1 p.2⟩ (fun G hG p _ ↦ ?_) (x, y) (Set.mem_univ _)
  have hG' : ∀ u v, |g u v| ≤ G := fun u v ↦ hG (u, v) (Set.mem_univ _)
  obtain ⟨a, c, x', y', hx', hy', hle, hcorner⟩ := hcover G hG' p.1 p.2
  -- the cell estimate (7.1), with Bernstein's inequality for the two second derivatives
  have hcell := abs_le_of_corners_of_bound_of_mem_trigSums hM₀ hM₁ hg₀ hg₁ hG' hcorner hx' hy'
  exact (hle.trans hcell).trans_eq (by ring)

/-- **The bound (7.2) of Hou, Wang and Yang, from cells.** Let the sections of `f` in `β` be
trigonometric sums with frequencies at most `M_β`, and those in `θ` with frequencies at most
`M_θ`, and let `f` be bounded. Suppose every value `|f β θ|` is at most a value `|f β' θ'|` at a
point of a cell `[a, a + h_β] × [c, c + h_θ]` whose four vertex values are at most `S`. If
`((M_β h_β)² + (M_θ h_θ)²) / 8 < 1`, then on the plane
`|f| ≤ S / (1 - ((M_β h_β)² + (M_θ h_θ)²) / 8)`.

The cells need not form a grid. The condition on the values is what the paper calls "a full
period or a symmetry-reduced domain with the same absolute supremum" (p. 67). It is
`abs_le_of_corners_of_mem_trigSums` with `e = 0`. -/
theorem abs_le_of_vertices_of_mem_trigSums {f : ℝ → ℝ → ℝ} {Mβ Mθ hβ hθ S : ℝ}
    (hMβ : 0 ≤ Mβ) (hMθ : 0 ≤ Mθ)
    (hfβ : ∀ θ, (fun β ↦ f β θ) ∈ trigSums Mβ ℝ) (hfθ : ∀ β, f β ∈ trigSums Mθ ℝ)
    (hbdd : ∃ C, ∀ β θ, |f β θ| ≤ C)
    (hcover : ∀ β θ, ∃ a c β' θ', β' ∈ Icc a (a + hβ) ∧ θ' ∈ Icc c (c + hθ) ∧
      |f β θ| ≤ |f β' θ'| ∧
      ∀ u ∈ ({a, a + hβ} : Set ℝ), ∀ v ∈ ({c, c + hθ} : Set ℝ), |f u v| ≤ S)
    (hden : ((Mβ * hβ) ^ 2 + (Mθ * hθ) ^ 2) / 8 < 1) (β θ : ℝ) :
    |f β θ| ≤ S / (1 - ((Mβ * hβ) ^ 2 + (Mθ * hθ) ^ 2) / 8) := by
  have key := abs_le_of_corners_of_mem_trigSums (e := 0) (S := S) (h₀ := hβ) (h₁ := hθ) hMβ hMθ
    hfβ hfθ hbdd
    (fun G _ β θ ↦ by
      obtain ⟨a, c, β', θ', hβ', hθ', hle, hS⟩ := hcover β θ
      exact ⟨a, c, β', θ', hβ', hθ', hle, fun u hu v hv ↦ by
        rw [zero_mul, add_zero]
        exact hS u hu v hv⟩)
    (by rw [zero_add]; exact hden) β θ
  rwa [zero_add] at key

/-- **The bound (7.2) of Hou, Wang and Yang on a uniform grid.** Let the sections of `f` be
trigonometric sums with frequencies at most `M_β` and `M_θ`, let `f` be bounded, and let the
rectangle `[β₀, β₀ + N_β h_β] × [θ₀, θ₀ + N_θ h_θ]` carry every absolute value of `f`: each
`|f β θ|` is at most `|f β' θ'|` for a point of the rectangle. If the values of `f` at the grid
points `(β₀ + i h_β, θ₀ + j h_θ)` are at most `S` in absolute value and
`((M_β h_β)² + (M_θ h_θ)²) / 8 < 1`, then on the plane
`|f| ≤ S / (1 - ((M_β h_β)² + (M_θ h_θ)²) / 8)`.

Every point of the rectangle lies in a cell of the grid (`exists_uniform_cell`), so this is
`abs_le_of_vertices_of_mem_trigSums`. -/
theorem abs_le_of_grid_of_mem_trigSums {f : ℝ → ℝ → ℝ} {Mβ Mθ β₀ θ₀ hβ hθ S : ℝ} {Nβ Nθ : ℕ}
    (hMβ : 0 ≤ Mβ) (hMθ : 0 ≤ Mθ) (hhβ : 0 < hβ) (hhθ : 0 < hθ) (hNβ : 0 < Nβ) (hNθ : 0 < Nθ)
    (hfβ : ∀ θ, (fun β ↦ f β θ) ∈ trigSums Mβ ℝ) (hfθ : ∀ β, f β ∈ trigSums Mθ ℝ)
    (hbdd : ∃ C, ∀ β θ, |f β θ| ≤ C)
    (hdom : ∀ β θ, ∃ β' ∈ Icc β₀ (β₀ + Nβ * hβ), ∃ θ' ∈ Icc θ₀ (θ₀ + Nθ * hθ),
      |f β θ| ≤ |f β' θ'|)
    (hS : ∀ i ≤ Nβ, ∀ j ≤ Nθ, |f (β₀ + i * hβ) (θ₀ + j * hθ)| ≤ S)
    (hden : ((Mβ * hβ) ^ 2 + (Mθ * hθ) ^ 2) / 8 < 1) (β θ : ℝ) :
    |f β θ| ≤ S / (1 - ((Mβ * hβ) ^ 2 + (Mθ * hθ) ^ 2) / 8) := by
  refine abs_le_of_vertices_of_mem_trigSums hMβ hMθ hfβ hfθ hbdd (fun β θ ↦ ?_) hden β θ
  obtain ⟨β', hβ', θ', hθ', hle⟩ := hdom β θ
  obtain ⟨i, hi, hβi⟩ := exists_uniform_cell hNβ hhβ hβ'
  obtain ⟨j, hj, hθj⟩ := exists_uniform_cell hNθ hhθ hθ'
  -- the two ends of a cell are grid points
  have hnodeβ : ∀ u ∈ ({β₀ + i * hβ, β₀ + i * hβ + hβ} : Set ℝ),
      ∃ i' ≤ Nβ, u = β₀ + i' * hβ := by
    rintro u (rfl | rfl)
    · exact ⟨i, hi.le, rfl⟩
    · exact ⟨i + 1, Nat.succ_le_of_lt hi, by push_cast; ring⟩
  have hnodeθ : ∀ v ∈ ({θ₀ + j * hθ, θ₀ + j * hθ + hθ} : Set ℝ),
      ∃ j' ≤ Nθ, v = θ₀ + j' * hθ := by
    rintro v (rfl | rfl)
    · exact ⟨j, hj.le, rfl⟩
    · exact ⟨j + 1, Nat.succ_le_of_lt hj, by push_cast; ring⟩
  refine ⟨β₀ + i * hβ, θ₀ + j * hθ, β', θ', ⟨hβi.1, by linarith [hβi.2]⟩,
    ⟨hθj.1, by linarith [hθj.2]⟩, hle, fun u hu v hv ↦ ?_⟩
  obtain ⟨i', hi', rfl⟩ := hnodeβ u hu
  obtain ⟨j', hj', rfl⟩ := hnodeθ v hv
  exact hS i' hi' j' hj'

/-- **The closure at order `m`, both directions by frequencies.** Let the sections `x ↦ f x y`
be trigonometric sums with frequencies at most `M₀`, let the sections `y ↦ ∂_x^m f(x, y)` be
trigonometric sums with frequencies at most `M₁`, and let `f` be bounded. Suppose every value
`|∂_x^m f(x, y)|` is at most a value at a point of a cell `[a, a + h₀] × [c, c + h₁]` such that
the four centred differences of order `m` in `x`, at the centres `a`, `a + h₀` on the lines
`y = c`, `y = c + h₁`, are at most `S` in absolute value. If
`((m + 3) / 24) (M₀ h₀)² + (M₁ h₁)² / 8 < 1`, then on the plane
`|∂_x^m f| ≤ S / (1 - (((m + 3) / 24) (M₀ h₀)² + (M₁ h₁)² / 8))`.

For `m = 0` the differences are the values and this is (7.2). For `m > 0` it is the value that
`estimate_Wk∞_norm` returns with a frequency in both slots (`matrix_func.md`, "Closing an
estimate with frequency bounds").

The corner values of `∂_x^m f` are within `(m h₀² / 24) M₀² G` of the differences, by
`abs_centralDiff_sub_le` and Bernstein's inequality with a bound `G` of `|∂_x^m f|`. So
`abs_le_of_corners_of_mem_trigSums` applies with `e = (m / 24) (M₀ h₀)²`. -/
theorem abs_iteratedDeriv_le_of_centralDiff_of_mem_trigSums {f : ℝ → ℝ → ℝ} {m : ℕ}
    {M₀ M₁ h₀ h₁ S : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hh₀ : 0 < h₀)
    (hf₀ : ∀ y, (fun x ↦ f x y) ∈ trigSums M₀ ℝ)
    (hf₁ : ∀ x, (fun y ↦ iteratedDeriv m (fun z ↦ f z y) x) ∈ trigSums M₁ ℝ)
    (hbdd : ∃ C, ∀ x y, |f x y| ≤ C)
    (hcover : ∀ x y, ∃ a c x' y', x' ∈ Icc a (a + h₀) ∧ y' ∈ Icc c (c + h₁) ∧
      |iteratedDeriv m (fun z ↦ f z y) x| ≤ |iteratedDeriv m (fun z ↦ f z y') x'| ∧
      ∀ u ∈ ({a, a + h₀} : Set ℝ), ∀ v ∈ ({c, c + h₁} : Set ℝ),
        |centralDiff h₀ m (fun z ↦ f z v) u| ≤ S)
    (hden : (m + 3) / 24 * (M₀ * h₀) ^ 2 + (M₁ * h₁) ^ 2 / 8 < 1) (x y : ℝ) :
    |iteratedDeriv m (fun z ↦ f z y) x| ≤
      S / (1 - ((m + 3) / 24 * (M₀ * h₀) ^ 2 + (M₁ * h₁) ^ 2 / 8)) := by
  have hE : (m : ℝ) / 24 * (M₀ * h₀) ^ 2 + ((M₀ * h₀) ^ 2 + (M₁ * h₁) ^ 2) / 8 =
      (m + 3) / 24 * (M₀ * h₀) ^ 2 + (M₁ * h₁) ^ 2 / 8 := by ring
  rw [← hE] at hden ⊢
  obtain ⟨C, hC⟩ := hbdd
  refine abs_le_of_corners_of_mem_trigSums (g := fun x y ↦ iteratedDeriv m (fun z ↦ f z y) x)
    (h₀ := h₀) (h₁ := h₁) hM₀ hM₁ (fun y ↦ iteratedDeriv_mem_trigSums (hf₀ y) m) hf₁
    ⟨M₀ ^ m * C, fun x y ↦ (Real.norm_eq_abs _).symm.trans_le
      (norm_iteratedDeriv_le_of_mem_trigSums hM₀ (hf₀ y)
        (fun z ↦ (Real.norm_eq_abs _).trans_le (hC z y)) m x)⟩
    (fun G hG x y ↦ ?_) hden x y
  obtain ⟨a, c, x', y', hx', hy', hle, hS⟩ := hcover x y
  refine ⟨a, c, x', y', hx', hy', hle, fun u hu v hv ↦ ?_⟩
  -- the corner value of the derivative is the difference up to the stencil error
  have hst := abs_centralDiff_sub_le (F := fun k ↦ iteratedDeriv k fun z ↦ f z v) (c := u)
    (B := M₀ ^ 2 * G) m hh₀
    (fun k _ w _ ↦ hasDerivAt_iteratedDeriv_of_mem_trigSums (hf₀ v) k w)
    (fun w _ ↦ abs_iteratedDeriv_add_two_le_of_mem_trigSums hM₀ (hf₀ v) m
      (fun z ↦ hG z v) w)
  simp only [iteratedDeriv_zero] at hst
  have hs := abs_le.mp hst
  have hd := abs_le.mp (hS u hu v hv)
  change |iteratedDeriv m (fun z ↦ f z v) u| ≤ S + (m : ℝ) / 24 * (M₀ * h₀) ^ 2 * G
  exact abs_le.mpr ⟨by linarith [hs.2, hd.1], by linarith [hs.1, hd.2]⟩

/-- **The closure at order `m` in one variable.** Let `T` be a bounded trigonometric sum with
frequencies at most `σ`. Suppose every value `|T⁽ᵐ⁾(x)|` is at most a value at a point of a cell
`[c, c + h]` between two stencil centres whose centred differences of order `m` are at most `S`
in absolute value. If `((m + 3) / 24) (σ h)² < 1`, then on the line
`|T⁽ᵐ⁾| ≤ S / (1 - ((m + 3) / 24) (σ h)²)`.

This is what `get_Wk∞_norm_lst` returns with `["freq", σ]` in the first slot and nothing in the
second, as `int_θ_bound` calls it with the real frequency `σ = M π / 2`. -/
theorem abs_iteratedDeriv_le_of_centralDiff_of_mem_trigSums₁ {T : ℝ → ℝ} {m : ℕ} {σ h S : ℝ}
    (hσ : 0 ≤ σ) (hh : 0 < h) (hT : T ∈ trigSums σ ℝ) (hbdd : ∃ C, ∀ x, |T x| ≤ C)
    (hcover : ∀ x, ∃ c x', x' ∈ Icc c (c + h) ∧
      |iteratedDeriv m T x| ≤ |iteratedDeriv m T x'| ∧
      |centralDiff h m T c| ≤ S ∧ |centralDiff h m T (c + h)| ≤ S)
    (hden : (m + 3) / 24 * (σ * h) ^ 2 < 1) (x : ℝ) :
    |iteratedDeriv m T x| ≤ S / (1 - (m + 3) / 24 * (σ * h) ^ 2) := by
  obtain ⟨C, hC⟩ := hbdd
  refine abs_le_div_one_sub_of_forall_bound (D := Set.univ) (g := iteratedDeriv m T) hden
    ⟨σ ^ m * C, fun y _ ↦ (Real.norm_eq_abs _).symm.trans_le
      (norm_iteratedDeriv_le_of_mem_trigSums hσ hT
        (fun z ↦ (Real.norm_eq_abs _).trans_le (hC z)) m y)⟩
    (fun G hG y _ ↦ ?_) x (Set.mem_univ x)
  obtain ⟨c, x', hx', hle, hS₀, hS₁⟩ := hcover y
  have hcell := abs_le_of_centralDiff_cell (F := fun k ↦ iteratedDeriv k T) (c := c)
    (B := σ ^ 2 * G) (S := S) (x := x') m hh
    (fun k _ z _ ↦ hasDerivAt_iteratedDeriv_of_mem_trigSums hT k z)
    (fun z _ ↦ abs_iteratedDeriv_add_two_le_of_mem_trigSums hσ hT m
      (fun w ↦ hG w (Set.mem_univ w)) z)
    (by simpa only [iteratedDeriv_zero] using hS₀)
    (by simpa only [iteratedDeriv_zero] using hS₁) hx'
  exact (hle.trans hcell).trans_eq (by ring)

/-! ### An explicit bound along the difference, a frequency across it -/

/-- **The closure at order `m`, explicit along the difference and by frequency across it.**
Let `F k` be the derivative of order `k` in the first variable of a function of two variables,
and let `J` be a set of values of the first variable. For `x` in `J` let the section
`y ↦ F m x y` be a trigonometric sum with frequencies at most `M₁`, and let `F m` be bounded on
`J × ℝ`. Suppose that for `x` in `J` every value `|F m x y|` is at most a value `|F m x y'|`
with `y'` in a cell `[y₀, y₀ + h₁]`, that `x` lies between two stencil centres `c`, `c + h₀`,
and that on the two lines `y₀`, `y₀ + h₁` the chain `F 0, ..., F (m + 2)` exists on the
stencils, with `|F (m + 2)| ≤ B₀` and with the four centred differences at most `S` in absolute
value. If `(M₁ h₁)² / 8 < 1`, then for `x` in `J` and all `y`
`|F m x y| ≤ (S + ((m + 3) / 24) h₀² B₀) / (1 - (M₁ h₁)² / 8)`.

This is the recursive mode of the code: `Linf_to_paras` puts the two seed bounds in the first
slot and the frequency of the other variable in the second (`matrix_func.md`, "Ordinary and
special parameter preparation"). The supremum is taken over `J × ℝ` only, so no frequency bound
in the first variable is used.

The step from `G` to `S + ((m + 3) / 24) h₀² B₀ + ((M₁ h₁)² / 8) G` is
`abs_le_of_centralDiff_cell₂` with Bernstein's inequality in the second variable. -/
theorem abs_le_of_centralDiff_of_transverse_mem_trigSums {F : ℕ → ℝ → ℝ → ℝ} {J : Set ℝ}
    {m : ℕ} {M₁ h₀ h₁ S B₀ : ℝ} (hM₁ : 0 ≤ M₁) (hh₀ : 0 < h₀)
    (hF₁ : ∀ x ∈ J, (fun y ↦ F m x y) ∈ trigSums M₁ ℝ)
    (hbdd : ∃ C, ∀ x ∈ J, ∀ y, |F m x y| ≤ C)
    (hcover : ∀ x ∈ J, ∀ y, ∃ c y₀ y', x ∈ Icc c (c + h₀) ∧ y' ∈ Icc y₀ (y₀ + h₁) ∧
      |F m x y| ≤ |F m x y'| ∧
      (∀ v ∈ ({y₀, y₀ + h₁} : Set ℝ), ∀ k < m + 2,
        ∀ u ∈ Icc (c - m * h₀ / 2) (c + h₀ + m * h₀ / 2),
          HasDerivAt (fun z ↦ F k z v) (F (k + 1) u v) u) ∧
      (∀ v ∈ ({y₀, y₀ + h₁} : Set ℝ), ∀ u ∈ Icc (c - m * h₀ / 2) (c + h₀ + m * h₀ / 2),
        |F (m + 2) u v| ≤ B₀) ∧
      ∀ v ∈ ({y₀, y₀ + h₁} : Set ℝ), ∀ c' ∈ ({c, c + h₀} : Set ℝ),
        |centralDiff h₀ m (fun z ↦ F 0 z v) c'| ≤ S)
    (hden : (M₁ * h₁) ^ 2 / 8 < 1) {x : ℝ} (hx : x ∈ J) (y : ℝ) :
    |F m x y| ≤ (S + (m + 3) / 24 * h₀ ^ 2 * B₀) / (1 - (M₁ * h₁) ^ 2 / 8) := by
  obtain ⟨C, hC⟩ := hbdd
  refine abs_le_div_one_sub_of_forall_bound (D := {p : ℝ × ℝ | p.1 ∈ J})
    (g := fun p ↦ F m p.1 p.2) hden ⟨C, fun p hp ↦ hC p.1 hp p.2⟩ (fun G hG p hp ↦ ?_)
    (x, y) hx
  have hG' : ∀ w, |F m p.1 w| ≤ G := fun w ↦ hG (p.1, w) hp
  obtain ⟨c, y₀, y', hxc, hy', hle, hchain, hB, hS⟩ := hcover p.1 hp p.2
  have hU := hF₁ p.1 hp
  have hcell := abs_le_of_centralDiff_cell₂ (F := F) (gy := deriv fun w ↦ F m p.1 w)
    (gyy := deriv (deriv fun w ↦ F m p.1 w)) (y₁ := y₀ + h₁) (B₁ := M₁ ^ 2 * G) (y := y') m hh₀
    hchain hB hS hxc (differentiable_of_mem_trigSums hU).continuous.continuousOn
    (fun v _ ↦ (differentiable_of_mem_trigSums hU v).hasDerivAt)
    (fun v _ ↦ (differentiable_of_mem_trigSums (deriv_mem_trigSums hU) v).hasDerivAt)
    (fun v _ ↦ abs_deriv_deriv_le_of_mem_trigSums hM₁ hU hG' v) hy'
  exact (hle.trans hcell).trans_eq (by ring)

end PDE.Analysis.Approximation
