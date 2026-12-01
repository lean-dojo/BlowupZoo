/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.Approximation.FamilyClosure
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Bernstein

/-!
# The sampled bound of Bernstein type for the Euclidean norm of several functions

## Motivation

Finitely many trigonometric sums `f_i` of two variables are sampled on a grid. Do the samples of
the Euclidean norm `(∑ f_i²)^{1/2}` bound this norm everywhere, with the same factor as for one
function?

## The idea

Put `F = (∑ f_i²)^{1/2}`. The function `F` is not a trigonometric sum, so Bernstein's inequality
does not apply to it. It applies to every combination `g_c = ∑ c_i f_i` with constant
coefficients, which is a trigonometric sum with the same frequencies. By the Cauchy-Schwarz
inequality `|g_c| ≤ |c| F` at every point, and for the coefficients `c_i = f_i(p)` the value at
`p` is `g_c(p) = F(p)²`.

Fix a point `p` of a cell of the grid and take `c = f(p)`. The four corner values of `g_c` are
at most `|c| S`, where `S` bounds `F` at the nodes, and `|g_c| ≤ |c| G` on the plane for every
bound `G` of `F`. The cell estimate with Bernstein's inequality in both variables gives
`F(p)² = g_c(p) ≤ |c| (S + ρ G)` with `ρ = ((M_β h_β)² + (M_θ h_θ)²) / 8`. Since `|c| = F(p)`,
this is `F(p) ≤ S + ρ G`. So every bound `G` of `F` can be replaced by `S + ρ G`, and the closure
step gives `F ≤ S / (1 - ρ)` for `ρ < 1`.

If each `|f_i|` is invariant under the reflections `β ↦ -β`, `β ↦ π - β`, `θ ↦ -θ` and
`θ ↦ π - θ`, then so is `F`, and the grid on the quarter period `[0, π/2]²` is enough.

This is the bound (7.2) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 67) with the Euclidean
norm of a vector in the place of the absolute value of one function. Applied to the nine
entries of a gradient it bounds the Frobenius norm directly. The authors bound each entry by
(7.2) and add the squares of the suprema, which is larger: the suprema of the entries are in
general taken at different points.

## Main results

* `abs_le_of_cell_of_mem_trigSums` (all functions of two variables whose sections are
  trigonometric sums, one cell): `|g| ≤ B + ρ G` on the cell, from the corner bound `B` and the
  bound `G` on the plane.
* `sqrt_sum_sq_le_of_cell_of_mem_trigSums` (all finite families, one cell): the same for
  `(∑ f_i²)^{1/2}`.
* `sqrt_sum_sq_le_of_vertices_of_mem_trigSums` (all finite families, cells that need not form a
  grid), `sqrt_sum_sq_le_of_grid_of_mem_trigSums` (all finite families, a uniform grid on a
  rectangle that carries every value): `(∑ f_i²)^{1/2} ≤ S / (1 - ρ)` on the plane.
* `sum_sq_le_of_quadrant_grid_of_mem_trigSums` (all finite families with the four reflections):
  `∑ f_i² ≤ (S / (1 - ρ))²` from the nodes of the quarter period.
* `TrigPoly2.sum_sq_eval_le_of_quadrant_grid` (all finite families of tables with a parity
  about `0` and about `π/2` in each variable): the same for tables of degree `(Mβ, Mθ)`.

## Relations

The cell estimate is `abs_le_of_abs_corner_le` with `abs_deriv_deriv_le_of_mem_trigSums`, and
the closure step is `abs_le_div_one_sub_of_forall_bound`. The reduction to the quarter period is
`exists_mem_Icc_quarter_eq`, and the cells of a uniform grid are `exists_uniform_cell`. For one
function the results are `abs_le_of_vertices_of_mem_trigSums`, `abs_le_of_grid_of_mem_trigSums`
and `TrigPoly2.abs_eval_le_div_of_quadrant_grid`.

Some statements here belong to earlier modules. `sum_mul_mem_trigSums` belongs next to
`trigSums` in `Bernstein`. `abs_le_of_cell_of_mem_trigSums` belongs to `FrequencyClosure`,
before `abs_le_of_corners_of_mem_trigSums`, whose proof contains it. The ends of a cell are nodes by
`exists_node_of_mem_cell_ends` of `FamilyClosure`, which belongs next to `exists_uniform_cell`
in `FiniteDifference`; `abs_le_of_grid_of_mem_trigSums` proves it twice inline. `FamilyClosure`
has the same estimates for the sum of squares of a family, in squared form
(`sum_sq_le_of_corners_of_mem_trigSums`, `sum_sq_le_of_grid_of_mem_trigSums`); the two modules
are to become one. The four lemmas
`TrigPoly2.ParityAtβ.abs_eval_neg` to `TrigPoly2.ParityAtθ.abs_eval_pi_sub` belong to
`Reflection`, where `TrigPoly2.exists_quadrant_abs_eval_eq` proves them inline. The
Cauchy-Schwarz inequality with square roots is `PDE.Analysis.abs_sum_mul_le_sqrt_mul_sqrt` for
families indexed by `Fin k`. Here it is needed for any finite index type and is taken from
`Finset.sum_mul_sq_le_sq_mul_sq`.

`NavierStokes.Nonuniqueness.FiniteRank.DecayingCoefficients.sum_sq_eval_gradientTrig_le_of_nodes`
uses the statement for tables, for the nine gradient tables of a field.

## What stays open

The families are finite families of real functions. The same argument gives the bound for a
function with values in a real normed space, with a norming functional in the place of the
coefficients `f_i(p)`. That statement is not written. As in `FrequencyClosure`, the boundedness
of the family on the plane is a hypothesis.
-/

@[expose] public section

namespace PDE.Analysis

/-- A finite combination with constant real coefficients of trigonometric sums with frequencies
at most `σ` is a trigonometric sum with frequencies at most `σ`. -/
theorem sum_mul_mem_trigSums {ι : Type*} (s : Finset ι) {σ : ℝ} (c : ι → ℝ) {T : ι → ℝ → ℝ}
    (hT : ∀ i ∈ s, T i ∈ trigSums σ ℝ) : (fun x ↦ ∑ i ∈ s, c i * T i x) ∈ trigSums σ ℝ := by
  have h : (fun x ↦ ∑ i ∈ s, c i * T i x) = ∑ i ∈ s, c i • T i := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ (c i) (hT i hi)

end PDE.Analysis

namespace PDE.Analysis.Approximation

open Set

/-! ### One cell -/

/-- **The cell estimate with Bernstein's inequality.** Let the sections of `g` in the first
variable be trigonometric sums with frequencies at most `M₀`, and those in the second variable
with frequencies at most `M₁`. Let `|g| ≤ G` on the plane and `|g| ≤ B` at the four corners of
the cell `[a, a + h₀] × [c, c + h₁]`. Then on the cell
`|g| ≤ B + ((M₀ h₀)² + (M₁ h₁)²) / 8 · G`.

This is (7.1) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 67) in the form
`abs_le_of_abs_corner_le`, with the two second derivatives bounded by `M₀² G` and `M₁² G`
through Bernstein's inequality. The corner bound and the bound on the plane are separate
hypotheses, so the statement can be used for a function that has no symmetry. -/
theorem abs_le_of_cell_of_mem_trigSums {g : ℝ → ℝ → ℝ} {M₀ M₁ h₀ h₁ B G a c x y : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hg₀ : ∀ v, (fun u ↦ g u v) ∈ trigSums M₀ ℝ) (hg₁ : ∀ u, g u ∈ trigSums M₁ ℝ)
    (hG : ∀ u v, |g u v| ≤ G)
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

variable {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ → ℝ}

/-- **The cell estimate for the Euclidean norm.** Let the sections of every `f i` in the first
variable be trigonometric sums with frequencies at most `M₀`, and those in the second variable
with frequencies at most `M₁`. Let `F = (∑ᵢ (f i)²)^{1/2}` be at most `G` on the plane and at
most `B` at the four corners of the cell `[a, a + h₀] × [c, c + h₁]`. Then on the cell
`F ≤ B + ((M₀ h₀)² + (M₁ h₁)²) / 8 · G`.

At a point `(x, y)` of the cell the combination `g = ∑ᵢ f i x y · f i` is a trigonometric sum in
each variable, `|g| ≤ F(x, y) F` by the Cauchy-Schwarz inequality, and `g(x, y) = F(x, y)²`.
The cell estimate `abs_le_of_cell_of_mem_trigSums` for `g` gives
`F(x, y)² ≤ F(x, y) (B + ρ G)`. -/
theorem sqrt_sum_sq_le_of_cell_of_mem_trigSums {M₀ M₁ h₀ h₁ B G a c x y : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hf₀ : ∀ i v, (fun u ↦ f i u v) ∈ trigSums M₀ ℝ) (hf₁ : ∀ i u, f i u ∈ trigSums M₁ ℝ)
    (hG : ∀ u v, √(∑ i, f i u v ^ 2) ≤ G)
    (hcorner : ∀ u ∈ ({a, a + h₀} : Set ℝ), ∀ v ∈ ({c, c + h₁} : Set ℝ),
      √(∑ i, f i u v ^ 2) ≤ B)
    (hx : x ∈ Icc a (a + h₀)) (hy : y ∈ Icc c (c + h₁)) :
    √(∑ i, f i x y ^ 2) ≤ B + ((M₀ * h₀) ^ 2 + (M₁ * h₁) ^ 2) / 8 * G := by
  have hA0 : 0 ≤ ∑ i, f i x y ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans (hcorner a (by simp) c (by simp))
  have hG0 : 0 ≤ G := (Real.sqrt_nonneg _).trans (hG x y)
  -- the Cauchy-Schwarz inequality for the combination with the coefficients `f i x y`
  have hcs : ∀ u v, |∑ i, f i x y * f i u v| ≤
      √(∑ i, f i x y ^ 2) * √(∑ i, f i u v ^ 2) := fun u v ↦ by
    rw [← Real.sqrt_mul hA0]
    exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  -- the cell estimate for this combination, which is a trigonometric sum in each variable
  have hcell : |∑ i, f i x y * f i x y| ≤ √(∑ i, f i x y ^ 2) * B +
      ((M₀ * h₀) ^ 2 + (M₁ * h₁) ^ 2) / 8 * (√(∑ i, f i x y ^ 2) * G) :=
    abs_le_of_cell_of_mem_trigSums (g := fun u v ↦ ∑ i, f i x y * f i u v) hM₀ hM₁
      (fun v ↦ sum_mul_mem_trigSums Finset.univ (fun i ↦ f i x y) fun i _ ↦ hf₀ i v)
      (fun u ↦ sum_mul_mem_trigSums Finset.univ (fun i ↦ f i x y) fun i _ ↦ hf₁ i u)
      (fun u v ↦ (hcs u v).trans (mul_le_mul_of_nonneg_left (hG u v) (Real.sqrt_nonneg _)))
      (fun u hu v hv ↦ (hcs u v).trans
        (mul_le_mul_of_nonneg_left (hcorner u hu v hv) (Real.sqrt_nonneg _))) hx hy
  have hval : ∑ i, f i x y * f i x y = ∑ i, f i x y ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  rw [hval, abs_of_nonneg hA0] at hcell
  rcases (Real.sqrt_nonneg (∑ i, f i x y ^ 2)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact add_nonneg hB0 (mul_nonneg (by positivity) hG0)
  · -- divide `F² ≤ F (B + ρ G)` by `F > 0`
    refine le_of_mul_le_mul_left ?_ h0
    rw [Real.mul_self_sqrt hA0]
    exact hcell.trans_eq (by ring)

/-! ### The plane -/

/-- **The bound (7.2) for the Euclidean norm, from cells.** Let the sections of every `f i` in
`β` be trigonometric sums with frequencies at most `M_β`, and those in `θ` with frequencies at
most `M_θ`, and let `∑ᵢ (f i)²` be bounded. Suppose every value `∑ᵢ (f i β θ)²` is at most the
value at a point of a cell `[a, a + h_β] × [c, c + h_θ]` at whose four vertices the sum is at
most `S²`, with `S ≥ 0`. If `((M_β h_β)² + (M_θ h_θ)²) / 8 < 1`, then on the plane
`(∑ᵢ (f i)²)^{1/2} ≤ S / (1 - ((M_β h_β)² + (M_θ h_θ)²) / 8)`.

For one function this is `abs_le_of_vertices_of_mem_trigSums`, the bound (7.2) of Hou, Wang and
Yang (arXiv:2509.25116v3, p. 67). The proof is the closure step
`abs_le_div_one_sub_of_forall_bound` for the norm, with the cell estimate
`sqrt_sum_sq_le_of_cell_of_mem_trigSums`. -/
theorem sqrt_sum_sq_le_of_vertices_of_mem_trigSums {Mβ Mθ hβ hθ S : ℝ}
    (hMβ : 0 ≤ Mβ) (hMθ : 0 ≤ Mθ)
    (hfβ : ∀ i θ, (fun β ↦ f i β θ) ∈ trigSums Mβ ℝ) (hfθ : ∀ i β, f i β ∈ trigSums Mθ ℝ)
    (hbdd : ∃ C, ∀ β θ, ∑ i, f i β θ ^ 2 ≤ C)
    (hcover : ∀ β θ, ∃ a c β' θ', β' ∈ Icc a (a + hβ) ∧ θ' ∈ Icc c (c + hθ) ∧
      ∑ i, f i β θ ^ 2 ≤ ∑ i, f i β' θ' ^ 2 ∧
      ∀ u ∈ ({a, a + hβ} : Set ℝ), ∀ v ∈ ({c, c + hθ} : Set ℝ), ∑ i, f i u v ^ 2 ≤ S ^ 2)
    (hS0 : 0 ≤ S) (hden : ((Mβ * hβ) ^ 2 + (Mθ * hθ) ^ 2) / 8 < 1) (β θ : ℝ) :
    √(∑ i, f i β θ ^ 2) ≤ S / (1 - ((Mβ * hβ) ^ 2 + (Mθ * hθ) ^ 2) / 8) := by
  obtain ⟨C, hC⟩ := hbdd
  refine (le_abs_self _).trans (abs_le_div_one_sub_of_forall_bound (D := Set.univ)
    (g := fun p : ℝ × ℝ ↦ √(∑ i, f i p.1 p.2 ^ 2)) hden ⟨√C, fun p _ ↦ ?_⟩
    (fun G hG p _ ↦ ?_) (β, θ) (Set.mem_univ _))
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hC p.1 p.2)
  · have hG' : ∀ u v, √(∑ i, f i u v ^ 2) ≤ G := fun u v ↦
      (le_abs_self _).trans (hG (u, v) (Set.mem_univ _))
    obtain ⟨a, c, β', θ', hβ', hθ', hle, hcorner⟩ := hcover p.1 p.2
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt hle).trans (sqrt_sum_sq_le_of_cell_of_mem_trigSums hMβ hMθ hfβ hfθ
      hG' (fun u hu v hv ↦ (Real.sqrt_le_sqrt (hcorner u hu v hv)).trans_eq (Real.sqrt_sq hS0))
      hβ' hθ')

/-- **The bound (7.2) for the Euclidean norm on a uniform grid.** Let the sections of every
`f i` be trigonometric sums with frequencies at most `M_β` and `M_θ`, let `∑ᵢ (f i)²` be
bounded, and let the rectangle `[β₀, β₀ + N_β h_β] × [θ₀, θ₀ + N_θ h_θ]` carry every value of
this sum: each `∑ᵢ (f i β θ)²` is at most the value at a point of the rectangle. If the sum is at
most `S²` at the grid points `(β₀ + a h_β, θ₀ + b h_θ)`, `a ≤ N_β`, `b ≤ N_θ`, with `S ≥ 0`, and
`((M_β h_β)² + (M_θ h_θ)²) / 8 < 1`, then on the plane
`(∑ᵢ (f i)²)^{1/2} ≤ S / (1 - ((M_β h_β)² + (M_θ h_θ)²) / 8)`.

For one function this is `abs_le_of_grid_of_mem_trigSums`. Every point of the rectangle lies in
a cell of the grid (`exists_uniform_cell`), so this is
`sqrt_sum_sq_le_of_vertices_of_mem_trigSums`. -/
theorem sqrt_sum_sq_le_of_grid_of_mem_trigSums {Mβ Mθ β₀ θ₀ hβ hθ S : ℝ} {Nβ Nθ : ℕ}
    (hMβ : 0 ≤ Mβ) (hMθ : 0 ≤ Mθ) (hhβ : 0 < hβ) (hhθ : 0 < hθ) (hNβ : 0 < Nβ) (hNθ : 0 < Nθ)
    (hfβ : ∀ i θ, (fun β ↦ f i β θ) ∈ trigSums Mβ ℝ) (hfθ : ∀ i β, f i β ∈ trigSums Mθ ℝ)
    (hbdd : ∃ C, ∀ β θ, ∑ i, f i β θ ^ 2 ≤ C)
    (hdom : ∀ β θ, ∃ β' ∈ Icc β₀ (β₀ + Nβ * hβ), ∃ θ' ∈ Icc θ₀ (θ₀ + Nθ * hθ),
      ∑ i, f i β θ ^ 2 ≤ ∑ i, f i β' θ' ^ 2)
    (hS0 : 0 ≤ S)
    (hS : ∀ a ≤ Nβ, ∀ b ≤ Nθ, ∑ i, f i (β₀ + a * hβ) (θ₀ + b * hθ) ^ 2 ≤ S ^ 2)
    (hden : ((Mβ * hβ) ^ 2 + (Mθ * hθ) ^ 2) / 8 < 1) (β θ : ℝ) :
    √(∑ i, f i β θ ^ 2) ≤ S / (1 - ((Mβ * hβ) ^ 2 + (Mθ * hθ) ^ 2) / 8) := by
  refine sqrt_sum_sq_le_of_vertices_of_mem_trigSums hMβ hMθ hfβ hfθ hbdd (fun β θ ↦ ?_) hS0 hden
    β θ
  obtain ⟨β', hβ', θ', hθ', hle⟩ := hdom β θ
  obtain ⟨m, hm, hβm⟩ := exists_uniform_cell hNβ hhβ hβ'
  obtain ⟨n, hn, hθn⟩ := exists_uniform_cell hNθ hhθ hθ'
  refine ⟨β₀ + m * hβ, θ₀ + n * hθ, β', θ', ⟨hβm.1, by linarith [hβm.2]⟩,
    ⟨hθn.1, by linarith [hθn.2]⟩, hle, fun u hu v hv ↦ ?_⟩
  obtain ⟨m', hm', rfl⟩ := exists_node_of_mem_cell_ends hm hu
  obtain ⟨n', hn', rfl⟩ := exists_node_of_mem_cell_ends hn hv
  exact hS m' hm' n' hn'

/-- **The bound (7.2) for the sum of squares on the quarter period.** Let `f i`, `i` in a
finite type, be functions of `(β, θ)` whose sections in `β` are trigonometric sums with
frequencies at most `M_β` and whose sections in `θ` have frequencies at most `M_θ`. Let
`∑ᵢ (f i)²` be bounded and let each `|f i|` be invariant under the reflections `β ↦ -β`,
`β ↦ π - β`, `θ ↦ -θ` and `θ ↦ π - θ`. Let the grid `(a h_β, b h_θ)`, `a ≤ N_β`, `b ≤ N_θ`,
divide `[0, π/2]²`. If `∑ᵢ (f i)² ≤ S²` at the nodes, `S ≥ 0` and
`ρ = ((M_β h_β)² + (M_θ h_θ)²) / 8 < 1`, then at every point of the plane
`∑ᵢ (f i β θ)² ≤ (S / (1 - ρ))²`.

This is (7.2) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 67) for the Euclidean norm of the
family in the place of one absolute value. The sum of squares is invariant under the four
reflections, so the quarter period carries every value of it (`exists_mem_Icc_quarter_eq`), and
`sqrt_sum_sq_le_of_grid_of_mem_trigSums` applies. -/
theorem sum_sq_le_of_quadrant_grid_of_mem_trigSums {Mβ Mθ hβ hθ S : ℝ} {Nβ Nθ : ℕ}
    (hMβ : 0 ≤ Mβ) (hMθ : 0 ≤ Mθ) (hhβ : 0 < hβ) (hhθ : 0 < hθ) (hNβ : 0 < Nβ) (hNθ : 0 < Nθ)
    (hLβ : Nβ * hβ = Real.pi / 2) (hLθ : Nθ * hθ = Real.pi / 2)
    (hfβ : ∀ i θ, (fun β ↦ f i β θ) ∈ trigSums Mβ ℝ) (hfθ : ∀ i β, f i β ∈ trigSums Mθ ℝ)
    (hbdd : ∃ C, ∀ β θ, ∑ i, f i β θ ^ 2 ≤ C)
    (hβ0 : ∀ i β θ, |f i (-β) θ| = |f i β θ|)
    (hβπ : ∀ i β θ, |f i (Real.pi - β) θ| = |f i β θ|)
    (hθ0 : ∀ i β θ, |f i β (-θ)| = |f i β θ|)
    (hθπ : ∀ i β θ, |f i β (Real.pi - θ)| = |f i β θ|)
    (hS0 : 0 ≤ S) (hS : ∀ a ≤ Nβ, ∀ b ≤ Nθ, ∑ i, f i (a * hβ) (b * hθ) ^ 2 ≤ S ^ 2)
    (hden : ((Mβ * hβ) ^ 2 + (Mθ * hθ) ^ 2) / 8 < 1) (β θ : ℝ) :
    ∑ i, f i β θ ^ 2 ≤ (S / (1 - ((Mβ * hβ) ^ 2 + (Mθ * hθ) ^ 2) / 8)) ^ 2 := by
  -- the quarter period carries every value of the sum of squares
  have hdom : ∀ β θ, ∃ β' ∈ Icc (0 : ℝ) (0 + Nβ * hβ), ∃ θ' ∈ Icc (0 : ℝ) (0 + Nθ * hθ),
      ∑ i, f i β θ ^ 2 ≤ ∑ i, f i β' θ' ^ 2 := fun β θ ↦ by
    obtain ⟨β', hβ', h₁⟩ := exists_mem_Icc_quarter_eq (g := fun b ↦ ∑ i, f i b θ ^ 2)
      (fun b ↦ Finset.sum_congr rfl fun i _ ↦ (sq_eq_sq_iff_abs_eq_abs _ _).mpr (hβ0 i b θ))
      (fun b ↦ Finset.sum_congr rfl fun i _ ↦ (sq_eq_sq_iff_abs_eq_abs _ _).mpr (hβπ i b θ)) β
    obtain ⟨θ', hθ', h₂⟩ := exists_mem_Icc_quarter_eq (g := fun t ↦ ∑ i, f i β' t ^ 2)
      (fun t ↦ Finset.sum_congr rfl fun i _ ↦ (sq_eq_sq_iff_abs_eq_abs _ _).mpr (hθ0 i β' t))
      (fun t ↦ Finset.sum_congr rfl fun i _ ↦ (sq_eq_sq_iff_abs_eq_abs _ _).mpr (hθπ i β' t)) θ
    exact ⟨β', by rwa [zero_add, hLβ], θ', by rwa [zero_add, hLθ], (h₁.trans h₂).le⟩
  have key := sqrt_sum_sq_le_of_grid_of_mem_trigSums (β₀ := 0) (θ₀ := 0) hMβ hMθ hhβ hhθ hNβ
    hNθ hfβ hfθ hbdd hdom hS0
    (fun a ha b hb ↦ by simpa only [zero_add] using hS a ha b hb) hden β θ
  exact (Real.sqrt_le_left (div_nonneg hS0 (sub_pos.mpr hden).le)).mp key

end PDE.Analysis.Approximation

namespace PDE.Analysis.TrigPoly2

variable {Mβ Mθ : ℕ} {R : Type} [Field R] [Algebra R ℝ]

/-! ### Tables -/

/-- The absolute value of a table with a parity in `β` about `0` is invariant under
`β ↦ -β`. -/
theorem ParityAtβ.abs_eval_neg {p : TrigPoly2 Mβ Mθ R} {e : Bool} (h : p.ParityAtβ 0 e)
    (β θ : ℝ) : |p.eval (-β) θ| = |p.eval β θ| := by
  have h' := h θ β
  rw [mul_zero, zero_sub] at h'
  rw [h', abs_mul, abs_cond_one_neg_one, one_mul]

/-- The absolute value of a table with a parity in `β` about `π/2` is invariant under
`β ↦ π - β`. -/
theorem ParityAtβ.abs_eval_pi_sub {p : TrigPoly2 Mβ Mθ R} {e : Bool}
    (h : p.ParityAtβ (Real.pi / 2) e) (β θ : ℝ) : |p.eval (Real.pi - β) θ| = |p.eval β θ| := by
  have h' := h θ β
  rw [show 2 * (Real.pi / 2) - β = Real.pi - β by ring] at h'
  rw [h', abs_mul, abs_cond_one_neg_one, one_mul]

/-- The absolute value of a table with a parity in `θ` about `0` is invariant under
`θ ↦ -θ`. -/
theorem ParityAtθ.abs_eval_neg {p : TrigPoly2 Mβ Mθ R} {e : Bool} (h : p.ParityAtθ 0 e)
    (β θ : ℝ) : |p.eval β (-θ)| = |p.eval β θ| := by
  have h' := h β θ
  rw [mul_zero, zero_sub] at h'
  rw [h', abs_mul, abs_cond_one_neg_one, one_mul]

/-- The absolute value of a table with a parity in `θ` about `π/2` is invariant under
`θ ↦ π - θ`. -/
theorem ParityAtθ.abs_eval_pi_sub {p : TrigPoly2 Mβ Mθ R} {e : Bool}
    (h : p.ParityAtθ (Real.pi / 2) e) (β θ : ℝ) : |p.eval β (Real.pi - θ)| = |p.eval β θ| := by
  have h' := h β θ
  rw [show 2 * (Real.pi / 2) - θ = Real.pi - θ by ring] at h'
  rw [h', abs_mul, abs_cond_one_neg_one, one_mul]

/-- **(7.2) for the sum of the squares of finitely many tables on the quarter period.** Let
`p i`, `i` in a finite type, be tables of degree `(Mβ, Mθ)`, each with a parity about `0` and
about `π/2` in each variable. The parities may differ from table to table. Let
`∑ᵢ (p i)² ≤ S²` at the nodes `(a hβ, b hθ)`, `a ≤ Nβ`, `b ≤ Nθ`, of the grid on `[0, π/2]²`
with `hβ = π/(2Nβ)` and `hθ = π/(2Nθ)`, and let `S ≥ 0`. If
`ρ = ((Mβ hβ)² + (Mθ hθ)²)/8 < 1`, then `∑ᵢ (p i)² ≤ (S/(1 - ρ))²` at every point.

For one table this is `abs_eval_le_div_of_quadrant_grid`, which is (7.2) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 67). Here the Euclidean norm of the family is bounded from its values
at the nodes. The squares of the suprema of the single tables are not added. The proof is
`Approximation.sum_sq_le_of_quadrant_grid_of_mem_trigSums`, with the first bound of each table
from `abs_eval_le_l1Norm`. -/
theorem sum_sq_eval_le_of_quadrant_grid {ι : Type*} [Fintype ι] (p : ι → TrigPoly2 Mβ Mθ R)
    (hβ0 : ∀ i, ∃ e, (p i).ParityAtβ 0 e) (hβπ : ∀ i, ∃ e, (p i).ParityAtβ (Real.pi / 2) e)
    (hθ0 : ∀ i, ∃ e, (p i).ParityAtθ 0 e) (hθπ : ∀ i, ∃ e, (p i).ParityAtθ (Real.pi / 2) e)
    {Nβ Nθ : ℕ} (hNβ : 0 < Nβ) (hNθ : 0 < Nθ) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ a ≤ Nβ, ∀ b ≤ Nθ,
      ∑ i, (p i).eval (a * (Real.pi / 2 / Nβ)) (b * (Real.pi / 2 / Nθ)) ^ 2 ≤ S ^ 2)
    (hden : ((Mβ * (Real.pi / 2 / Nβ)) ^ 2 + (Mθ * (Real.pi / 2 / Nθ)) ^ 2) / 8 < 1)
    (β θ : ℝ) :
    ∑ i, (p i).eval β θ ^ 2 ≤
      (S / (1 - ((Mβ * (Real.pi / 2 / Nβ)) ^ 2 + (Mθ * (Real.pi / 2 / Nθ)) ^ 2) / 8)) ^ 2 := by
  have hNβ' : (0 : ℝ) < Nβ := Nat.cast_pos.mpr hNβ
  have hNθ' : (0 : ℝ) < Nθ := Nat.cast_pos.mpr hNθ
  refine Approximation.sum_sq_le_of_quadrant_grid_of_mem_trigSums (f := fun i ↦ (p i).eval)
    (hβ := Real.pi / 2 / Nβ) (hθ := Real.pi / 2 / Nθ) (Nat.cast_nonneg Mβ) (Nat.cast_nonneg Mθ)
    (by positivity) (by positivity) hNβ hNθ (mul_div_cancel₀ _ hNβ'.ne')
    (mul_div_cancel₀ _ hNθ'.ne') (fun i ↦ (p i).eval_mem_trigSums_β)
    (fun i ↦ (p i).eval_mem_trigSums_θ)
    ⟨∑ i, (p i).l1Norm ^ 2, fun β θ ↦ Finset.sum_le_sum fun i _ ↦ ?_⟩
    (fun i β θ ↦ ?_) (fun i β θ ↦ ?_) (fun i β θ ↦ ?_) (fun i β θ ↦ ?_) hS0 hS hden β θ
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((p i).abs_eval_le_l1Norm β θ) 2
  · obtain ⟨e, he⟩ := hβ0 i
    exact he.abs_eval_neg β θ
  · obtain ⟨e, he⟩ := hβπ i
    exact he.abs_eval_pi_sub β θ
  · obtain ⟨e, he⟩ := hθ0 i
    exact he.abs_eval_neg β θ
  · obtain ⟨e, he⟩ := hθπ i
    exact he.abs_eval_pi_sub β θ

end PDE.Analysis.TrigPoly2
