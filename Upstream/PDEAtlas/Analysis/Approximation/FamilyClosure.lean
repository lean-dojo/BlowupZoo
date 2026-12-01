/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.Approximation.FrequencyClosure

/-!
# Sampled bounds for the Euclidean norm of a family of trigonometric sums

## Motivation

A vector `(g₁, …, gₙ)` of functions of two variables, each a trigonometric sum in each variable,
is known at the nodes of a grid. How large can its Euclidean norm `(∑ₖ gₖ²)^{1/2}` be between
the nodes, on one cell and on the whole plane? For the nine entries of a second derivative of
a matrix this norm is the Frobenius norm of Section 7.4 of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 67).

## The idea

Fix a point `p` and take the weights `Wₖ = gₖ(p)`. The scalar function `f = ∑ₖ Wₖ gₖ` is a
trigonometric sum in each variable, with `f(p) = |g(p)|²` and `|f| ≤ |g(p)| |g|` everywhere by
the Cauchy-Schwarz inequality. So the scalar cell estimate (7.1) with Bernstein's inequality,
applied to `f`, gives `|g(p)|² ≤ |g(p)| (S + κ Γ)`: the norm at `p` is at most the largest norm
`S` at the four corners plus `κ = ((M₀ h₀)² + (M₁ h₁)²) / 8` times a global bound `Γ` of the
norm. With the closure step this is the bound (7.2) for the norm: `Γ ≤ S / (1 - κ)` when `S`
bounds the norm at all nodes of a grid that carries every value of the norm.

## Main results

All for every finite family of functions of two variables whose sections are trigonometric
sums (scope: all).

* `sum_sq_le_of_corners_of_mem_trigSums`: on a cell, `∑ₖ gₖ² ≤ (S + κ Γ)²`.
* `sum_sq_le_of_samples_of_mem_trigSums`: the same on a rectangle of cells whose nodes are
  sampled.
* `sum_sq_le_of_grid_of_mem_trigSums`: on the plane, `∑ₖ gₖ² ≤ (S / (1 - κ))²`.

## Relations

The scalar statements are `abs_le_of_corners_of_bound_of_mem_trigSums` and
`abs_le_of_grid_of_mem_trigSums` of the module `FrequencyClosure`; the statements here are
proved from them. The closure step is `abs_le_div_one_sub_of_forall_bound`. The
certificates of the compensation matrix in BlowupZoo use the three statements for the nine
entries of `∂ss Q` and `∂θθ Q`.

## What stays open

The bound of the norm on the plane is asked as a hypothesis in the first two statements and the
boundedness in the third; for finite double sums both follow from the coefficients.

## References

* T. Y. Hou, Y. Wang and C. Yang, "Nonuniqueness of Leray-Hopf solutions to the unforced
  incompressible 3D Navier-Stokes Equation", arXiv:2509.25116v3, Sections 7.3 and 7.4, p. 67.
  <https://arxiv.org/abs/2509.25116v3>
-/

@[expose] public section

open Set Finset

namespace PDE.Analysis.Approximation

variable {ι : Type*} [Fintype ι]

/-- The Cauchy-Schwarz inequality in the form used here: `|∑ₖ Wₖ vₖ| ≤ (∑ₖ Wₖ²)^{1/2} Γ` when
`0 ≤ Γ` and `∑ₖ vₖ² ≤ Γ²`. -/
theorem abs_sum_mul_le_sqrt_mul {W v : ι → ℝ} {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (h : ∑ k, v k ^ 2 ≤ Γ ^ 2) : |∑ k, W k * v k| ≤ √(∑ k, W k ^ 2) * Γ := by
  have hW : 0 ≤ ∑ k, W k ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hΓ)
  rw [mul_pow, Real.sq_sqrt hW]
  exact (sum_mul_sq_le_sq_mul_sq univ W v).trans (mul_le_mul_of_nonneg_left h hW)

/-- **The norm of a family on a cell.** Let the sections of every `gₖ` in the first variable be
trigonometric sums with frequencies at most `M₀`, and those in the second variable with
frequencies at most `M₁`, and let `∑ₖ gₖ² ≤ Γ²` on the plane, with `0 ≤ Γ`. If `∑ₖ gₖ² ≤ S²`,
with `0 ≤ S`, at the four corners of a cell `[a, a + h₀] × [c, c + h₁]`, then on the cell
`∑ₖ gₖ² ≤ (S + ((M₀ h₀)² + (M₁ h₁)²) / 8 · Γ)²`.

This is the cell estimate (7.1) of Hou, Wang and Yang with Bernstein's inequality, for the
Euclidean norm. The proof applies the scalar estimate to `∑ₖ gₖ(p) gₖ`, whose value at `p` is
the squared norm. -/
theorem sum_sq_le_of_corners_of_mem_trigSums {g : ι → ℝ → ℝ → ℝ}
    {M₀ M₁ a c h₀ h₁ S Γ x y : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hS : 0 ≤ S) (hΓ : 0 ≤ Γ)
    (hg₀ : ∀ k y, (fun x ↦ g k x y) ∈ trigSums M₀ ℝ) (hg₁ : ∀ k x, g k x ∈ trigSums M₁ ℝ)
    (hglobal : ∀ x y, ∑ k, g k x y ^ 2 ≤ Γ ^ 2)
    (hcorner : ∀ u ∈ ({a, a + h₀} : Set ℝ), ∀ v ∈ ({c, c + h₁} : Set ℝ),
      ∑ k, g k u v ^ 2 ≤ S ^ 2)
    (hx : x ∈ Icc a (a + h₀)) (hy : y ∈ Icc c (c + h₁)) :
    ∑ k, g k x y ^ 2 ≤ (S + ((M₀ * h₀) ^ 2 + (M₁ * h₁) ^ 2) / 8 * Γ) ^ 2 := by
  have hsum : 0 ≤ ∑ k, g k x y ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hνsq : √(∑ k, g k x y ^ 2) ^ 2 = ∑ k, g k x y ^ 2 := Real.sq_sqrt hsum
  have hν0 : 0 ≤ √(∑ k, g k x y ^ 2) := Real.sqrt_nonneg _
  -- the scalar function with the weights `gₖ(x, y)`
  have hf₀ : ∀ v, (fun u ↦ ∑ k, g k x y * g k u v) ∈ trigSums M₀ ℝ := fun v ↦ by
    have e : (fun u ↦ ∑ k, g k x y * g k u v) = ∑ k, g k x y • fun u ↦ g k u v := by
      funext u
      rw [Finset.sum_apply]
      rfl
    rw [e]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hg₀ k v)
  have hf₁ : ∀ u, (fun v ↦ ∑ k, g k x y * g k u v) ∈ trigSums M₁ ℝ := fun u ↦ by
    have e : (fun v ↦ ∑ k, g k x y * g k u v) = ∑ k, g k x y • g k u := by
      funext v
      rw [Finset.sum_apply]
      rfl
    rw [e]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hg₁ k u)
  have hcell := abs_le_of_corners_of_bound_of_mem_trigSums
    (g := fun u v ↦ ∑ k, g k x y * g k u v) hM₀ hM₁ hf₀ hf₁
    (fun u v ↦ abs_sum_mul_le_sqrt_mul hΓ (hglobal u v))
    (fun u hu v hv ↦ abs_sum_mul_le_sqrt_mul hS (hcorner u hu v hv)) hx hy
  have hval : ∑ k, g k x y * g k x y = √(∑ k, g k x y ^ 2) ^ 2 := by
    rw [hνsq]
    exact sum_congr rfl fun k _ ↦ (sq _).symm
  rw [hval, abs_of_nonneg (sq_nonneg _)] at hcell
  -- `ν² ≤ ν (S + κ Γ)` gives `ν ≤ S + κ Γ`
  have hB : 0 ≤ S + ((M₀ * h₀) ^ 2 + (M₁ * h₁) ^ 2) / 8 * Γ := by positivity
  have hν : √(∑ k, g k x y ^ 2) ≤ S + ((M₀ * h₀) ^ 2 + (M₁ * h₁) ^ 2) / 8 * Γ := by
    by_contra hlt
    have hlt' := not_le.mp hlt
    have hpos : 0 < √(∑ k, g k x y ^ 2) := lt_of_le_of_lt hB hlt'
    have hmul := mul_lt_mul_of_pos_left hlt' hpos
    nlinarith [hmul, hcell]
  calc ∑ k, g k x y ^ 2 = √(∑ k, g k x y ^ 2) ^ 2 := hνsq.symm
    _ ≤ (S + ((M₀ * h₀) ^ 2 + (M₁ * h₁) ^ 2) / 8 * Γ) ^ 2 := pow_le_pow_left₀ hν0 hν 2

/-- The two ends of the cell `i` of a uniform grid are nodes of the grid. -/
theorem exists_node_of_mem_cell_ends {x₀ h u : ℝ} {N i : ℕ} (hi : i < N)
    (hu : u ∈ ({x₀ + i * h, x₀ + i * h + h} : Set ℝ)) : ∃ i' ≤ N, u = x₀ + i' * h := by
  rcases hu with rfl | rfl
  · exact ⟨i, hi.le, rfl⟩
  · exact ⟨i + 1, Nat.succ_le_of_lt hi, by push_cast; ring⟩

/-- **The norm of a family on a sampled rectangle.** Under the hypotheses of
`sum_sq_le_of_corners_of_mem_trigSums` on the sections and on the plane, if `∑ₖ gₖ² ≤ S²` at
the nodes `(x₀ + i h₀, y₀ + j h₁)`, `i ≤ N₀`, `j ≤ N₁`, then
`∑ₖ gₖ² ≤ (S + ((M₀ h₀)² + (M₁ h₁)²) / 8 · Γ)²` on the rectangle
`[x₀, x₀ + N₀ h₀] × [y₀, y₀ + N₁ h₁]`. Every point of the rectangle lies in a cell whose corners
are nodes. -/
theorem sum_sq_le_of_samples_of_mem_trigSums {g : ι → ℝ → ℝ → ℝ}
    {M₀ M₁ x₀ y₀ h₀ h₁ S Γ x y : ℝ} {N₀ N₁ : ℕ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hh₀ : 0 < h₀) (hh₁ : 0 < h₁) (hN₀ : 0 < N₀) (hN₁ : 0 < N₁) (hS : 0 ≤ S) (hΓ : 0 ≤ Γ)
    (hg₀ : ∀ k y, (fun x ↦ g k x y) ∈ trigSums M₀ ℝ) (hg₁ : ∀ k x, g k x ∈ trigSums M₁ ℝ)
    (hglobal : ∀ x y, ∑ k, g k x y ^ 2 ≤ Γ ^ 2)
    (hsamples : ∀ i ≤ N₀, ∀ j ≤ N₁, ∑ k, g k (x₀ + i * h₀) (y₀ + j * h₁) ^ 2 ≤ S ^ 2)
    (hx : x ∈ Icc x₀ (x₀ + N₀ * h₀)) (hy : y ∈ Icc y₀ (y₀ + N₁ * h₁)) :
    ∑ k, g k x y ^ 2 ≤ (S + ((M₀ * h₀) ^ 2 + (M₁ * h₁) ^ 2) / 8 * Γ) ^ 2 := by
  obtain ⟨i, hi, hxi⟩ := exists_uniform_cell hN₀ hh₀ hx
  obtain ⟨j, hj, hyj⟩ := exists_uniform_cell hN₁ hh₁ hy
  refine sum_sq_le_of_corners_of_mem_trigSums (a := x₀ + i * h₀) (c := y₀ + j * h₁) hM₀ hM₁ hS
    hΓ hg₀ hg₁ hglobal (fun u hu v hv ↦ ?_) ⟨hxi.1, by linarith [hxi.2]⟩
    ⟨hyj.1, by linarith [hyj.2]⟩
  obtain ⟨i', hi', rfl⟩ := exists_node_of_mem_cell_ends hi hu
  obtain ⟨j', hj', rfl⟩ := exists_node_of_mem_cell_ends hj hv
  exact hsamples i' hi' j' hj'

/-- **The bound (7.2) of Hou, Wang and Yang for the norm of a family.** Let the sections of
every `gₖ` be trigonometric sums with frequencies at most `M₀` and `M₁`, let `∑ₖ gₖ²` be
bounded, and let the rectangle `[x₀, x₀ + N₀ h₀] × [y₀, y₀ + N₁ h₁]` carry every value of
`∑ₖ gₖ²`: each value is at most the value at a point of the rectangle. If `∑ₖ gₖ² ≤ S²`, with
`0 ≤ S`, at the nodes of the grid and `κ = ((M₀ h₀)² + (M₁ h₁)²) / 8 < 1`, then on the plane
`∑ₖ gₖ² ≤ (S / (1 - κ))²`.

The norm satisfies `|g| ≤ S + κ G` for every bound `G` of the norm on the plane, by
`sum_sq_le_of_samples_of_mem_trigSums`; the closure step finishes. -/
theorem sum_sq_le_of_grid_of_mem_trigSums {g : ι → ℝ → ℝ → ℝ} {M₀ M₁ x₀ y₀ h₀ h₁ S : ℝ}
    {N₀ N₁ : ℕ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hh₀ : 0 < h₀) (hh₁ : 0 < h₁) (hN₀ : 0 < N₀)
    (hN₁ : 0 < N₁) (hS : 0 ≤ S)
    (hg₀ : ∀ k y, (fun x ↦ g k x y) ∈ trigSums M₀ ℝ) (hg₁ : ∀ k x, g k x ∈ trigSums M₁ ℝ)
    (hbdd : ∃ C, ∀ x y, ∑ k, g k x y ^ 2 ≤ C)
    (hdom : ∀ x y, ∃ x' ∈ Icc x₀ (x₀ + N₀ * h₀), ∃ y' ∈ Icc y₀ (y₀ + N₁ * h₁),
      ∑ k, g k x y ^ 2 ≤ ∑ k, g k x' y' ^ 2)
    (hgrid : ∀ i ≤ N₀, ∀ j ≤ N₁, ∑ k, g k (x₀ + i * h₀) (y₀ + j * h₁) ^ 2 ≤ S ^ 2)
    (hden : ((M₀ * h₀) ^ 2 + (M₁ * h₁) ^ 2) / 8 < 1) (x y : ℝ) :
    ∑ k, g k x y ^ 2 ≤ (S / (1 - ((M₀ * h₀) ^ 2 + (M₁ * h₁) ^ 2) / 8)) ^ 2 := by
  obtain ⟨C, hC⟩ := hbdd
  have hν0 : ∀ p : ℝ × ℝ, 0 ≤ √(∑ k, g k p.1 p.2 ^ 2) := fun p ↦ Real.sqrt_nonneg _
  have key := abs_le_div_one_sub_of_forall_bound (D := Set.univ)
    (g := fun p : ℝ × ℝ ↦ √(∑ k, g k p.1 p.2 ^ 2)) (S := S) hden
    ⟨√C, fun p _ ↦ by
      rw [abs_of_nonneg (hν0 p)]
      exact Real.sqrt_le_sqrt (hC p.1 p.2)⟩
    (fun G hG p _ ↦ ?_) (x, y) (Set.mem_univ _)
  · rw [abs_of_nonneg (hν0 _)] at key
    exact (Real.sqrt_le_left (div_nonneg hS (sub_nonneg.mpr hden.le))).mp key
  · -- every bound `G` of the norm is replaced by `S + κ G`
    have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG p (Set.mem_univ _))
    have hglobal : ∀ u v, ∑ k, g k u v ^ 2 ≤ G ^ 2 := fun u v ↦ by
      have h := hG (u, v) (Set.mem_univ _)
      rw [abs_of_nonneg (hν0 _)] at h
      exact (Real.sqrt_le_left hG0).mp h
    obtain ⟨x', hx', y', hy', hle⟩ := hdom p.1 p.2
    have hloc := sum_sq_le_of_samples_of_mem_trigSums hM₀ hM₁ hh₀ hh₁ hN₀ hN₁ hS hG0 hg₀ hg₁
      hglobal hgrid hx' hy'
    rw [abs_of_nonneg (hν0 p)]
    exact (Real.sqrt_le_sqrt hle).trans ((Real.sqrt_le_left (by positivity)).mpr hloc)

end PDE.Analysis.Approximation
