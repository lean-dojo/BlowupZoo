/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.Approximation.MatrixInterpolation
public import Upstream.PDEAtlas.Analysis.Approximation.FamilyClosure

/-!
# Eigenvalue bounds of a matrix of trigonometric sums on a rectangle with a grid

## Motivation

Section 7.4 of Hou, Wang and Yang (arXiv:2509.25116v3, pp. 67-68) bounds the eigenvalues of a
symmetric matrix `Q(s, θ)` on a region from its values at the nodes of a grid and the Frobenius
norms `Dss`, `Dθθ` of its second derivatives. When the entries of `Q` are trigonometric sums,
which finite list of numbers proves such a bound on a rectangle?

## The idea

There are three lists. The values of `Q` at the nodes of a grid on the rectangle give a bound
`m |x|² ≤ xᵀ Q x` at every node. The Frobenius norms of `∂ss Q` and `∂θθ Q` at the nodes of a
second grid give bounds of these norms on the rectangle: the entries of the second derivatives
are trigonometric sums again, so between the nodes they change by at most
`((M₀ h₀)² + (M₁ h₁)²) / 8` times their global bound (the cell estimate (7.1) with Bernstein's
inequality). The global bound comes from the same kind of samples on a grid that carries every
value (the bound (7.2)). With these the matrix interpolation estimate of Section 7.4 holds on
every cell of the first grid, and every point of the rectangle lies in a cell.

## Main results

* `TrigMatrix` (definition, for all matrix functions of two variables): a matrix function
  whose entries are trigonometric sums in each variable, with the matrices `T`, `Θ` of its pure
  second derivatives.
* `TrigMatrix.matrixCellBound` (all such matrices, all cells): the hypotheses `MatrixCellBound`
  of the estimate of Section 7.4 from Frobenius bounds of `T` and `Θ` on the cell.
* `TrigMatrix.le_dotProduct_mulVec_of_grid`, `TrigMatrix.dotProduct_mulVec_le_of_grid` (all
  such matrices, all rectangles with a uniform grid): a bound of the form at the nodes gives the
  bound minus (plus) `(k₀² D₀ + k₁² D₁) / 8` on the rectangle.
* `frobenius_le_of_samples`, `frobenius_le_of_grid` (all matrix functions whose entries are
  trigonometric sums in each variable): the Frobenius norm on a sampled rectangle and on the
  plane.

## Relations

The cell estimate is `MatrixCellBound.le_dotProduct_mulVec` and `dotProduct_mulVec_le` of the
module `MatrixInterpolation`; the bounds of the norms are `sum_sq_le_of_samples_of_mem_trigSums`
and `sum_sq_le_of_grid_of_mem_trigSums` of `FamilyClosure` for the family of the entries. The
certificates of (4.70) and (4.72) in BlowupZoo apply the statements to the compensation matrix
on radial bands.

## What stays open

Nothing is computed here: the three lists are hypotheses.

## References

* T. Y. Hou, Y. Wang and C. Yang, "Nonuniqueness of Leray-Hopf solutions to the unforced
  incompressible 3D Navier-Stokes Equation", arXiv:2509.25116v3, Sections 7.3 and 7.4,
  pp. 67-68. <https://arxiv.org/abs/2509.25116v3>
-/

@[expose] public section

open Set Finset Matrix

namespace PDE.Analysis.Approximation

variable {ι : Type*} [Fintype ι]

/-! ### The Frobenius norm of a matrix of trigonometric sums from samples -/

/-- The square of the Frobenius norm as a sum over pairs of indices. -/
theorem sum_sum_sq_eq_sum_prod (A : Matrix ι ι ℝ) :
    ∑ i, ∑ j, A i j ^ 2 = ∑ p : ι × ι, A p.1 p.2 ^ 2 :=
  (Fintype.sum_prod_type' fun i j ↦ A i j ^ 2).symm

/-- **The Frobenius norm on a sampled rectangle.** Let every entry of `G` be a trigonometric
sum in each variable, with frequencies at most `M₀` and `M₁`, and let the Frobenius norm of `G`
be at most `Γ` on the plane. If it is at most `S` at the nodes `(x₀ + a h₀, y₀ + b h₁)`,
`a ≤ N₀`, `b ≤ N₁`, then it is at most `S + ((M₀ h₀)² + (M₁ h₁)²) / 8 · Γ` on the rectangle
`[x₀, x₀ + N₀ h₀] × [y₀, y₀ + N₁ h₁]`. -/
theorem frobenius_le_of_samples {G : ℝ → ℝ → Matrix ι ι ℝ} {M₀ M₁ x₀ y₀ h₀ h₁ S Γ s θ : ℝ}
    {N₀ N₁ : ℕ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hh₀ : 0 < h₀) (hh₁ : 0 < h₁) (hN₀ : 0 < N₀)
    (hN₁ : 0 < N₁) (hS : 0 ≤ S) (hΓ : 0 ≤ Γ)
    (hG₀ : ∀ i j θ, (fun s ↦ G s θ i j) ∈ trigSums M₀ ℝ)
    (hG₁ : ∀ i j s, (fun θ ↦ G s θ i j) ∈ trigSums M₁ ℝ)
    (hglobal : ∀ s θ, ∑ i, ∑ j, G s θ i j ^ 2 ≤ Γ ^ 2)
    (hsamples : ∀ a ≤ N₀, ∀ b ≤ N₁,
      ∑ i, ∑ j, G (x₀ + a * h₀) (y₀ + b * h₁) i j ^ 2 ≤ S ^ 2)
    (hs : s ∈ Icc x₀ (x₀ + N₀ * h₀)) (hθ : θ ∈ Icc y₀ (y₀ + N₁ * h₁)) :
    ∑ i, ∑ j, G s θ i j ^ 2 ≤ (S + ((M₀ * h₀) ^ 2 + (M₁ * h₁) ^ 2) / 8 * Γ) ^ 2 := by
  rw [sum_sum_sq_eq_sum_prod]
  exact sum_sq_le_of_samples_of_mem_trigSums (g := fun (p : ι × ι) u v ↦ G u v p.1 p.2) hM₀ hM₁
    hh₀ hh₁ hN₀ hN₁ hS hΓ (fun (p : ι × ι) θ ↦ hG₀ p.1 p.2 θ) (fun (p : ι × ι) s ↦ hG₁ p.1 p.2 s)
    (fun u v ↦ (sum_sum_sq_eq_sum_prod (G u v)).symm.trans_le (hglobal u v))
    (fun a ha b hb ↦ (sum_sum_sq_eq_sum_prod _).symm.trans_le (hsamples a ha b hb)) hs hθ

/-- **The Frobenius norm on the plane, from a grid** (the bound (7.2) of Hou, Wang and Yang for
a matrix). Let every entry of `G` be a trigonometric sum in each variable, with frequencies at
most `M₀` and `M₁`, let the Frobenius norm be bounded, and let the rectangle
`[x₀, x₀ + N₀ h₀] × [y₀, y₀ + N₁ h₁]` carry every value of it. If the norm is at most `S` at
the nodes of the grid and `κ = ((M₀ h₀)² + (M₁ h₁)²) / 8 < 1`, then it is at most
`S / (1 - κ)` everywhere. -/
theorem frobenius_le_of_grid {G : ℝ → ℝ → Matrix ι ι ℝ} {M₀ M₁ x₀ y₀ h₀ h₁ S : ℝ} {N₀ N₁ : ℕ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hh₀ : 0 < h₀) (hh₁ : 0 < h₁) (hN₀ : 0 < N₀) (hN₁ : 0 < N₁)
    (hS : 0 ≤ S) (hG₀ : ∀ i j θ, (fun s ↦ G s θ i j) ∈ trigSums M₀ ℝ)
    (hG₁ : ∀ i j s, (fun θ ↦ G s θ i j) ∈ trigSums M₁ ℝ)
    (hbdd : ∃ C, ∀ s θ, ∑ i, ∑ j, G s θ i j ^ 2 ≤ C)
    (hdom : ∀ s θ, ∃ s' ∈ Icc x₀ (x₀ + N₀ * h₀), ∃ θ' ∈ Icc y₀ (y₀ + N₁ * h₁),
      ∑ i, ∑ j, G s θ i j ^ 2 ≤ ∑ i, ∑ j, G s' θ' i j ^ 2)
    (hgrid : ∀ a ≤ N₀, ∀ b ≤ N₁, ∑ i, ∑ j, G (x₀ + a * h₀) (y₀ + b * h₁) i j ^ 2 ≤ S ^ 2)
    (hden : ((M₀ * h₀) ^ 2 + (M₁ * h₁) ^ 2) / 8 < 1) (s θ : ℝ) :
    ∑ i, ∑ j, G s θ i j ^ 2 ≤ (S / (1 - ((M₀ * h₀) ^ 2 + (M₁ * h₁) ^ 2) / 8)) ^ 2 := by
  obtain ⟨C, hC⟩ := hbdd
  rw [sum_sum_sq_eq_sum_prod]
  refine sum_sq_le_of_grid_of_mem_trigSums (g := fun (p : ι × ι) u v ↦ G u v p.1 p.2) hM₀ hM₁
    hh₀ hh₁ hN₀ hN₁ hS (fun (p : ι × ι) θ ↦ hG₀ p.1 p.2 θ) (fun (p : ι × ι) s ↦ hG₁ p.1 p.2 s)
    ⟨C, fun u v ↦ (sum_sum_sq_eq_sum_prod (G u v)).symm.trans_le (hC u v)⟩ (fun u v ↦ ?_)
    (fun a ha b hb ↦ (sum_sum_sq_eq_sum_prod _).symm.trans_le (hgrid a ha b hb)) hden s θ
  obtain ⟨u', hu', v', hv', hle⟩ := hdom u v
  exact ⟨u', hu', v', hv', by
    rw [← sum_sum_sq_eq_sum_prod (G u v), ← sum_sum_sq_eq_sum_prod (G u' v')]
    exact hle⟩

/-! ### Matrices of trigonometric sums -/

/-- A matrix function `Q(s, θ)` whose entries are trigonometric sums in each variable, with
frequencies at most `M₀` in `s` and `M₁` in `θ`, together with the matrices `T = ∂ss Q` and
`Θ = ∂θθ Q` of its pure second derivatives, whose entries are trigonometric sums in the other
variable too. A finite double sum of products of sines and cosines is of this kind. -/
structure TrigMatrix (Q T Θ : ℝ → ℝ → Matrix ι ι ℝ) (M₀ M₁ : ℝ) : Prop where
  /-- The frequency bound in the first variable is nonnegative. -/
  nonneg₀ : 0 ≤ M₀
  /-- The frequency bound in the second variable is nonnegative. -/
  nonneg₁ : 0 ≤ M₁
  /-- Every entry is a trigonometric sum in the first variable. -/
  mem₀ : ∀ i j θ, (fun s ↦ Q s θ i j) ∈ trigSums M₀ ℝ
  /-- Every entry is a trigonometric sum in the second variable. -/
  mem₁ : ∀ i j s, (fun θ ↦ Q s θ i j) ∈ trigSums M₁ ℝ
  /-- `T` is the second derivative in the first variable. -/
  deriv₀ : ∀ i j s θ, deriv (deriv fun z ↦ Q z θ i j) s = T s θ i j
  /-- `Θ` is the second derivative in the second variable. -/
  deriv₁ : ∀ i j s θ, deriv (deriv fun z ↦ Q s z i j) θ = Θ s θ i j
  /-- Every entry of `T` is a trigonometric sum in the second variable. -/
  memT : ∀ i j s, (fun θ ↦ T s θ i j) ∈ trigSums M₁ ℝ
  /-- Every entry of `Θ` is a trigonometric sum in the first variable. -/
  memΘ : ∀ i j θ, (fun s ↦ Θ s θ i j) ∈ trigSums M₀ ℝ

namespace TrigMatrix

variable {Q T Θ : ℝ → ℝ → Matrix ι ι ℝ} {M₀ M₁ : ℝ}

omit [Fintype ι] in
/-- Every entry of `T = ∂ss Q` is a trigonometric sum in the first variable. -/
theorem memT₀ (h : TrigMatrix Q T Θ M₀ M₁) (i j : ι) (θ : ℝ) :
    (fun s ↦ T s θ i j) ∈ trigSums M₀ ℝ := by
  have e : (fun s ↦ T s θ i j) = deriv (deriv fun z ↦ Q z θ i j) :=
    funext fun s ↦ (h.deriv₀ i j s θ).symm
  rw [e]
  exact deriv_mem_trigSums (deriv_mem_trigSums (h.mem₀ i j θ))

omit [Fintype ι] in
/-- Every entry of `Θ = ∂θθ Q` is a trigonometric sum in the second variable. -/
theorem memΘ₁ (h : TrigMatrix Q T Θ M₀ M₁) (i j : ι) (s : ℝ) :
    (fun θ ↦ Θ s θ i j) ∈ trigSums M₁ ℝ := by
  have e : (fun θ ↦ Θ s θ i j) = deriv (deriv fun z ↦ Q s z i j) :=
    funext fun θ ↦ (h.deriv₁ i j s θ).symm
  rw [e]
  exact deriv_mem_trigSums (deriv_mem_trigSums (h.mem₁ i j s))

/-- **The hypotheses of the estimate of Section 7.4 on a cell.** For a matrix of trigonometric
sums, Frobenius bounds `D₀`, `D₁` of `T = ∂ss Q` and `Θ = ∂θθ Q` on the closed cell
`[a, b] × [c, d]` give `MatrixCellBound` there, with the first derivatives of the entries. -/
theorem matrixCellBound (h : TrigMatrix Q T Θ M₀ M₁) {a b c d D₀ D₁ : ℝ} (hD₀ : 0 ≤ D₀)
    (hD₁ : 0 ≤ D₁)
    (hT : ∀ s ∈ Icc a b, ∀ θ ∈ Icc c d, ∑ i, ∑ j, T s θ i j ^ 2 ≤ D₀ ^ 2)
    (hΘ : ∀ s ∈ Icc a b, ∀ θ ∈ Icc c d, ∑ i, ∑ j, Θ s θ i j ^ 2 ≤ D₁ ^ 2) :
    MatrixCellBound Q (fun s θ ↦ Matrix.of fun i j ↦ deriv (fun z ↦ Q z θ i j) s) T
      (fun s θ ↦ Matrix.of fun i j ↦ deriv (fun z ↦ Q s z i j) θ) Θ a b c d D₀ D₁ where
  contS i j θ _ := (differentiable_of_mem_trigSums (h.mem₀ i j θ)).continuous.continuousOn
  derivS i j θ _ s _ := (differentiable_of_mem_trigSums (h.mem₀ i j θ) s).hasDerivAt
  derivSS i j θ _ s _ := by
    have hd := (differentiable_of_mem_trigSums (deriv_mem_trigSums (h.mem₀ i j θ)) s).hasDerivAt
    rw [h.deriv₀ i j s θ] at hd
    exact hd
  boundS θ hθ s hs := hT s (Ioo_subset_Icc_self hs) θ hθ
  contθ i j s _ := (differentiable_of_mem_trigSums (h.mem₁ i j s)).continuous.continuousOn
  derivθ i j s _ θ _ := (differentiable_of_mem_trigSums (h.mem₁ i j s) θ).hasDerivAt
  derivθθ i j s _ θ _ := by
    have hd := (differentiable_of_mem_trigSums (deriv_mem_trigSums (h.mem₁ i j s)) θ).hasDerivAt
    rw [h.deriv₁ i j s θ] at hd
    exact hd
  boundθ s hs θ hθ := hΘ s hs θ (Ioo_subset_Icc_self hθ)
  nonnegS := hD₀
  nonnegθ := hD₁

/-- Every point of a rectangle with a uniform grid of `n₀ × n₁` cells of sides `k₀`, `k₁` lies
in a cell of the grid, and Frobenius bounds of `T` and `Θ` on the rectangle give
`MatrixCellBound` on that cell. -/
theorem exists_cell (h : TrigMatrix Q T Θ M₀ M₁) {a c k₀ k₁ D₀ D₁ : ℝ} {n₀ n₁ : ℕ}
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hT : ∀ s ∈ Icc a (a + n₀ * k₀), ∀ θ ∈ Icc c (c + n₁ * k₁), ∑ i, ∑ j, T s θ i j ^ 2 ≤ D₀ ^ 2)
    (hΘ : ∀ s ∈ Icc a (a + n₀ * k₀), ∀ θ ∈ Icc c (c + n₁ * k₁), ∑ i, ∑ j, Θ s θ i j ^ 2 ≤ D₁ ^ 2)
    {s θ : ℝ} (hs : s ∈ Icc a (a + n₀ * k₀)) (hθ : θ ∈ Icc c (c + n₁ * k₁)) :
    ∃ i < n₀, ∃ j < n₁, s ∈ Icc (a + i * k₀) (a + i * k₀ + k₀) ∧
      θ ∈ Icc (c + j * k₁) (c + j * k₁ + k₁) ∧
      MatrixCellBound Q (fun s θ ↦ Matrix.of fun i j ↦ deriv (fun z ↦ Q z θ i j) s) T
        (fun s θ ↦ Matrix.of fun i j ↦ deriv (fun z ↦ Q s z i j) θ) Θ
        (a + i * k₀) (a + i * k₀ + k₀) (c + j * k₁) (c + j * k₁ + k₁) D₀ D₁ := by
  obtain ⟨i, hi, hsi⟩ := exists_uniform_cell hn₀ hk₀ hs
  obtain ⟨j, hj, hθj⟩ := exists_uniform_cell hn₁ hk₁ hθ
  have hi' : ((i : ℝ) + 1) * k₀ ≤ n₀ * k₀ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hk₀.le
  have hj' : ((j : ℝ) + 1) * k₁ ≤ n₁ * k₁ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hk₁.le
  have hi0 : 0 ≤ (i : ℝ) * k₀ := by positivity
  have hj0 : 0 ≤ (j : ℝ) * k₁ := by positivity
  have hsub₀ : ∀ u ∈ Icc (a + i * k₀) (a + i * k₀ + k₀), u ∈ Icc a (a + n₀ * k₀) :=
    fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hsub₁ : ∀ v ∈ Icc (c + j * k₁) (c + j * k₁ + k₁), v ∈ Icc c (c + n₁ * k₁) :=
    fun v hv ↦ ⟨by linarith [hv.1], by linarith [hv.2]⟩
  exact ⟨i, hi, j, hj, ⟨hsi.1, by linarith [hsi.2]⟩, ⟨hθj.1, by linarith [hθj.2]⟩,
    h.matrixCellBound hD₀ hD₁ (fun u hu v hv ↦ hT u (hsub₀ u hu) v (hsub₁ v hv))
      (fun u hu v hv ↦ hΘ u (hsub₀ u hu) v (hsub₁ v hv))⟩

/-- **The smallest eigenvalue on a rectangle with a grid** (Hou, Wang and Yang, Section 7.4).
Let `Q` be a matrix of trigonometric sums whose second derivatives `T`, `Θ` have Frobenius norms
at most `D₀`, `D₁` on the rectangle `[a, a + n₀ k₀] × [c, c + n₁ k₁]`. If `m |x|² ≤ xᵀ Q x` at
the nodes `(a + i k₀, c + j k₁)`, then `(m - (D₀ k₀² + D₁ k₁²) / 8) |x|² ≤ xᵀ Q x` on the
rectangle. -/
theorem le_dotProduct_mulVec_of_grid (h : TrigMatrix Q T Θ M₀ M₁) {a c k₀ k₁ D₀ D₁ m : ℝ}
    {n₀ n₁ : ℕ} (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hD₀ : 0 ≤ D₀)
    (hD₁ : 0 ≤ D₁)
    (hT : ∀ s ∈ Icc a (a + n₀ * k₀), ∀ θ ∈ Icc c (c + n₁ * k₁), ∑ i, ∑ j, T s θ i j ^ 2 ≤ D₀ ^ 2)
    (hΘ : ∀ s ∈ Icc a (a + n₀ * k₀), ∀ θ ∈ Icc c (c + n₁ * k₁), ∑ i, ∑ j, Θ s θ i j ^ 2 ≤ D₁ ^ 2)
    (x : ι → ℝ)
    (hv : ∀ i ≤ n₀, ∀ j ≤ n₁, m * (x ⬝ᵥ x) ≤ x ⬝ᵥ Q (a + i * k₀) (c + j * k₁) *ᵥ x)
    {s θ : ℝ} (hs : s ∈ Icc a (a + n₀ * k₀)) (hθ : θ ∈ Icc c (c + n₁ * k₁)) :
    (m - (D₀ * k₀ ^ 2 + D₁ * k₁ ^ 2) / 8) * (x ⬝ᵥ x) ≤ x ⬝ᵥ Q s θ *ᵥ x := by
  obtain ⟨i, hi, j, hj, hsi, hθj, hcell⟩ := h.exists_cell hn₀ hn₁ hk₀ hk₁ hD₀ hD₁ hT hΘ hs hθ
  have e₀ : a + ((i + 1 : ℕ) : ℝ) * k₀ = a + i * k₀ + k₀ := by push_cast; ring
  have e₁ : c + ((j + 1 : ℕ) : ℝ) * k₁ = c + j * k₁ + k₁ := by push_cast; ring
  have h01 := hv i hi.le (j + 1) hj
  have h10 := hv (i + 1) hi j hj.le
  have h11 := hv (i + 1) hi (j + 1) hj
  rw [e₁] at h01 h11
  rw [e₀] at h10 h11
  have key := hcell.le_dotProduct_mulVec (by linarith) (by linarith) x (m := m)
    (hv i hi.le j hj.le) h01 h10 h11 hsi hθj
  rwa [show a + i * k₀ + k₀ - (a + i * k₀) = k₀ by ring,
    show c + j * k₁ + k₁ - (c + j * k₁) = k₁ by ring] at key

/-- **The largest eigenvalue on a rectangle with a grid** (Hou, Wang and Yang, Section 7.4):
under the hypotheses of `le_dotProduct_mulVec_of_grid`, if `xᵀ Q x ≤ m |x|²` at the nodes, then
`xᵀ Q x ≤ (m + (D₀ k₀² + D₁ k₁²) / 8) |x|²` on the rectangle. In the paper's words:
`λmax(Q) ≤ max λmax(Q_{i,j}) + (hs² Dss + hθ² Dθθ) / 8`. -/
theorem dotProduct_mulVec_le_of_grid (h : TrigMatrix Q T Θ M₀ M₁) {a c k₀ k₁ D₀ D₁ m : ℝ}
    {n₀ n₁ : ℕ} (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hD₀ : 0 ≤ D₀)
    (hD₁ : 0 ≤ D₁)
    (hT : ∀ s ∈ Icc a (a + n₀ * k₀), ∀ θ ∈ Icc c (c + n₁ * k₁), ∑ i, ∑ j, T s θ i j ^ 2 ≤ D₀ ^ 2)
    (hΘ : ∀ s ∈ Icc a (a + n₀ * k₀), ∀ θ ∈ Icc c (c + n₁ * k₁), ∑ i, ∑ j, Θ s θ i j ^ 2 ≤ D₁ ^ 2)
    (x : ι → ℝ)
    (hv : ∀ i ≤ n₀, ∀ j ≤ n₁, x ⬝ᵥ Q (a + i * k₀) (c + j * k₁) *ᵥ x ≤ m * (x ⬝ᵥ x))
    {s θ : ℝ} (hs : s ∈ Icc a (a + n₀ * k₀)) (hθ : θ ∈ Icc c (c + n₁ * k₁)) :
    x ⬝ᵥ Q s θ *ᵥ x ≤ (m + (D₀ * k₀ ^ 2 + D₁ * k₁ ^ 2) / 8) * (x ⬝ᵥ x) := by
  obtain ⟨i, hi, j, hj, hsi, hθj, hcell⟩ := h.exists_cell hn₀ hn₁ hk₀ hk₁ hD₀ hD₁ hT hΘ hs hθ
  have e₀ : a + ((i + 1 : ℕ) : ℝ) * k₀ = a + i * k₀ + k₀ := by push_cast; ring
  have e₁ : c + ((j + 1 : ℕ) : ℝ) * k₁ = c + j * k₁ + k₁ := by push_cast; ring
  have h01 := hv i hi.le (j + 1) hj
  have h10 := hv (i + 1) hi j hj.le
  have h11 := hv (i + 1) hi (j + 1) hj
  rw [e₁] at h01 h11
  rw [e₀] at h10 h11
  have key := hcell.dotProduct_mulVec_le (by linarith) (by linarith) x (M := m)
    (hv i hi.le j hj.le) h01 h10 h11 hsi hθj
  rwa [show a + i * k₀ + k₀ - (a + i * k₀) = k₀ by ring,
    show c + j * k₁ + k₁ - (c + j * k₁) = k₁ by ring] at key

end TrigMatrix

end PDE.Analysis.Approximation
