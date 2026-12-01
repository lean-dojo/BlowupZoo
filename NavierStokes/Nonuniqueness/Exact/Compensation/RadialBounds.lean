/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Compensation.Bands
public import NavierStokes.Nonuniqueness.Exact.Compensation.RadialFirst
public import Upstream.PDEAtlas.Analysis.Approximation.MatrixComposition
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Bounds of the first radial derivative of an expansion, and its cell bound along `κ tan β`

## Motivation

Inside the ball the matrix of (4.71) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) is
`G(β, θ) + Q(κ tan β, θ)`. The estimate of Section 7.4 for the second term
(`MatrixCellBound.comp_const_mul_tan`) asks, on the image of a cell, for bounds of the
Frobenius norms of `∂tt Q`, of `∂θθ Q` and of the first derivative `∂t Q`. The samples on
radial bands (`Expansion.BandSamples`) bound the two second derivatives. Where does a bound of
`∂t Q` come from, and in which form do the three bounds enter the cell estimate?

## The idea

For an expansion in odd cosines the radial functions of `∂t Q` are `sin((2m+1) t)`, so `∂t Q`
vanishes at `t = 0`. Its derivative is `∂tt Q`. So the Frobenius norm of `∂t Q(t)` is at most
`t` times a bound `Γ` of the norm of `∂tt Q` on `[0, t]`. The proof is the mean value
inequality for a scalar function: fix the matrix `W = ∂t Q(t)`; the function
`τ ↦ ∑ W i j · ∂t Q(τ) i j` vanishes at `0`, equals `|W|²` at `t`, and has the derivative
`∑ W i j · ∂tt Q(τ) i j`, which is at most `|W| Γ` by Cauchy and Schwarz. Hence
`|W|² ≤ t |W| Γ`.

The bounds of the second derivatives on a band and on the plane are steps inside the proof of
the band estimate of `Bands.lean`; they are stated here on their own. With the three bounds,
the matrix `(β, θ) ↦ Q(κ tan β, θ)` has the hypotheses of the cell estimate on `[a, b] × [c, d]`.

## Main results

Staged for PDEAtlas:

* `PDE.Analysis.Approximation.sum_sum_mul_sq_le_sq_mul_sq` (all pairs of real families with two
  indices): Cauchy and Schwarz for double sums.
* `PDE.Analysis.Approximation.sum_sum_sq_sub_le_of_hasDerivAt` (all matrix functions of one
  variable whose entries have derivatives on `[a, b]`): the Frobenius norm of `F b - F a` is at
  most `(b - a) Γ` when the Frobenius norm of the derivative is at most `Γ` on `[a, b]`.

For expansions:

* `Expansion.normalizedEntry_radial_zero_of_signZero` (all expansions, every entry with a sine
  family in the radius): the entry vanishes at `t = 0`.
* `Expansion.hasDerivAt_radialFirst_normalizedMatrix`, `Expansion.of_deriv_normalizedMatrix_radial`
  (all expansions in odd cosines): `∂t` of the matrix of `radialFirst` is the matrix of
  `radialSecond`, and the first derivative that `TrigMatrix.matrixCellBound` carries is the
  matrix of `radialFirst`.
* `Expansion.frobenius_radialFirst_sub_le`, `Expansion.frobenius_radialFirst_le`,
  `Expansion.frobenius_radialFirst_le_of_le` (all expansions in odd cosines): the bounds
  `(b - a) Γ`, `t Γ` and `t₁ Γ` for `t ≤ t₁` of the Frobenius norm of `∂t Q`.
* `Expansion.frobenius_le_global_of_band_samples`, `Expansion.BandSamples.radialSecond_le`,
  `angularSecond_le`, `radialSecond_le_global`, `angularSecond_le_global` (all expansions): the
  bounds of `∂tt Q` and `∂θθ Q` on a band and on the plane from the samples.
* `Expansion.matrixCellBound_comp_tan` (all expansions in odd cosines, all `κ > 0`, all cells
  `[a, b] × [c, d]` with `0 ≤ a < b < π/2`): the hypotheses of the cell estimate for
  `(β, θ) ↦ Q(κ tan β, θ)` with the bound `F₂ (κ (1 + T²))² + F₁ κ (2T + 2T³)` in `β`.

## Relations

`Expansion.radialFirst`, `Expansion.deriv_normalizedMatrix_radial` are those of
`RadialFirst.lean`; `Expansion.trigMatrix` and `Expansion.exists_quadrant_frobenius_eq` those of
`Calculus.lean`; `Expansion.frobenius_le_of_band_samples` and `Expansion.BandSamples` those of
`Bands.lean`. `TrigMatrix.matrixCellBound` (`MatrixRectangle.lean`) and
`MatrixCellBound.comp_const_mul_tan` (`MatrixComposition.lean`) give the cell bound. The mean
value inequality is Mathlib's `norm_image_sub_le_of_norm_deriv_le_segment'` for a real
function, and the Cauchy and Schwarz step is `Finset.sum_mul_sq_le_sq_mul_sq`, as inside
`sum_sum_sq_mul_add_mul_le` and SymLean's `abs_quadForm_le_of_frobenius`. The users are
`November.Bands.q_radialFirst_le` (`../../ExactCert/Compensation/Derivatives.lean`) and the
certificate of (4.71) in the ball: `November.Strain.le_form_model_add_of_rectangle`
(`../../ExactCert/Strain/Inner.lean`) uses `matrixCellBound_comp_tan` on every rectangle of
the mesh of `Q`.

## What stays open

No bound is computed here. For the even radial families the first derivative is not an
expansion of the same size and is not treated. The bound `t Γ` uses one bound of `∂tt Q` on all
of `[0, t]`; `frobenius_radialFirst_sub_le` allows a sum over bands, which is not stated.
-/

@[expose] public section

/-! ### Staged for PDEAtlas: the mean value inequality in the Frobenius norm -/

namespace PDE.Analysis.Approximation

open Set Finset

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- **Cauchy and Schwarz for double sums**: `(∑ A i j · B i j)² ≤ (∑ A i j ²) (∑ B i j ²)` for
two real families with two indices. It is `Finset.sum_mul_sq_le_sq_mul_sq` over the pairs of
indices. PDEAtlas has the case `B i j = y i · z j` (`PDE.Analysis.Matrix.sq_sum_sum_mul_le`). -/
theorem sum_sum_mul_sq_le_sq_mul_sq (A B : ι → ι' → ℝ) :
    (∑ i, ∑ j, A i j * B i j) ^ 2 ≤ (∑ i, ∑ j, A i j ^ 2) * ∑ i, ∑ j, B i j ^ 2 := by
  -- the two lines of `sum_sum_sq_mul_add_mul_le` (MatrixComposition.lean), and of PDEAtlas's
  -- `sq_sum_sum_mul_le` (PDE/Analysis/Matrix/CenterCertificates.lean), for two index types
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (ι × ι')))
    (f := fun k ↦ A k.1 k.2) (g := fun k ↦ B k.1 k.2)
  simp only [← Finset.univ_product_univ, Finset.sum_product] at hcs
  exact hcs

/-- A nonnegative number that is at most its square root times `c` is at most `c ^ 2`. -/
private theorem le_sq_of_le_sqrt_mul {N c : ℝ} (hN : 0 ≤ N) (h : N ≤ Real.sqrt N * c) :
    N ≤ c ^ 2 := by
  have hs : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN
  have key : c ^ 2 - N =
      (c - Real.sqrt N) ^ 2 + 2 * (Real.sqrt N * c - N) + (N - Real.sqrt N ^ 2) := by ring
  linarith [sq_nonneg (c - Real.sqrt N)]

/-- **The mean value inequality in the Frobenius norm.** Let every entry of a matrix function
`F` of one real variable have the derivative `F'` at the points of `[a, b]`, and let the
Frobenius norm of `F'` be at most `Γ` there. Then the Frobenius norm of `F b - F a` is at most
`(b - a) Γ`.

With `W = F b - F a`, the scalar function `z ↦ ∑ W i j · F z i j` grows by `|W|²` from `a` to
`b`, and its derivative `∑ W i j · F' i j` is at most `|W| Γ` by Cauchy and Schwarz. The mean
value inequality gives `|W|² ≤ |W| Γ (b - a)`. -/
theorem sum_sum_sq_sub_le_of_hasDerivAt {F F' : ℝ → Matrix ι ι' ℝ} {a b Γ : ℝ} (hab : a ≤ b)
    (hF : ∀ i j, ∀ τ ∈ Icc a b, HasDerivAt (fun z ↦ F z i j) (F' τ i j) τ) (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ τ ∈ Icc a b, ∑ i, ∑ j, F' τ i j ^ 2 ≤ Γ ^ 2) :
    ∑ i, ∑ j, (F b i j - F a i j) ^ 2 ≤ ((b - a) * Γ) ^ 2 := by
  have hN0 : 0 ≤ ∑ i, ∑ j, (F b i j - F a i j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  -- the scalar function `z ↦ ∑ W i j · F z i j` and its derivative
  -- (the pattern of `MatrixCellBound.abs_quadForm_sub_bilinearInterpolant_le`)
  have hder : ∀ τ ∈ Icc a b, HasDerivAt (fun z ↦ ∑ i, ∑ j, (F b i j - F a i j) * F z i j)
      (∑ i, ∑ j, (F b i j - F a i j) * F' τ i j) τ := fun τ hτ ↦
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hF i j τ hτ).const_mul (F b i j - F a i j)
  -- Cauchy and Schwarz: the derivative is at most `|W| Γ`
  have hbound : ∀ τ ∈ Ico a b, ‖∑ i, ∑ j, (F b i j - F a i j) * F' τ i j‖ ≤
      Real.sqrt (∑ i, ∑ j, (F b i j - F a i j) ^ 2) * Γ := fun τ hτ ↦ by
    have hcs : (∑ i, ∑ j, (F b i j - F a i j) * F' τ i j) ^ 2 ≤
        (∑ i, ∑ j, (F b i j - F a i j) ^ 2) * ∑ i, ∑ j, F' τ i j ^ 2 :=
      sum_sum_mul_sq_le_sq_mul_sq (fun i j ↦ F b i j - F a i j) (fun i j ↦ F' τ i j)
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hΓ0)
    -- `mul_pow` rewrites the right side `(√N * Γ) ^ 2`, the only square of a product
    rw [mul_pow, Real.sq_sqrt hN0]
    exact hcs.trans (mul_le_mul_of_nonneg_left (hΓ τ (Ico_subset_Icc_self hτ)) hN0)
  -- the mean value inequality on `[a, b]`
  -- the two named arguments; the tree uses the lemma without them
  -- (BoussinesqBlowup/Boundary/Stability/NonlinearTables.lean)
  have hmv : ‖(∑ i, ∑ j, (F b i j - F a i j) * F b i j) -
      ∑ i, ∑ j, (F b i j - F a i j) * F a i j‖ ≤
      Real.sqrt (∑ i, ∑ j, (F b i j - F a i j) ^ 2) * Γ * (b - a) :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun z ↦ ∑ i, ∑ j, (F b i j - F a i j) * F z i j)
      (f' := fun τ ↦ ∑ i, ∑ j, (F b i j - F a i j) * F' τ i j)
      (fun τ hτ ↦ (hder τ hτ).hasDerivWithinAt) hbound b ⟨hab, le_rfl⟩
  -- the growth of the scalar function is `|W|²`
  -- the two rewrites with `← Finset.sum_sub_distrib`, the outer and the inner sum
  have hsum : (∑ i, ∑ j, (F b i j - F a i j) * F b i j) -
      ∑ i, ∑ j, (F b i j - F a i j) * F a i j = ∑ i, ∑ j, (F b i j - F a i j) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, Real.norm_eq_abs, abs_of_nonneg hN0] at hmv
  exact le_sq_of_le_sqrt_mul hN0 (hmv.trans_eq (by ring))

end PDE.Analysis.Approximation

/-! ### Expansions -/

namespace NavierStokes.Nonuniqueness.Exact

open NavierStokes.SpectralProfile PDE.Analysis PDE.Analysis.Approximation Finset Set

namespace Expansion

variable {M L : ℕ} (E : Expansion M L)

/-! ### The first radial derivative of an expansion in odd cosines -/

/-- **Dirichlet condition at the centre `t = 0`** for an entry with a sine family in the
radius: every radial function vanishes at `0`. It is the twin at `t = 0` of
`normalizedEntry_end`. -/
theorem normalizedEntry_radial_zero_of_signZero {slot : Fin 6}
    (h : (E.radial slot).signZero = -1) (θ : ℝ) : E.normalizedEntry slot 0 θ = 0 := by
  -- the proof of `normalizedEntry_end` (Expansion.lean) with the other end
  simp only [normalizedEntry, TrigFamily.mode_zero_of_signZero h, mul_zero, zero_mul,
    Finset.sum_const_zero]

/-- The matrix of `radialFirst` vanishes at `t = 0`, for every expansion: the radial family of
`radialFirst` is `sin((2m+1) t)`. -/
theorem radialFirst_normalizedMatrix_zero (θ : ℝ) (i j : Fin 3) :
    E.radialFirst.normalizedMatrix 0 θ i j = 0 := by
  -- `rfl` proves `(E.radialFirst.radial s).signZero = -1` (the family is `.sinOdd` by definition),
  -- as `rfl` does in `compensation_radial_neumann` (November.lean)
  have h : ∀ s : Fin 6, E.radialFirst.normalizedEntry s 0 θ = 0 := fun s ↦
    E.radialFirst.normalizedEntry_radial_zero_of_signZero (slot := s) rfl θ
  -- as `deriv_normalizedMatrix_radial` (RadialFirst.lean)
  fin_cases i <;> fin_cases j <;> exact h _

/-- **The radial derivative of the matrix of `radialFirst`** of an expansion in odd cosines is
the matrix of `radialSecond`, entry by entry and at every point. The entry of `radialFirst` is
the derivative of the entry of the matrix (`deriv_normalizedMatrix_radial`), which is a
trigonometric sum, and its derivative is the second derivative of `Expansion.trigMatrix`. -/
theorem hasDerivAt_radialFirst_normalizedMatrix (hrad : ∀ s, E.radial s = .cosOdd)
    (i j : Fin 3) (t θ : ℝ) :
    HasDerivAt (fun z ↦ E.radialFirst.normalizedMatrix z θ i j)
      (E.radialSecond.normalizedMatrix t θ i j) t := by
  have e : deriv (fun z ↦ E.normalizedMatrix z θ i j) =
      fun z ↦ E.radialFirst.normalizedMatrix z θ i j :=
    funext fun z ↦ E.deriv_normalizedMatrix_radial hrad i j z θ
  -- as the field `derivSS` of `TrigMatrix.matrixCellBound` (MatrixRectangle.lean)
  have hd := (differentiable_of_mem_trigSums
    (deriv_mem_trigSums (E.trigMatrix.mem₀ i j θ)) t).hasDerivAt
  -- the second rewrite, of the function `deriv fun z ↦ …` by `e`; the first must come first, since
  -- `e` would also rewrite inside the value `deriv (deriv …) t`
  rw [E.trigMatrix.deriv₀ i j t θ, e] at hd
  exact hd

/-- **The first derivative that `TrigMatrix.matrixCellBound` carries.** For a matrix `Q` of
trigonometric sums the cell bound of `TrigMatrix.matrixCellBound` has the first derivative
`fun s θ ↦ Matrix.of fun i j ↦ deriv (fun z ↦ Q z θ i j) s`. For the matrix of an expansion in
odd cosines this is the matrix of `radialFirst`. -/
theorem of_deriv_normalizedMatrix_radial (hrad : ∀ s, E.radial s = .cosOdd) (t θ : ℝ) :
    (Matrix.of fun (i j : Fin 3) ↦ deriv (fun z ↦ E.normalizedMatrix z θ i j) t) =
      E.radialFirst.normalizedMatrix t θ := by
  ext i j  -- leaves `Matrix.of _ i j = E.radialFirst.normalizedMatrix t θ i j`
  rw [Matrix.of_apply]
  exact E.deriv_normalizedMatrix_radial hrad i j t θ

/-- **The increment of the first radial derivative.** For an expansion in odd cosines, if the
Frobenius norm of the matrix of `radialSecond` is at most `Γ` on `[a, b]` at the angle `θ`,
then the Frobenius norm of the increment of the matrix of `radialFirst` from `a` to `b` is at
most `(b - a) Γ`. It is the mean value inequality in the Frobenius norm. -/
theorem frobenius_radialFirst_sub_le (hrad : ∀ s, E.radial s = .cosOdd) {Γ a b : ℝ}
    (hab : a ≤ b) (hΓ0 : 0 ≤ Γ) (θ : ℝ)
    (hΓ : ∀ τ ∈ Icc a b, ∑ i, ∑ j, E.radialSecond.normalizedMatrix τ θ i j ^ 2 ≤ Γ ^ 2) :
    ∑ i, ∑ j, (E.radialFirst.normalizedMatrix b θ i j -
      E.radialFirst.normalizedMatrix a θ i j) ^ 2 ≤ ((b - a) * Γ) ^ 2 :=
  -- the statement and the hypotheses agree with the general ones up to `beta`
  sum_sum_sq_sub_le_of_hasDerivAt (F := fun z ↦ E.radialFirst.normalizedMatrix z θ)
    (F' := fun z ↦ E.radialSecond.normalizedMatrix z θ) hab
    (fun i j τ _ ↦ E.hasDerivAt_radialFirst_normalizedMatrix hrad i j τ θ) hΓ0 hΓ

/-- **The first radial derivative from a bound of the second.** For an expansion in odd
cosines, if the Frobenius norm of the matrix of `radialSecond` is at most `Γ` everywhere, then
the Frobenius norm of the matrix of `radialFirst` at `t ≥ 0` is at most `t Γ`. The first
derivative vanishes at `t = 0`, and `frobenius_radialFirst_sub_le` bounds its increment on
`[0, t]`. -/
theorem frobenius_radialFirst_le (hrad : ∀ s, E.radial s = .cosOdd) {Γ : ℝ} (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ t θ, ∑ i, ∑ j, E.radialSecond.normalizedMatrix t θ i j ^ 2 ≤ Γ ^ 2) {t : ℝ}
    (ht : 0 ≤ t) (θ : ℝ) :
    ∑ i, ∑ j, E.radialFirst.normalizedMatrix t θ i j ^ 2 ≤ (t * Γ) ^ 2 := by
  have h := E.frobenius_radialFirst_sub_le hrad ht hΓ0 θ fun τ _ ↦ hΓ τ θ
  -- `h` is `∑ i, ∑ j, (⋯ t θ i j - ⋯ 0 θ i j) ^ 2 ≤ ((t - 0) * Γ) ^ 2`
  simpa only [E.radialFirst_normalizedMatrix_zero, sub_zero] using h

/-- The bound of `frobenius_radialFirst_le` on `[0, t₁]`: the Frobenius norm of the matrix of
`radialFirst` at `0 ≤ t ≤ t₁` is at most `t₁ Γ`. This is the form of the hypothesis `hF₁` of
`matrixCellBound_comp_tan`, with `t₁ = κ tan b`. -/
theorem frobenius_radialFirst_le_of_le (hrad : ∀ s, E.radial s = .cosOdd) {Γ : ℝ}
    (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ t θ, ∑ i, ∑ j, E.radialSecond.normalizedMatrix t θ i j ^ 2 ≤ Γ ^ 2) {t t₁ : ℝ}
    (ht : 0 ≤ t) (ht₁ : t ≤ t₁) (θ : ℝ) :
    ∑ i, ∑ j, E.radialFirst.normalizedMatrix t θ i j ^ 2 ≤ (t₁ * Γ) ^ 2 :=
  (E.frobenius_radialFirst_le hrad hΓ0 hΓ ht θ).trans
    (pow_le_pow_left₀ (mul_nonneg ht hΓ0) (mul_le_mul_of_nonneg_right ht₁ hΓ0) 2)

/-! ### The second derivatives from the samples on bands -/

/-- **The Frobenius norm on the plane from the samples on bands.** Under the hypotheses of
`frobenius_le_of_band_samples` the Frobenius norm of the matrix of an expansion is at most `Γ`
at every point of the plane. The quarter square carries every value of the norm, every point of
it lies in a band, and on the band the norm is at most `S(b) + κ Γ ≤ Γ`. -/
theorem frobenius_le_global_of_band_samples {B r N₁ : ℕ} (hB : 0 < B) (hr : 0 < r)
    (hN₁ : 0 < N₁) {h₀ h₁ : ℝ} (hh₀ : ((B * r : ℕ) : ℝ) * h₀ = Real.pi / 2)
    (hh₁ : (N₁ : ℝ) * h₁ = Real.pi / 2) {κ Γ : ℝ}
    (hκ : ((2 * M * h₀) ^ 2 + (2 * L * h₁) ^ 2) / 8 ≤ κ) (hκ1 : κ < 1) {S : ℕ → ℝ}
    (hS : ∀ b < B, 0 ≤ S b)
    (hE : ∀ b < B, ∀ i ≤ r, ∀ j ≤ N₁,
      ∑ i', ∑ j', E.normalizedMatrix (((b * r + i : ℕ) : ℝ) * h₀) (j * h₁) i' j' ^ 2 ≤ S b ^ 2)
    (hΓ : ∀ b < B, S b ≤ (1 - κ) * Γ) (t θ : ℝ) :
    ∑ i, ∑ j, E.normalizedMatrix t θ i j ^ 2 ≤ Γ ^ 2 := by
  obtain ⟨t', ht', θ', hθ', e⟩ := E.exists_quadrant_frobenius_eq t θ
  rw [e]
  -- the next lines are those of `BandSamples.exists_band_bounds` (Bands.lean)
  have hpos₀ : 0 < h₀ := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (B * r)) (not_lt.mp h)
    linarith [Real.pi_pos]
  have hw : 0 < (r : ℝ) * h₀ := mul_pos (Nat.cast_pos.mpr hr) hpos₀
  have hΓ0 : 0 ≤ Γ :=
    nonneg_of_mul_nonneg_right ((hS 0 hB).trans (hΓ 0 hB)) (sub_pos.mpr hκ1)
  have hκ0 : 0 ≤ κ := le_trans (by positivity) hκ
  have hBw : (0 : ℝ) + B * (r * h₀) = Real.pi / 2 := by
    rw [zero_add, ← hh₀]
    push_cast
    ring
  obtain ⟨b, hb, htb⟩ := exists_uniform_cell (x₀ := 0) (x := t') hB hw (by rw [hBw]; exact ht')
  have h1 := E.frobenius_le_of_band_samples hB hr hN₁ hh₀ hh₁ hκ hκ1 hS hE hΓ hb
    (s := t') (θ := θ') ⟨by linarith [htb.1], by linarith [htb.2]⟩ hθ'
  refine h1.trans (pow_le_pow_left₀ (add_nonneg (hS b hb) (mul_nonneg hκ0 hΓ0)) ?_ 2)
  -- `S b + κ Γ ≤ Γ` from `S b ≤ (1 - κ) Γ`; `linarith` multiplies the product out, as it
  -- does in Bands.lean
  linarith [hΓ b hb]

variable {E} in
/-- **The second radial derivative on a band**, from the samples: on the band `b` the Frobenius
norm of the matrix of `radialSecond` is at most `S₀(b) + κ Γ₀`. It is
`frobenius_le_of_band_samples` for `radialSecond` with the fields of `BandSamples`. -/
theorem BandSamples.radialSecond_le {B r N₁ : ℕ} {h₀ h₁ κ Γ₀ Γ₁ : ℝ} {S₀ S₁ : ℕ → ℝ}
    (hs : E.BandSamples B r N₁ h₀ h₁ κ Γ₀ Γ₁ S₀ S₁) {b : ℕ} (hb : b < B) {t θ : ℝ}
    (ht : t ∈ Icc ((b : ℝ) * (r * h₀)) (b * (r * h₀) + r * h₀))
    (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    ∑ i, ∑ j, E.radialSecond.normalizedMatrix t θ i j ^ 2 ≤ (S₀ b + κ * Γ₀) ^ 2 :=
  E.radialSecond.frobenius_le_of_band_samples hs.bands hs.cells hs.angularCells hs.radialStep
    hs.angularStep hs.factor hs.factor_lt hs.nonneg₀ hs.radial hs.global₀ hb ht hθ

variable {E} in
/-- **The second angular derivative on a band**, from the samples: on the band `b` the
Frobenius norm of the matrix of `angularSecond` is at most `S₁(b) + κ Γ₁`. -/
theorem BandSamples.angularSecond_le {B r N₁ : ℕ} {h₀ h₁ κ Γ₀ Γ₁ : ℝ} {S₀ S₁ : ℕ → ℝ}
    (hs : E.BandSamples B r N₁ h₀ h₁ κ Γ₀ Γ₁ S₀ S₁) {b : ℕ} (hb : b < B) {t θ : ℝ}
    (ht : t ∈ Icc ((b : ℝ) * (r * h₀)) (b * (r * h₀) + r * h₀))
    (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    ∑ i, ∑ j, E.angularSecond.normalizedMatrix t θ i j ^ 2 ≤ (S₁ b + κ * Γ₁) ^ 2 :=
  E.angularSecond.frobenius_le_of_band_samples hs.bands hs.cells hs.angularCells hs.radialStep
    hs.angularStep hs.factor hs.factor_lt hs.nonneg₁ hs.angular hs.global₁ hb ht hθ

variable {E} in
/-- **The second radial derivative on the plane**, from the samples: the Frobenius norm of the
matrix of `radialSecond` is at most `Γ₀` at every point. -/
theorem BandSamples.radialSecond_le_global {B r N₁ : ℕ} {h₀ h₁ κ Γ₀ Γ₁ : ℝ} {S₀ S₁ : ℕ → ℝ}
    (hs : E.BandSamples B r N₁ h₀ h₁ κ Γ₀ Γ₁ S₀ S₁) (t θ : ℝ) :
    ∑ i, ∑ j, E.radialSecond.normalizedMatrix t θ i j ^ 2 ≤ Γ₀ ^ 2 :=
  E.radialSecond.frobenius_le_global_of_band_samples hs.bands hs.cells hs.angularCells
    hs.radialStep hs.angularStep hs.factor hs.factor_lt hs.nonneg₀ hs.radial hs.global₀ t θ

variable {E} in
/-- **The second angular derivative on the plane**, from the samples: the Frobenius norm of the
matrix of `angularSecond` is at most `Γ₁` at every point. -/
theorem BandSamples.angularSecond_le_global {B r N₁ : ℕ} {h₀ h₁ κ Γ₀ Γ₁ : ℝ} {S₀ S₁ : ℕ → ℝ}
    (hs : E.BandSamples B r N₁ h₀ h₁ κ Γ₀ Γ₁ S₀ S₁) (t θ : ℝ) :
    ∑ i, ∑ j, E.angularSecond.normalizedMatrix t θ i j ^ 2 ≤ Γ₁ ^ 2 :=
  E.angularSecond.frobenius_le_global_of_band_samples hs.bands hs.cells hs.angularCells
    hs.radialStep hs.angularStep hs.factor hs.factor_lt hs.nonneg₁ hs.angular hs.global₁ t θ

/-! ### The cell bound of the matrix of an expansion along `κ tan β` -/

/-- **The hypotheses of the cell estimate for `(β, θ) ↦ Q(κ tan β, θ)`.** Let `Q` be the matrix
of an expansion in odd cosines, `0 < κ`, `0 ≤ a < b < π/2` and `tan b ≤ T`. On the image
`[κ tan a, κ tan b] × [c, d]` of the cell let the Frobenius norms of the matrices of
`radialSecond`, `radialFirst` and `angularSecond` be at most `F₂`, `F₁` and `E₁`. Then
`(β, θ) ↦ Q(κ tan β, θ)` satisfies `MatrixCellBound` on `[a, b] × [c, d]` with the bounds
`F₂ (κ (1 + T²))² + F₁ κ (2T + 2T³)` and `E₁`, for some matrices of derivatives.

`TrigMatrix.matrixCellBound` gives the cell bound of `Q` on the image, with the first
derivative `Matrix.of fun i j ↦ deriv (fun z ↦ Q z θ i j) t`, which is the matrix of
`radialFirst` (`deriv_normalizedMatrix_radial`), and `MatrixCellBound.comp_const_mul_tan`
carries it along `κ tan`. -/
theorem matrixCellBound_comp_tan (hrad : ∀ s, E.radial s = .cosOdd)
    {κ T a b c d F₂ F₁ E₁ : ℝ} (hκ : 0 < κ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b < Real.pi / 2) (hT : Real.tan b ≤ T)
    (hF₂ : ∀ t ∈ Icc (κ * Real.tan a) (κ * Real.tan b), ∀ θ ∈ Icc c d,
      ∑ i, ∑ j, E.radialSecond.normalizedMatrix t θ i j ^ 2 ≤ F₂ ^ 2)
    (hF₁ : ∀ t ∈ Icc (κ * Real.tan a) (κ * Real.tan b), ∀ θ ∈ Icc c d,
      ∑ i, ∑ j, E.radialFirst.normalizedMatrix t θ i j ^ 2 ≤ F₁ ^ 2)
    (hE₁ : ∀ t ∈ Icc (κ * Real.tan a) (κ * Real.tan b), ∀ θ ∈ Icc c d,
      ∑ i, ∑ j, E.angularSecond.normalizedMatrix t θ i j ^ 2 ≤ E₁ ^ 2)
    (hF₂0 : 0 ≤ F₂) (hF₁0 : 0 ≤ F₁) (hE₁0 : 0 ≤ E₁) :
    ∃ Qs Qss Qθ Qθθ : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      MatrixCellBound (fun β θ ↦ E.normalizedMatrix (κ * Real.tan β) θ) Qs Qss Qθ Qθθ a b c d
        (F₂ * (κ * (1 + T ^ 2)) ^ 2 + F₁ * (κ * (2 * T + 2 * T ^ 3))) E₁ := by
  -- as in `TrigMatrix.le_dotProduct_mulVec_add_comp_tan_of_grid` (MatrixComposition.lean)
  have cS := E.trigMatrix.matrixCellBound (a := κ * Real.tan a) (b := κ * Real.tan b)
    (c := c) (d := d) hF₂0 hE₁0 hF₂ hE₁
  -- the bound of the first derivative that `cS` carries
  have h₁ : ∀ θ ∈ Icc c d, ∀ t ∈ Ioo (κ * Real.tan a) (κ * Real.tan b),
      ∑ i, ∑ j, (Matrix.of fun (i j : Fin 3) ↦
        deriv (fun z ↦ E.normalizedMatrix z θ i j) t) i j ^ 2 ≤ F₁ ^ 2 := by
    intro θ hθ t ht
    -- the two rewrites under the sums
    simp only [Matrix.of_apply, E.deriv_normalizedMatrix_radial hrad]
    exact hF₁ t (Ioo_subset_Icc_self ht) θ hθ
  exact ⟨_, _, _, _, cS.comp_const_mul_tan hκ ha hab hb hT h₁ hF₁0⟩

end Expansion

end NavierStokes.Nonuniqueness.Exact
