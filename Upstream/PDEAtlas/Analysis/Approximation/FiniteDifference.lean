/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import PDE.Analysis.Approximation.CellBounds
public import PDE.Analysis.Approximation.UniformGrid

/-!
# Centred finite differences bound derivatives

## Motivation

Given the values of a function on a uniform grid and a bound of its derivative of order `m + 2`,
how large can its derivative of order `m` be between the grid points?

## The idea

The centred difference of order `m` with step `h` is
`D_h^m f(c) = h⁻ᵐ ∑_{j ≤ m} (-1)^(m - j) C(m, j) f(c + (j - m/2) h)`. It is an average of
`f⁽ᵐ⁾` over the stencil `[c - m h / 2, c + m h / 2]`, with mean displacement zero and second
moment `m h² / 12`, so it differs from `f⁽ᵐ⁾(c)` by at most `(m h² / 24) sup |f⁽ᵐ⁺²⁾|`.

We prove this without the integral. A difference of order `m + 1` is a difference of order `m`
of the first difference `Δ_h f`. The first difference of `f⁽ᵐ⁾` across a cell differs from `h`
times `f⁽ᵐ⁺¹⁾` at the midpoint by at most `(h³ / 24) sup |f⁽ᵐ⁺³⁾|`. This is the midpoint rule,
and it follows from the bound `B t²` of a second difference with step `t`. The top derivative of
`Δ_h f` is at most `h sup |f⁽ᵐ⁺³⁾|` by the mean value inequality. Induction on `m` adds the two
errors, and the constant grows by `1 / 24` at each order.

Between two neighbouring stencil centres the derivative `f⁽ᵐ⁾` is at most its values at the two
centres plus `(h² / 8) sup |f⁽ᵐ⁺²⁾|`. Replacing the two values by the two differences costs
`m h² / 24` more. Together: `|f⁽ᵐ⁾| ≤ max |D_h^m f| + ((m + 3) / 24) h² sup |f⁽ᵐ⁺²⁾|`. For a
function of two variables the same bound holds on each grid line of the second variable, and one
more interpolation across the grid lines adds `(h₁² / 8) sup |∂_y² ∂_x^m f|`.

The derivatives are given as a chain `F 0 = f, F 1, F 2, ...` with `F (k + 1)` the derivative
of `F k` at every point of the stencil. Only the existence and a bound of the last derivative
`F (m + 2)` are used, not its continuity.

## Main results

* `abs_centralDiff_sub_le` (all orders `m`, all steps `h > 0`, all chains):
  `|D_h^m f(c) - f⁽ᵐ⁾(c)| ≤ (m h² / 24) B` when `|f⁽ᵐ⁺²⁾| ≤ B` on the stencil.
  `abs_centralDiff_sub_iteratedDeriv_le` is the same for a function of class `C^(m+2)`.
* `abs_fwdDiff_iter_sub_le` (all `m`, all `h ≥ 0`): the same bound for the iterated forward
  difference of Mathlib, at the centre `x + m h / 2` of its stencil.
* `abs_sub_sub_mul_deriv_le` (all `h ≥ 0`): the case of one cell,
  `|g(c + h/2) - g(c - h/2) - h g'(c)| ≤ (h³ / 24) sup |g'''|`.
* `abs_le_of_centralDiff_cell`, `abs_le_of_centralDiff_grid` (all `m`, all `h > 0`): between
  stencil centres, `|f⁽ᵐ⁾| ≤ S + ((m + 3) / 24) h² B` when the differences at the centres are at
  most `S`.
* `abs_le_of_centralDiff_cell₂`, `abs_le_of_centralDiff_grid₂` (all `m`, two variables): on a
  cell of a tensor grid, `|∂_x^m f| ≤ S + ((m + 3) / 24) h₀² B₀ + (h₁² / 8) B₁`.
* `abs_le_of_abs_le_gridLines` (all uniform grids): a bound at the grid points and a bound `B₁`
  of the second derivative give the bound plus `(h₁² / 8) B₁` on the interval.

## Relations

`centralDiff` is the iterated forward difference `fwdDiff h` of Mathlib, started at the leftmost
sample and divided by `h ^ m` (`centralDiff_eq_fwdDiff_iter`). The second difference bound comes
from `abs_sub_linearInterpolant_le`, the bounds between two centres from
`abs_le_of_abs_endpoint_le`, and the cell of a uniform grid from `exists_uniform_unit_cell`
(`exists_uniform_cell`). `abs_sub_sub_mul_deriv_le` is the midpoint rule for `g'` with the
constant of `CAS.Continuum.norm_integral_sub_midpointRule_valueOn_le`. That theorem asks for a
function of class `C²`, here the third derivative of `g` only has to exist and to be bounded.

The module `FrequencyClosure` replaces the bounds `B` by Bernstein's inequality,
`FiniteDifferenceMeanValue` proves the weaker bound that comes from mean value points, and
`DerivativePadding` runs the bound of this module from two high orders down to order zero.

The statements follow the note `docs/technical_notes/matrix_func.md`, lines 288 to 384, of the
code of Hou, Wang and Yang for arXiv:2509.25116v3 (commit `1e20aa4`). The routine
`estimate_Wk∞_norm` of `src/Matrix_Func.jl` uses `(m + 3) h₀² / 24` and `h₁² / 8`. The paper
itself prints a different argument (Section 7.3, p. 67), which is in `FiniteDifferenceMeanValue`.

## What stays open

The constant `(m + 3) / 24` is attained by a concave quadratic derivative of order `m`, as the
note says. This is not proved here. The chains are real valued. A chain with values in a normed
space reduces to this case by continuous linear functionals, and that reduction is not written.
A chain that exists only on an open set containing the stencil is covered, because the
hypotheses are asked on the stencil only.
-/

@[expose] public noncomputable section

namespace PDE.Analysis.Approximation

open Set

/-! ### The centred difference -/

/-- The centred difference of order `m` with step `h` at the centre `c`:
`D_h^m f(c) = h⁻ᵐ ∑_{j = 0}^{m} (-1)^(m - j) C(m, j) f(c + (j - m / 2) h)`.
The samples are `c - m h / 2, c - m h / 2 + h, ..., c + m h / 2`. For odd `m` the centre lies
half a step between two samples. -/
def centralDiff (h : ℝ) (m : ℕ) (f : ℝ → ℝ) (c : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (m + 1),
    (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * f (c + ((j : ℝ) - (m : ℝ) / 2) * h)) / h ^ m

/-- The centred difference of order `m` is the `m`-fold forward difference `fwdDiff h` of
Mathlib, started at the leftmost sample `c - m h / 2` and divided by `h ^ m`. -/
theorem centralDiff_eq_fwdDiff_iter (h : ℝ) (m : ℕ) (f : ℝ → ℝ) (c : ℝ) :
    centralDiff h m f c = (fwdDiff h)^[m] f (c - m * h / 2) / h ^ m := by
  rw [fwdDiff_iter_eq_sum_shift, centralDiff]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoef : (((-1 : ℤ) ^ (m - j) * (m.choose j : ℤ) : ℤ) : ℝ) =
      (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) := by simp
  rw [zsmul_eq_mul, nsmul_eq_mul, hcoef,
    show c + ((j : ℝ) - (m : ℝ) / 2) * h = c - m * h / 2 + j * h by ring]

/-- The difference of order zero is the value: `D_h^0 f(c) = f(c)`. -/
@[simp]
theorem centralDiff_zero (h : ℝ) (f : ℝ → ℝ) (c : ℝ) : centralDiff h 0 f c = f c := by
  simp [centralDiff_eq_fwdDiff_iter]

/-- The difference of order one is the centred difference quotient:
`D_h^1 f(c) = (f(c + h / 2) - f(c - h / 2)) / h`. -/
theorem centralDiff_one (h : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    centralDiff h 1 f c = (f (c + h / 2) - f (c - h / 2)) / h := by
  rw [centralDiff_eq_fwdDiff_iter, Function.iterate_one, pow_one, Nat.cast_one, one_mul]
  change (f (c - h / 2 + h) - f (c - h / 2)) / h = (f (c + h / 2) - f (c - h / 2)) / h
  rw [show c - h / 2 + h = c + h / 2 by ring]

/-! ### One cell: the midpoint rule without the integral -/

/-- If `ψ 0 = 0` and `|ψ'| ≤ K t²` on `[0, T]`, then `|ψ| ≤ (K / 3) t³` on `[0, T]`. -/
private theorem abs_le_cube_of_abs_deriv_le_sq {ψ ψ' : ℝ → ℝ} {T K : ℝ}
    (hψ : ∀ t ∈ Icc 0 T, HasDerivAt ψ (ψ' t) t) (h0 : ψ 0 = 0)
    (hK : ∀ t ∈ Icc 0 T, |ψ' t| ≤ K * t ^ 2) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |ψ t| ≤ K / 3 * t ^ 3 := by
  have hB : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ K / 3 * s ^ 3) (K * s ^ 2) s := fun s ↦ by
    convert (hasDerivAt_pow 3 s).const_mul (K / 3) using 1
    ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := ψ) (f' := ψ') (a := 0)
    (b := T) (B := fun s ↦ K / 3 * s ^ 3) (B' := fun s ↦ K * s ^ 2)
    (fun s hs ↦ (hψ s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hψ s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (by simp [h0]) hB
    (fun s hs ↦ (Real.norm_eq_abs _).trans_le (hK s (Ico_subset_Icc_self hs))) ht
  exact (Real.norm_eq_abs _).symm.trans_le h

/-- **One cell.** Let `g` have the derivatives `g'`, `g''`, `g'''` at every point of
`[c - h / 2, c + h / 2]`, with `|g'''| ≤ B` there. Then the increment of `g` across the cell is
`h g'(c)` up to `(h³ / 24) B`:
`|g(c + h / 2) - g(c - h / 2) - h g'(c)| ≤ (h³ / 24) B`.

This is the error of the midpoint rule for `g'`, and the constant is attained by a cubic. It is
the step from order `m` to order `m + 1` in `abs_fwdDiff_iter_sub_le`.

The function `ψ(t) = g(c + t) - g(c - t) - 2 t g'(c)` vanishes at `0`, and its derivative is the
second difference `g'(c + t) + g'(c - t) - 2 g'(c)`, at most `B t²` by the error of linear
interpolation at the midpoint (`abs_sub_linearInterpolant_le`). One integration gives
`|ψ(t)| ≤ B t³ / 3`, and `t = h / 2` is the claim. -/
theorem abs_sub_sub_mul_deriv_le {g g' g'' g''' : ℝ → ℝ} {c h B : ℝ} (hh : 0 ≤ h)
    (hg : ∀ y ∈ Icc (c - h / 2) (c + h / 2), HasDerivAt g (g' y) y)
    (hg' : ∀ y ∈ Icc (c - h / 2) (c + h / 2), HasDerivAt g' (g'' y) y)
    (hg'' : ∀ y ∈ Icc (c - h / 2) (c + h / 2), HasDerivAt g'' (g''' y) y)
    (hB : ∀ y ∈ Icc (c - h / 2) (c + h / 2), |g''' y| ≤ B) :
    |g (c + h / 2) - g (c - h / 2) - h * g' c| ≤ h ^ 3 / 24 * B := by
  -- the derivative of `ψ t = g (c + t) - g (c - t) - t (2 g' c)`
  have hψ : ∀ t ∈ Icc 0 (h / 2), HasDerivAt (fun s ↦ g (c + s) - g (c - s) - s * (2 * g' c))
      (g' (c + t) - -g' (c - t) - 2 * g' c) t := fun t ht ↦
    (((hg (c + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_const_add c t).fun_sub
      ((hg (c - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp_const_sub c t)).fun_sub
      (hasDerivAt_mul_const (2 * g' c))
  -- it is a second difference of `g'` with step `t`, at most `B t ^ 2`
  have hψ' : ∀ t ∈ Icc 0 (h / 2), |g' (c + t) - -g' (c - t) - 2 * g' c| ≤ B * t ^ 2 := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht0
    · have h0 : g' (c + 0) - -g' (c - 0) - 2 * g' c = 0 := by rw [add_zero, sub_zero]; ring
      rw [h0]
      norm_num
    · have hsub : Icc (c - t) (c + t) ⊆ Icc (c - h / 2) (c + h / 2) := fun y hy ↦
        ⟨by linarith [hy.1, ht.2], by linarith [hy.2, ht.2]⟩
      have hI := abs_sub_linearInterpolant_le (f := g') (f' := g'') (f'' := g''') (a := c - t)
        (b := c + t) (x := c) (M := B) (by linarith)
        (fun y hy ↦ (hg' y (hsub hy)).continuousAt.continuousWithinAt)
        (fun y hy ↦ hg' y (hsub (Ioo_subset_Icc_self hy)))
        (fun y hy ↦ hg'' y (hsub (Ioo_subset_Icc_self hy)))
        (fun y hy ↦ hB y (hsub (Ioo_subset_Icc_self hy))) ⟨by linarith, by linarith⟩
      -- the interpolant at the midpoint is the mean of the two end values
      have h12 : t / (2 * t) = 1 / 2 := by rw [mul_comm, ← div_div, div_self ht0.ne']
      have hL : linearInterpolant (c - t) (c + t) (g' (c - t)) (g' (c + t)) c =
          (g' (c - t) + g' (c + t)) / 2 := by
        unfold linearInterpolant
        rw [show c + t - (c - t) = 2 * t by ring, show c + t - c = t by ring,
          show c - (c - t) = t by ring, h12]
        ring
      rw [hL, show B * (c - (c - t)) * (c + t - c) / 2 = B * t ^ 2 / 2 by ring] at hI
      have hI' := abs_le.mp hI
      exact abs_le.mpr ⟨by linarith [hI'.1, hI'.2], by linarith [hI'.1, hI'.2]⟩
  have hfin := abs_le_cube_of_abs_deriv_le_sq
    (ψ := fun s ↦ g (c + s) - g (c - s) - s * (2 * g' c))
    (ψ' := fun t ↦ g' (c + t) - -g' (c - t) - 2 * g' c) (K := B) hψ (by simp) hψ'
    (⟨by linarith, le_rfl⟩ : h / 2 ∈ Icc 0 (h / 2))
  have e₁ : g (c + h / 2) - g (c - h / 2) - h * g' c =
      g (c + h / 2) - g (c - h / 2) - h / 2 * (2 * g' c) := by ring
  rw [e₁]
  exact hfin.trans_eq (by ring)

/-! ### Forward differences of every order -/

/-- **Forward differences are derivatives at the centre of the stencil, up to second order.**
Let `F 0, F 1, ..., F (m + 2)` be a chain of derivatives on the stencil `[x, x + m h]`, with
`|F (m + 2)| ≤ B` there. Then the `m`-fold forward difference of `F 0` at `x` is `hᵐ` times
`F m` at the centre `x + m h / 2`, up to `(m h^(m+2) / 24) B`.

The proof is an induction on `m`. A difference of order `m + 1` of `F 0` is a difference of
order `m` of `Δ_h (F 0)`, whose derivatives are the first differences `Δ_h (F k)`. The last of
them is at most `h B` by the mean value inequality, so the induction hypothesis leaves the error
`(m h^(m+3) / 24) B`. The one cell estimate `abs_sub_sub_mul_deriv_le` for `F m` adds
`(h^(m+3) / 24) B`. -/
theorem abs_fwdDiff_iter_sub_le {F : ℕ → ℝ → ℝ} {h x B : ℝ} (hh : 0 ≤ h) (m : ℕ)
    (hF : ∀ k < m + 2, ∀ y ∈ Icc x (x + m * h), HasDerivAt (F k) (F (k + 1) y) y)
    (hB : ∀ y ∈ Icc x (x + m * h), |F (m + 2) y| ≤ B) :
    |(fwdDiff h)^[m] (F 0) x - h ^ m * F m (x + m * h / 2)| ≤ m * h ^ (m + 2) / 24 * B := by
  induction m generalizing F x B with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add_one] at hF hB ⊢
    have hmh : 0 ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg m) hh
    -- a point of the shorter stencil and its shift by `h` lie in the longer stencil
    have hmem : ∀ y ∈ Icc x (x + m * h),
        y ∈ Icc x (x + (m + 1) * h) ∧ y + h ∈ Icc x (x + (m + 1) * h) := fun y hy ↦
      ⟨⟨hy.1, by linarith [hy.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    have hF₂ : ∀ y ∈ Icc x (x + (m + 1) * h), HasDerivAt (F (m + 2)) (F (m + 3) y) y :=
      fun y hy ↦ hF (m + 2) (by omega) y hy
    have hB₃ : ∀ y ∈ Icc x (x + (m + 1) * h), |F (m + 3) y| ≤ B := hB
    -- the first differences `Δ_h (F k)` form a chain on the shorter stencil
    have hG : ∀ k < m + 2, ∀ y ∈ Icc x (x + m * h),
        HasDerivAt (fwdDiff h (F k)) (fwdDiff h (F (k + 1)) y) y := fun k hk y hy ↦
      ((hF k (by omega) (y + h) (hmem y hy).2).comp_add_const y h).fun_sub
        (hF k (by omega) y (hmem y hy).1)
    -- the last of them is at most `h B`, by the mean value inequality
    have hGB : ∀ y ∈ Icc x (x + m * h), |fwdDiff h (F (m + 2)) y| ≤ h * B := by
      intro y hy
      have hsub : Icc y (y + h) ⊆ Icc x (x + (m + 1) * h) := fun z hz ↦
        ⟨(hmem y hy).1.1.trans hz.1, hz.2.trans (hmem y hy).2.2⟩
      have hmv := (convex_Icc y (y + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz ↦ (hF₂ z (hsub hz)).hasDerivWithinAt)
        (fun z hz ↦ (Real.norm_eq_abs _).trans_le (hB₃ z (hsub hz)))
        (⟨le_rfl, by linarith⟩ : y ∈ Icc y (y + h))
        (⟨by linarith, le_rfl⟩ : y + h ∈ Icc y (y + h))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hh] at hmv
      exact hmv.trans_eq (mul_comm B h)
    -- the induction hypothesis for the chain of first differences
    have key₁ : |(fwdDiff h)^[m] (fwdDiff h (F 0)) x -
        h ^ m * (F m (x + m * h / 2 + h) - F m (x + m * h / 2))| ≤
        m * (h ^ m * h ^ 2) / 24 * (h * B) := by
      have := ih (F := fun k ↦ fwdDiff h (F k)) (x := x) (B := h * B) hG hGB
      rwa [show h ^ (m + 2) = h ^ m * h ^ 2 by ring] at this
    -- the cell `[x + m h / 2, x + m h / 2 + h]` for `F m`
    have hc : ∀ y ∈ Icc (x + (m + 1) * h / 2 - h / 2) (x + (m + 1) * h / 2 + h / 2),
        y ∈ Icc x (x + (m + 1) * h) := fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have key₂ := abs_sub_sub_mul_deriv_le (g := F m) (g' := F (m + 1)) (g'' := F (m + 2))
      (g''' := F (m + 3)) (c := x + (m + 1) * h / 2) (B := B) hh
      (fun y hy ↦ hF m (by omega) y (hc y hy)) (fun y hy ↦ hF (m + 1) (by omega) y (hc y hy))
      (fun y hy ↦ hF₂ y (hc y hy)) (fun y hy ↦ hB₃ y (hc y hy))
    rw [show x + ((m : ℝ) + 1) * h / 2 + h / 2 = x + m * h / 2 + h by ring,
      show x + ((m : ℝ) + 1) * h / 2 - h / 2 = x + m * h / 2 by ring] at key₂
    -- add the two errors
    have hpow : 0 ≤ h ^ m := pow_nonneg hh m
    have h₁ := abs_le.mp key₁
    have h₂ := abs_le.mp key₂
    have h₃ := mul_le_mul_of_nonneg_left h₂.1 hpow
    have h₄ := mul_le_mul_of_nonneg_left h₂.2 hpow
    have hgoal : (fwdDiff h)^[m + 1] (F 0) x = (fwdDiff h)^[m] (fwdDiff h (F 0)) x := rfl
    rw [hgoal, show h ^ (m + 1) = h ^ m * h by ring, show h ^ (m + 1 + 2) = h ^ m * h ^ 3 by ring]
    exact abs_le.mpr ⟨by linarith [h₁.1, h₃], by linarith [h₁.2, h₄]⟩

/-- **Finite differences are derivatives at the centre, up to second order.** Let
`F 0, ..., F (m + 2)` be a chain of derivatives on the stencil `[c - m h / 2, c + m h / 2]` of
the centred difference of order `m`, with `|F (m + 2)| ≤ B` there. Then
`|D_h^m (F 0)(c) - F m (c)| ≤ (m h² / 24) B`.

This is the error of the code of Hou, Wang and Yang when it reads a derivative of order `m` off
`m + 1` samples (`matrix_func.md`, "Finite differences are averages of derivatives"). For
`m = 0` the difference is the value and the error is zero.

It is `abs_fwdDiff_iter_sub_le` at the leftmost sample `x = c - m h / 2`, divided by `hᵐ`. -/
theorem abs_centralDiff_sub_le {F : ℕ → ℝ → ℝ} {c h B : ℝ} (m : ℕ) (hh : 0 < h)
    (hF : ∀ k < m + 2, ∀ y ∈ Icc (c - m * h / 2) (c + m * h / 2),
      HasDerivAt (F k) (F (k + 1) y) y)
    (hB : ∀ y ∈ Icc (c - m * h / 2) (c + m * h / 2), |F (m + 2) y| ≤ B) :
    |centralDiff h m (F 0) c - F m c| ≤ m * h ^ 2 / 24 * B := by
  have hpow : 0 < h ^ m := pow_pos hh m
  have hmem : ∀ y ∈ Icc (c - m * h / 2) (c - m * h / 2 + m * h),
      y ∈ Icc (c - m * h / 2) (c + m * h / 2) := fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩
  have key := abs_fwdDiff_iter_sub_le (F := F) (x := c - m * h / 2) (B := B) hh.le m
    (fun k hk y hy ↦ hF k hk y (hmem y hy)) (fun y hy ↦ hB y (hmem y hy))
  rw [show c - (m : ℝ) * h / 2 + m * h / 2 = c by ring] at key
  have heq : centralDiff h m (F 0) c - F m c =
      ((fwdDiff h)^[m] (F 0) (c - m * h / 2) - h ^ m * F m c) / h ^ m := by
    rw [centralDiff_eq_fwdDiff_iter, sub_div, mul_div_cancel_left₀ _ hpow.ne']
  rw [heq, abs_div, abs_of_pos hpow, div_le_iff₀ hpow]
  exact key.trans_eq (by ring)

/-- A function of class `Cⁿ` has the chain of its iterated derivatives up to order `n`: for
`k < n`, `iteratedDeriv (k + 1) f` is the derivative of `iteratedDeriv k f` at every point. -/
theorem hasDerivAt_iteratedDeriv_of_contDiff {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f) {k : ℕ}
    (hk : k < n) (y : ℝ) : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f y) y := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv k (Nat.cast_lt.mpr hk) y).hasDerivAt

/-- The stencil estimate `abs_centralDiff_sub_le` for a function of class `C^(m+2)` on the line:
`|D_h^m f(c) - f⁽ᵐ⁾(c)| ≤ (m h² / 24) B` when `|f⁽ᵐ⁺²⁾| ≤ B` on the stencil. -/
theorem abs_centralDiff_sub_iteratedDeriv_le {f : ℝ → ℝ} {c h B : ℝ} (m : ℕ) (hh : 0 < h)
    (hf : ContDiff ℝ (m + 2 : ℕ) f)
    (hB : ∀ y ∈ Icc (c - m * h / 2) (c + m * h / 2), |iteratedDeriv (m + 2) f y| ≤ B) :
    |centralDiff h m f c - iteratedDeriv m f c| ≤ m * h ^ 2 / 24 * B := by
  have key := abs_centralDiff_sub_le (F := fun k ↦ iteratedDeriv k f) (c := c) m hh
    (fun k hk y _ ↦ hasDerivAt_iteratedDeriv_of_contDiff hf hk y) hB
  simpa only [iteratedDeriv_zero] using key

/-! ### From the stencil centres to the interval between them -/

/-- Every point of `[x₀, x₀ + N h]` lies in a closed cell `[x₀ + i h, x₀ + (i + 1) h]` with
`i < N`. This is `exists_uniform_unit_cell` after the change of variable
`t = (x - x₀) / (N h)`. -/
theorem exists_uniform_cell {x₀ h x : ℝ} {N : ℕ} (hN : 0 < N) (hh : 0 < h)
    (hx : x ∈ Icc x₀ (x₀ + N * h)) : ∃ i < N, x ∈ Icc (x₀ + i * h) (x₀ + (i + 1) * h) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNh : 0 < (N : ℝ) * h := mul_pos hNpos hh
  have ht : (x - x₀) / (N * h) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hx.1]) hNh.le, (div_le_one hNh).mpr (by linarith [hx.2])⟩
  obtain ⟨i, hi⟩ := exists_uniform_unit_cell N hN ht
  have e₁ : (i.val : ℝ) / N * (N * h) = i.val * h := by
    rw [← mul_assoc, div_mul_cancel₀ _ hNpos.ne']
  have e₂ : ((i.val : ℝ) + 1) / N * (N * h) = (i.val + 1) * h := by
    rw [← mul_assoc, div_mul_cancel₀ _ hNpos.ne']
  have e₃ : (x - x₀) / (N * h) * (N * h) = x - x₀ := div_mul_cancel₀ _ hNh.ne'
  have h1 := mul_le_mul_of_nonneg_right hi.1 hNh.le
  have h2 := mul_le_mul_of_nonneg_right hi.2 hNh.le
  rw [e₁, e₃] at h1
  rw [e₃, e₂] at h2
  exact ⟨i.val, i.isLt, by linarith, by linarith⟩

/-- **Between two stencil centres.** Let `c` and `c + h` be two neighbouring centres of the
centred difference of order `m`, and let `F 0, ..., F (m + 2)` be a chain of derivatives on the
union `[c - m h / 2, c + h + m h / 2]` of the two stencils, with `|F (m + 2)| ≤ B` there. If
the two differences are at most `S` in absolute value, then on `[c, c + h]`
`|F m| ≤ S + ((m + 3) / 24) h² B`.

The values of `F m` at the two centres are at most `S + (m h² / 24) B` by
`abs_centralDiff_sub_le`, and between them linear interpolation costs `(h² / 8) B`
(`abs_le_of_abs_endpoint_le`). -/
theorem abs_le_of_centralDiff_cell {F : ℕ → ℝ → ℝ} {c h B S x : ℝ} (m : ℕ) (hh : 0 < h)
    (hF : ∀ k < m + 2, ∀ y ∈ Icc (c - m * h / 2) (c + h + m * h / 2),
      HasDerivAt (F k) (F (k + 1) y) y)
    (hB : ∀ y ∈ Icc (c - m * h / 2) (c + h + m * h / 2), |F (m + 2) y| ≤ B)
    (hS₀ : |centralDiff h m (F 0) c| ≤ S) (hS₁ : |centralDiff h m (F 0) (c + h)| ≤ S)
    (hx : x ∈ Icc c (c + h)) : |F m x| ≤ S + (m + 3) / 24 * h ^ 2 * B := by
  have hmh : 0 ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg m) hh.le
  -- the derivative of order `m` at the two centres
  have h₀ := abs_le.mp (abs_centralDiff_sub_le (F := F) (c := c) m hh
    (fun k hk y hy ↦ hF k hk y ⟨hy.1, by linarith [hy.2]⟩)
    (fun y hy ↦ hB y ⟨hy.1, by linarith [hy.2]⟩))
  have h₁ := abs_le.mp (abs_centralDiff_sub_le (F := F) (c := c + h) m hh
    (fun k hk y hy ↦ hF k hk y ⟨by linarith [hy.1], hy.2⟩)
    (fun y hy ↦ hB y ⟨by linarith [hy.1], hy.2⟩))
  have hS₀' := abs_le.mp hS₀
  have hS₁' := abs_le.mp hS₁
  have hc₀ : |F m c| ≤ S + m * h ^ 2 / 24 * B :=
    abs_le.mpr ⟨by linarith [h₀.2, hS₀'.1], by linarith [h₀.1, hS₀'.2]⟩
  have hc₁ : |F m (c + h)| ≤ S + m * h ^ 2 / 24 * B :=
    abs_le.mpr ⟨by linarith [h₁.2, hS₁'.1], by linarith [h₁.1, hS₁'.2]⟩
  -- linear interpolation between the two centres
  have hcell : Icc c (c + h) ⊆ Icc (c - m * h / 2) (c + h + m * h / 2) := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hfin := abs_le_of_abs_endpoint_le (f := F m) (f' := F (m + 1)) (f'' := F (m + 2))
    (a := c) (b := c + h) (M := B)
    (fun y hy ↦ (hF m (by omega) y (hcell hy)).continuousAt.continuousWithinAt)
    (fun y hy ↦ hF m (by omega) y (hcell (Ioo_subset_Icc_self hy)))
    (fun y hy ↦ hF (m + 1) (by omega) y (hcell (Ioo_subset_Icc_self hy)))
    (fun y hy ↦ hB y (hcell (Ioo_subset_Icc_self hy))) hc₀ hc₁ hx
  exact hfin.trans_eq (by ring)

/-- **From the stencil centres to the whole interval.** Let the centres `c₀ + i h`, `i ≤ N`, of
the centred differences of order `m` bracket the interval `[c₀, c₀ + N h]`, and let
`F 0, ..., F (m + 2)` be a chain of derivatives on the union
`[c₀ - m h / 2, c₀ + N h + m h / 2]` of the stencils, with `|F (m + 2)| ≤ B` there. If all the
differences are at most `S` in absolute value, then on `[c₀, c₀ + N h]`
`|F m| ≤ S + ((m + 3) / 24) h² B`.

This is the bound that `estimate_Wk∞_norm` returns with an explicit bound in its first slot and
nothing in the second (`matrix_func.md`, "From stencil centers to the whole interval"). Every
point of the interval lies between two neighbouring centres, where
`abs_le_of_centralDiff_cell` applies. -/
theorem abs_le_of_centralDiff_grid {F : ℕ → ℝ → ℝ} {c₀ h B S x : ℝ} {N : ℕ} (m : ℕ)
    (hh : 0 < h) (hN : 0 < N)
    (hF : ∀ k < m + 2, ∀ y ∈ Icc (c₀ - m * h / 2) (c₀ + N * h + m * h / 2),
      HasDerivAt (F k) (F (k + 1) y) y)
    (hB : ∀ y ∈ Icc (c₀ - m * h / 2) (c₀ + N * h + m * h / 2), |F (m + 2) y| ≤ B)
    (hS : ∀ i ≤ N, |centralDiff h m (F 0) (c₀ + i * h)| ≤ S)
    (hx : x ∈ Icc c₀ (c₀ + N * h)) : |F m x| ≤ S + (m + 3) / 24 * h ^ 2 * B := by
  obtain ⟨i, hi, hxi⟩ := exists_uniform_cell hN hh hx
  have hi0 : 0 ≤ (i : ℝ) * h := mul_nonneg (Nat.cast_nonneg i) hh.le
  have hiN : ((i : ℝ) + 1) * h ≤ N * h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) hh.le
  have hsub : Icc (c₀ + i * h - m * h / 2) (c₀ + i * h + h + m * h / 2) ⊆
      Icc (c₀ - m * h / 2) (c₀ + N * h + m * h / 2) := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hS₁ := hS (i + 1) (Nat.succ_le_of_lt hi)
  rw [show c₀ + ((i + 1 : ℕ) : ℝ) * h = c₀ + i * h + h by push_cast; ring] at hS₁
  exact abs_le_of_centralDiff_cell (c := c₀ + i * h) m hh (fun k hk y hy ↦ hF k hk y (hsub hy))
    (fun y hy ↦ hB y (hsub hy)) (hS i hi.le) hS₁ ⟨hxi.1, by linarith [hxi.2]⟩

/-! ### Two variables -/

/-- **A cell of a tensor grid.** Let `F k` be the derivative of order `k` in the first variable
of a function `F 0` of two variables. On the two grid lines `v = y₀` and `v = y₁` let
`F 0, ..., F (m + 2)` be a chain of derivatives on the two stencils around `[c, c + h₀]`, with
`|F (m + 2)| ≤ B₀`, and let the four differences of order `m` at the centres `c`, `c + h₀` be
at most `S` in absolute value. At a point `x` of `[c, c + h₀]` let `v ↦ F m x v` have two
derivatives `gy`, `gyy` between the grid lines, with `|gyy| ≤ B₁`. Then for `y` in `[y₀, y₁]`
`|F m x y| ≤ S + ((m + 3) / 24) h₀² B₀ + (y₁ - y₀)² / 8 · B₁`.

The second correction is a bound of the mixed derivative `∂_y² ∂_x^m`, not another bound of
order `m + 2` in the first variable (`matrix_func.md`, "Two coordinate directions"). The bound
on each grid line is `abs_le_of_centralDiff_cell`, and `abs_le_of_abs_endpoint_le` interpolates
across the grid lines at the fixed `x`. -/
theorem abs_le_of_centralDiff_cell₂ {F : ℕ → ℝ → ℝ → ℝ} {gy gyy : ℝ → ℝ}
    {c h₀ y₀ y₁ B₀ B₁ S x y : ℝ} (m : ℕ) (hh₀ : 0 < h₀)
    (hF : ∀ v ∈ ({y₀, y₁} : Set ℝ), ∀ k < m + 2,
      ∀ u ∈ Icc (c - m * h₀ / 2) (c + h₀ + m * h₀ / 2),
        HasDerivAt (fun z ↦ F k z v) (F (k + 1) u v) u)
    (hB₀ : ∀ v ∈ ({y₀, y₁} : Set ℝ), ∀ u ∈ Icc (c - m * h₀ / 2) (c + h₀ + m * h₀ / 2),
      |F (m + 2) u v| ≤ B₀)
    (hS : ∀ v ∈ ({y₀, y₁} : Set ℝ), ∀ c' ∈ ({c, c + h₀} : Set ℝ),
      |centralDiff h₀ m (fun z ↦ F 0 z v) c'| ≤ S)
    (hx : x ∈ Icc c (c + h₀))
    (hcont : ContinuousOn (fun v ↦ F m x v) (Icc y₀ y₁))
    (hgy : ∀ v ∈ Ioo y₀ y₁, HasDerivAt (fun w ↦ F m x w) (gy v) v)
    (hgyy : ∀ v ∈ Ioo y₀ y₁, HasDerivAt gy (gyy v) v)
    (hB₁ : ∀ v ∈ Ioo y₀ y₁, |gyy v| ≤ B₁) (hy : y ∈ Icc y₀ y₁) :
    |F m x y| ≤ S + (m + 3) / 24 * h₀ ^ 2 * B₀ + B₁ * (y₁ - y₀) ^ 2 / 8 := by
  have hline : ∀ v ∈ ({y₀, y₁} : Set ℝ), |F m x v| ≤ S + (m + 3) / 24 * h₀ ^ 2 * B₀ :=
    fun v hv ↦ abs_le_of_centralDiff_cell (F := fun k z ↦ F k z v) m hh₀ (hF v hv) (hB₀ v hv)
      (hS v hv c (by simp)) (hS v hv (c + h₀) (by simp)) hx
  exact abs_le_of_abs_endpoint_le (f := fun v ↦ F m x v) hcont hgy hgyy hB₁
    (hline y₀ (by simp)) (hline y₁ (by simp)) hy

/-- **Across the grid lines.** Let `G` have two derivatives `gy`, `gyy` on `[y₀, y₀ + N₁ h₁]`,
with `|gyy| ≤ B₁`. A bound `A` of `|G|` at the grid points `y₀ + j h₁`, `j ≤ N₁`, gives
`|G| ≤ A + (h₁² / 8) B₁` on the whole interval.

It is `abs_le_of_abs_endpoint_le` on the cell of the uniform grid that contains the point. With
`G = F m x ·` it carries a bound on the grid lines of a second variable to the strips between
them, for any way of bounding `F m` on the lines. -/
theorem abs_le_of_abs_le_gridLines {G gy gyy : ℝ → ℝ} {y₀ h₁ A B₁ y : ℝ} {N₁ : ℕ}
    (hh₁ : 0 < h₁) (hN₁ : 0 < N₁) (hline : ∀ j ≤ N₁, |G (y₀ + j * h₁)| ≤ A)
    (hgy : ∀ v ∈ Icc y₀ (y₀ + N₁ * h₁), HasDerivAt G (gy v) v)
    (hgyy : ∀ v ∈ Icc y₀ (y₀ + N₁ * h₁), HasDerivAt gy (gyy v) v)
    (hB₁ : ∀ v ∈ Icc y₀ (y₀ + N₁ * h₁), |gyy v| ≤ B₁) (hy : y ∈ Icc y₀ (y₀ + N₁ * h₁)) :
    |G y| ≤ A + h₁ ^ 2 / 8 * B₁ := by
  obtain ⟨j, hj, hyj⟩ := exists_uniform_cell hN₁ hh₁ hy
  have hj1 := hline (j + 1) (Nat.succ_le_of_lt hj)
  rw [Nat.cast_add_one] at hj1
  have hj0 : 0 ≤ (j : ℝ) * h₁ := mul_nonneg (Nat.cast_nonneg j) hh₁.le
  have hjN : ((j : ℝ) + 1) * h₁ ≤ N₁ * h₁ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hj) hh₁.le
  have hsub : Icc (y₀ + j * h₁) (y₀ + (j + 1) * h₁) ⊆ Icc y₀ (y₀ + N₁ * h₁) := fun v hv ↦
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hfin := abs_le_of_abs_endpoint_le (f := G) (f' := gy) (f'' := gyy)
    (a := y₀ + j * h₁) (b := y₀ + (j + 1) * h₁) (M := B₁)
    (fun v hv ↦ (hgy v (hsub hv)).continuousAt.continuousWithinAt)
    (fun v hv ↦ hgy v (hsub (Ioo_subset_Icc_self hv)))
    (fun v hv ↦ hgyy v (hsub (Ioo_subset_Icc_self hv)))
    (fun v hv ↦ hB₁ v (hsub (Ioo_subset_Icc_self hv))) (hline j hj.le) hj1 hyj
  exact hfin.trans_eq (by ring)

/-- **A tensor grid.** Let the centres `c₀ + i h₀`, `i ≤ N₀`, bracket `[c₀, c₀ + N₀ h₀]` and
let `y₀ + j h₁`, `j ≤ N₁`, be the grid lines of the second variable. On every grid line let
`F 0, ..., F (m + 2)` be a chain of derivatives in the first variable on the union of the
stencils, with `|F (m + 2)| ≤ B₀`, and let all differences of order `m` be at most `S` in
absolute value. At a point `x` of `[c₀, c₀ + N₀ h₀]` let `v ↦ F m x v` have two derivatives
`gy`, `gyy` on `[y₀, y₀ + N₁ h₁]`, with `|gyy| ≤ B₁`. Then for `y` in `[y₀, y₀ + N₁ h₁]`
`|F m x y| ≤ S + ((m + 3) / 24) h₀² B₀ + (h₁² / 8) B₁`.

This is the value that `estimate_Wk∞_norm` returns with explicit bounds in both slots, and `S`
is the maximum of the finite differences over the tensor grid. The bound on every grid line is
`abs_le_of_centralDiff_grid`, and `abs_le_of_abs_le_gridLines` carries it across. -/
theorem abs_le_of_centralDiff_grid₂ {F : ℕ → ℝ → ℝ → ℝ} {gy gyy : ℝ → ℝ}
    {c₀ h₀ y₀ h₁ B₀ B₁ S x y : ℝ} {N₀ N₁ : ℕ} (m : ℕ) (hh₀ : 0 < h₀) (hh₁ : 0 < h₁)
    (hN₀ : 0 < N₀) (hN₁ : 0 < N₁)
    (hF : ∀ j ≤ N₁, ∀ k < m + 2,
      ∀ u ∈ Icc (c₀ - m * h₀ / 2) (c₀ + N₀ * h₀ + m * h₀ / 2),
        HasDerivAt (fun z ↦ F k z (y₀ + j * h₁)) (F (k + 1) u (y₀ + j * h₁)) u)
    (hB₀ : ∀ j ≤ N₁, ∀ u ∈ Icc (c₀ - m * h₀ / 2) (c₀ + N₀ * h₀ + m * h₀ / 2),
      |F (m + 2) u (y₀ + j * h₁)| ≤ B₀)
    (hS : ∀ i ≤ N₀, ∀ j ≤ N₁,
      |centralDiff h₀ m (fun z ↦ F 0 z (y₀ + j * h₁)) (c₀ + i * h₀)| ≤ S)
    (hx : x ∈ Icc c₀ (c₀ + N₀ * h₀))
    (hgy : ∀ v ∈ Icc y₀ (y₀ + N₁ * h₁), HasDerivAt (fun w ↦ F m x w) (gy v) v)
    (hgyy : ∀ v ∈ Icc y₀ (y₀ + N₁ * h₁), HasDerivAt gy (gyy v) v)
    (hB₁ : ∀ v ∈ Icc y₀ (y₀ + N₁ * h₁), |gyy v| ≤ B₁)
    (hy : y ∈ Icc y₀ (y₀ + N₁ * h₁)) :
    |F m x y| ≤ S + (m + 3) / 24 * h₀ ^ 2 * B₀ + h₁ ^ 2 / 8 * B₁ :=
  abs_le_of_abs_le_gridLines (G := fun v ↦ F m x v) hh₁ hN₁
    (fun l hl ↦ abs_le_of_centralDiff_grid (F := fun k z ↦ F k z (y₀ + l * h₁)) m hh₀ hN₀
      (hF l hl) (hB₀ l hl) (fun i hi ↦ hS i hi l hl) hx) hgy hgyy hB₁ hy

end PDE.Analysis.Approximation
