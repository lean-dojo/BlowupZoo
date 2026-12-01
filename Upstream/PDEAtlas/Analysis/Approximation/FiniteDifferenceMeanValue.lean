/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Upstream.PDEAtlas.Analysis.Approximation.FiniteDifference

/-!
# Mean value points of finite differences

## Motivation

A finite difference of order `m` is the derivative of order `m` at some unknown point of its
stencil. How good a bound of the derivative on an interval does this alone give?

## The idea

By the mean value theorem, applied `m` times, `D_h^m f(c) = f⁽ᵐ⁾(ξ)` for some `ξ` in the stencil
`[c - m h / 2, c + m h / 2]`. Take the stencils with centres `c₀, c₀ + h, ..., c₀ + N h` and one
such point `ξ_i` in each. The points need not be ordered, but `ξ_0` lies left of every `x` in
`[c₀ + m h / 2, c₀ + N h - m h / 2]` and `ξ_N` lies right of it. So two consecutive points
`ξ_i`, `ξ_{i+1}` bracket `x`. They lie in two neighbouring stencils, hence are at most
`(m + 1) h` apart, and linear interpolation of `f⁽ᵐ⁾` between them gives
`|f⁽ᵐ⁾(x)| ≤ max |D_h^m f| + ((m + 1) h)² / 8 · sup |f⁽ᵐ⁺²⁾|`.

For `m = 1` this is the argument that Hou, Wang and Yang print for `f_θ`: the points `ξ_j` lie
in consecutive cells, less than `2 h` apart, and the allowance is `(2 h)² / 8`.

The bound of `FiniteDifference` uses the centre of the stencil in place of the unknown point.
Its allowance `((m + 3) / 24) h²` is smaller for every `m`, and it holds on the larger interval
`[c₀, c₀ + N h]`.

## Main results

* `exists_fwdDiff_iter_eq`, `exists_centralDiff_eq` (all orders `m`, all `h > 0`): a difference
  of order `m` is `F m` at a point of its stencil.
* `abs_centralDiff_le` (all `m`): a difference of order `m` is at most a bound of `|F m|` on
  its stencil.
* `exists_adjacent_bracket` (all sequences in a linear order): a sequence with `ξ 0 ≤ x ≤ ξ N`
  has two consecutive terms that bracket `x`.
* `abs_le_of_centralDiff_meanValue` (all `m`): `|F m| ≤ S + ((m + 1) h)² / 8 · B` on
  `[c₀ + m h / 2, c₀ + N h - m h / 2]`.
* `abs_deriv_le_of_first_differences` (order one, as printed): `|f'| ≤ S + (2 h)² / 8 · B`
  on `[x₀ + h, x₀ + N h]` from the first differences on the nodes `x₀, ..., x₀ + (N + 1) h`.
* `add_three_div_le_add_one_sq_div` (all `m`): `(m + 3) / 24 ≤ (m + 1)² / 8`.

## Relations

`abs_le_of_centralDiff_meanValue` has the hypotheses of `abs_le_of_centralDiff_grid` and a
weaker conclusion, by `add_three_div_le_add_one_sq_div`. At order `8` the two allowances are
`81 h² / 8` and `11 h² / 24`, a factor `243 / 11`, about `22.09`
(`meanValue_div_boxAverage_eight`). The interpolation between two mean value points is
`abs_le_of_abs_endpoint_le`, and the mean value theorem is `exists_hasDerivAt_eq_slope`.

The printed argument is in Section 7.3 of arXiv:2509.25116v3, p. 67: "for every `i, j`, there
exists a `ξ_{i,j} ∈ [θ_j, θ_{j+1}]` such that `f_θ(β_i, ξ_{i,j}) = (f_{i,j+1} - f_{i,j}) / h_θ`",
and "since `|ξ_{i,j+1} - ξ_{i,j}| < 2 h_θ`, we can still use the same argument". The code of the
authors does not use it. It uses the bound of `FiniteDifference`.

## What stays open

The printed argument does not say what happens next to the ends of the sampled interval. The
first and the last cell contain a mean value point somewhere, so the points bracket only
`[x₀ + h, x₀ + N h]` when the nodes are `x₀, ..., x₀ + (N + 1) h`. The theorems here state this
loss. The second variable is not treated here: a bound on the grid lines of the second variable
passes to the strips between them by `abs_le_of_abs_le_gridLines`.
-/

@[expose] public section

namespace PDE.Analysis.Approximation

open Set

/-! ### The mean value theorem for differences of order `m` -/

/-- **The mean value theorem for forward differences.** Let `F 0, ..., F m` be a chain of
derivatives on the stencil `[x, x + m h]`. Then the `m`-fold forward difference of `F 0` at `x`
is `hᵐ F m (ξ)` for some `ξ` in the stencil.

A difference of order `m + 1` is a difference of order `m` of `Δ_h (F 0)`, so by induction it is
`hᵐ (F m (ξ + h) - F m (ξ))`, and the mean value theorem gives a point between `ξ` and
`ξ + h`. -/
theorem exists_fwdDiff_iter_eq {F : ℕ → ℝ → ℝ} {h x : ℝ} (hh : 0 < h) (m : ℕ)
    (hF : ∀ k < m, ∀ y ∈ Icc x (x + m * h), HasDerivAt (F k) (F (k + 1) y) y) :
    ∃ ξ ∈ Icc x (x + m * h), (fwdDiff h)^[m] (F 0) x = h ^ m * F m ξ := by
  induction m generalizing F x with
  | zero => exact ⟨x, ⟨le_rfl, by simp⟩, by simp⟩
  | succ m ih =>
    rw [Nat.cast_add_one] at hF ⊢
    have hmem : ∀ y ∈ Icc x (x + m * h),
        y ∈ Icc x (x + (m + 1) * h) ∧ y + h ∈ Icc x (x + (m + 1) * h) := fun y hy ↦
      ⟨⟨hy.1, by linarith [hy.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    -- the induction hypothesis for the chain of first differences
    obtain ⟨ξ, hξ, hξeq⟩ := ih (F := fun k ↦ fwdDiff h (F k)) (x := x)
      (fun k hk y hy ↦ ((hF k (by omega) (y + h) (hmem y hy).2).comp_add_const y h).fun_sub
        (hF k (by omega) y (hmem y hy).1))
    have hξeq' : (fwdDiff h)^[m] (fwdDiff h (F 0)) x = h ^ m * (F m (ξ + h) - F m ξ) := hξeq
    -- the mean value theorem for `F m` on `[ξ, ξ + h]`
    have hsub : Icc ξ (ξ + h) ⊆ Icc x (x + (m + 1) * h) := fun y hy ↦
      ⟨(hmem ξ hξ).1.1.trans hy.1, hy.2.trans (hmem ξ hξ).2.2⟩
    obtain ⟨ζ, hζ, hζeq⟩ := exists_hasDerivAt_eq_slope (F m) (F (m + 1))
      (by linarith : ξ < ξ + h)
      (fun y hy ↦ (hF m (by omega) y (hsub hy)).continuousAt.continuousWithinAt)
      (fun y hy ↦ hF m (by omega) y (hsub (Ioo_subset_Icc_self hy)))
    rw [add_sub_cancel_left, eq_div_iff hh.ne'] at hζeq
    refine ⟨ζ, hsub (Ioo_subset_Icc_self hζ), ?_⟩
    have hgoal : (fwdDiff h)^[m + 1] (F 0) x = (fwdDiff h)^[m] (fwdDiff h (F 0)) x := rfl
    rw [hgoal, hξeq', ← hζeq]
    ring

/-- **The mean value theorem for centred differences.** Let `F 0, ..., F m` be a chain of
derivatives on the stencil `[c - m h / 2, c + m h / 2]`. Then `D_h^m (F 0)(c) = F m (ξ)` for
some `ξ` in the stencil. For `m = 1` this is the display of Hou, Wang and Yang, p. 67. -/
theorem exists_centralDiff_eq {F : ℕ → ℝ → ℝ} {c h : ℝ} (m : ℕ) (hh : 0 < h)
    (hF : ∀ k < m, ∀ y ∈ Icc (c - m * h / 2) (c + m * h / 2),
      HasDerivAt (F k) (F (k + 1) y) y) :
    ∃ ξ ∈ Icc (c - m * h / 2) (c + m * h / 2), centralDiff h m (F 0) c = F m ξ := by
  obtain ⟨ξ, hξ, hξeq⟩ := exists_fwdDiff_iter_eq (F := F) (x := c - m * h / 2) hh m
    (fun k hk y hy ↦ hF k hk y ⟨hy.1, by linarith [hy.2]⟩)
  refine ⟨ξ, ⟨hξ.1, by linarith [hξ.2]⟩, ?_⟩
  rw [centralDiff_eq_fwdDiff_iter, hξeq, mul_div_cancel_left₀ _ (pow_pos hh m).ne']

/-- A centred difference of order `m` is at most a bound of `|F m|` on its stencil. -/
theorem abs_centralDiff_le {F : ℕ → ℝ → ℝ} {c h B : ℝ} (m : ℕ) (hh : 0 < h)
    (hF : ∀ k < m, ∀ y ∈ Icc (c - m * h / 2) (c + m * h / 2),
      HasDerivAt (F k) (F (k + 1) y) y)
    (hB : ∀ y ∈ Icc (c - m * h / 2) (c + m * h / 2), |F m y| ≤ B) :
    |centralDiff h m (F 0) c| ≤ B := by
  obtain ⟨ξ, hξ, hξeq⟩ := exists_centralDiff_eq m hh hF
  rw [hξeq]
  exact hB ξ hξ

/-! ### Bracketing a point by consecutive terms -/

/-- A sequence with `ξ 0 ≤ x ≤ ξ N` and `0 < N` has two consecutive terms that bracket `x`:
`ξ i ≤ x ≤ ξ (i + 1)` for some `i < N`. The sequence need not be monotone. For a monotone
sequence this is `Monotone.exists_mem_Icc_adjacent`. -/
theorem exists_adjacent_bracket {α : Type*} [LinearOrder α] (ξ : ℕ → α) {x : α} {N : ℕ}
    (hN : 0 < N) (h0 : ξ 0 ≤ x) (hx : x ≤ ξ N) : ∃ i < N, ξ i ≤ x ∧ x ≤ ξ (i + 1) := by
  induction N with
  | zero => exact absurd hN (lt_irrefl 0)
  | succ n ih =>
    rcases le_or_gt x (ξ n) with hxn | hxn
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨0, by omega, h0, hx⟩
      · obtain ⟨i, hi, hi₁, hi₂⟩ := ih hn hxn
        exact ⟨i, by omega, hi₁, hi₂⟩
    · exact ⟨n, by omega, hxn.le, hx⟩

/-! ### The bound from mean value points -/

/-- **The bound from mean value points.** Let the centres `c₀ + i h`, `i ≤ N`, carry the centred
differences of order `m` of `F 0`, all at most `S` in absolute value, and let
`F 0, ..., F (m + 2)` be a chain of derivatives on the union
`[c₀ - m h / 2, c₀ + N h + m h / 2]` of the stencils, with `|F (m + 2)| ≤ B` there. Then on
`[c₀ + m h / 2, c₀ + N h - m h / 2]`
`|F m| ≤ S + ((m + 1) h)² / 8 · B`.

This is the extension to order `m` of the argument that Hou, Wang and Yang print for `f_θ`
(p. 67). It is weaker than `abs_le_of_centralDiff_grid`, which has the same hypotheses, the
constant `(m + 3) / 24` in place of `(m + 1)² / 8`, and the interval `[c₀, c₀ + N h]`.

Each difference is `F m` at a point `ξ_i` of its stencil (`exists_centralDiff_eq`). The point
`x` lies between two consecutive `ξ_i`, `ξ_{i+1}` (`exists_adjacent_bracket`), which are at most
`(m + 1) h` apart, and `abs_le_of_abs_endpoint_le` interpolates between them. -/
theorem abs_le_of_centralDiff_meanValue {F : ℕ → ℝ → ℝ} {c₀ h B S x : ℝ} {N : ℕ} (m : ℕ)
    (hh : 0 < h) (hN : 0 < N)
    (hF : ∀ k < m + 2, ∀ y ∈ Icc (c₀ - m * h / 2) (c₀ + N * h + m * h / 2),
      HasDerivAt (F k) (F (k + 1) y) y)
    (hB : ∀ y ∈ Icc (c₀ - m * h / 2) (c₀ + N * h + m * h / 2), |F (m + 2) y| ≤ B)
    (hS : ∀ i ≤ N, |centralDiff h m (F 0) (c₀ + i * h)| ≤ S)
    (hx : x ∈ Icc (c₀ + m * h / 2) (c₀ + N * h - m * h / 2)) :
    |F m x| ≤ S + ((m + 1) * h) ^ 2 / 8 * B := by
  -- the stencil of the centre `c₀ + i h` lies in the sampled interval
  have hsub : ∀ i ≤ N, Icc (c₀ + i * h - m * h / 2) (c₀ + i * h + m * h / 2) ⊆
      Icc (c₀ - m * h / 2) (c₀ + N * h + m * h / 2) := fun i hi y hy ↦ by
    have hi0 : 0 ≤ (i : ℝ) * h := mul_nonneg (Nat.cast_nonneg i) hh.le
    have hiN : (i : ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh.le
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  -- a mean value point in every stencil
  have hex : ∀ i : ℕ, ∃ ξ : ℝ, i ≤ N →
      ξ ∈ Icc (c₀ + i * h - m * h / 2) (c₀ + i * h + m * h / 2) ∧ |F m ξ| ≤ S := by
    intro i
    by_cases hi : i ≤ N
    · obtain ⟨ξ, hξ, hξeq⟩ := exists_centralDiff_eq (F := F) (c := c₀ + i * h) m hh
        (fun k hk y hy ↦ hF k (by omega) y (hsub i hi hy))
      exact ⟨ξ, fun _ ↦ ⟨hξ, by rw [← hξeq]; exact hS i hi⟩⟩
    · exact ⟨0, fun h' ↦ absurd h' hi⟩
  choose ξ hξ using hex
  -- the first point lies left of `x` and the last one right of it
  have h0 : ξ 0 ≤ c₀ + m * h / 2 := by simpa using (hξ 0 (Nat.zero_le N)).1.2
  have hlast : c₀ + N * h - m * h / 2 ≤ ξ N := (hξ N le_rfl).1.1
  obtain ⟨i, hi, hi₁, hi₂⟩ := exists_adjacent_bracket ξ hN (h0.trans hx.1) (hx.2.trans hlast)
  have hξi := hξ i hi.le
  have hξi1 := hξ (i + 1) (Nat.succ_le_of_lt hi)
  have hlo : c₀ - m * h / 2 ≤ ξ i := (hsub i hi.le hξi.1).1
  have hup : ξ (i + 1) ≤ c₀ + N * h + m * h / 2 :=
    (hsub (i + 1) (Nat.succ_le_of_lt hi) hξi1.1).2
  rw [Nat.cast_add_one] at hξi1
  -- the two points are at most `(m + 1) h` apart
  have hlen : ξ (i + 1) - ξ i ≤ (m + 1) * h := by linarith [hξi.1.1, hξi1.1.2]
  have hlen0 : 0 ≤ ξ (i + 1) - ξ i := by linarith
  have hsubi : Icc (ξ i) (ξ (i + 1)) ⊆ Icc (c₀ - m * h / 2) (c₀ + N * h + m * h / 2) :=
    fun y hy ↦ ⟨hlo.trans hy.1, hy.2.trans hup⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x (hsubi ⟨hi₁, hi₂⟩))
  -- linear interpolation of `F m` between the two points
  have hfin := abs_le_of_abs_endpoint_le (f := F m) (f' := F (m + 1)) (f'' := F (m + 2))
    (a := ξ i) (b := ξ (i + 1)) (M := B)
    (fun y hy ↦ (hF m (by omega) y (hsubi hy)).continuousAt.continuousWithinAt)
    (fun y hy ↦ hF m (by omega) y (hsubi (Ioo_subset_Icc_self hy)))
    (fun y hy ↦ hF (m + 1) (by omega) y (hsubi (Ioo_subset_Icc_self hy)))
    (fun y hy ↦ hB y (hsubi (Ioo_subset_Icc_self hy))) hξi.2 hξi1.2 ⟨hi₁, hi₂⟩
  have hsq : (ξ (i + 1) - ξ i) ^ 2 ≤ ((m + 1) * h) ^ 2 := pow_le_pow_left₀ hlen0 hlen 2
  linarith [mul_le_mul_of_nonneg_left hsq hB0]

/-- **The printed case: first differences.** Let `f = F 0` have the derivatives `F 1`, `F 2`,
`F 3` on `[x₀, x₀ + (N + 1) h]`, with `|F 3| ≤ B`, and let the first difference quotients on the
nodes `x₀, x₀ + h, ..., x₀ + (N + 1) h` be at most `S` in absolute value. Then on
`[x₀ + h, x₀ + N h]`
`|f'| ≤ S + (2 h)² / 8 · B`.

This is the estimate of `f_θ` in Section 7.3 of Hou, Wang and Yang (p. 67), read on one grid
line `β = β_i`: the mean value points of consecutive cells are less than `2 h` apart. It is
`abs_le_of_centralDiff_meanValue` at order one, with the centres at the midpoints of the
cells. -/
theorem abs_deriv_le_of_first_differences {F : ℕ → ℝ → ℝ} {x₀ h B S x : ℝ} {N : ℕ}
    (hh : 0 < h) (hN : 0 < N)
    (hF : ∀ k < 3, ∀ y ∈ Icc x₀ (x₀ + (N + 1) * h), HasDerivAt (F k) (F (k + 1) y) y)
    (hB : ∀ y ∈ Icc x₀ (x₀ + (N + 1) * h), |F 3 y| ≤ B)
    (hS : ∀ i ≤ N, |(F 0 (x₀ + (i + 1) * h) - F 0 (x₀ + i * h)) / h| ≤ S)
    (hx : x ∈ Icc (x₀ + h) (x₀ + N * h)) : |F 1 x| ≤ S + (2 * h) ^ 2 / 8 * B := by
  have key : |F 1 x| ≤ S + ((((1 : ℕ) : ℝ) + 1) * h) ^ 2 / 8 * B := by
    refine abs_le_of_centralDiff_meanValue (F := F) (c₀ := x₀ + h / 2) (N := N) 1 hh hN
      ?_ ?_ ?_ ?_
    · intro k hk y hy
      push_cast at hy
      exact hF k hk y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · intro y hy
      push_cast at hy
      exact hB y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · intro i hi
      rw [centralDiff_one, show x₀ + h / 2 + (i : ℝ) * h + h / 2 = x₀ + (i + 1) * h by ring,
        show x₀ + h / 2 + (i : ℝ) * h - h / 2 = x₀ + i * h by ring]
      exact hS i hi
    · push_cast
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  push_cast at key
  exact key.trans_eq (by ring)

/-! ### The two constants -/

/-- The constant `(m + 3) / 24` of the centred bound is at most the constant `(m + 1)² / 8` of
the bound from mean value points, for every order `m`. -/
theorem add_three_div_le_add_one_sq_div (m : ℕ) :
    ((m : ℝ) + 3) / 24 ≤ ((m : ℝ) + 1) ^ 2 / 8 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_nonneg hm hm]

/-- The allowance `((m + 3) / 24) h² B` of `abs_le_of_centralDiff_grid` is at most the allowance
`((m + 1) h)² / 8 · B` of `abs_le_of_centralDiff_meanValue`, for `B ≥ 0`. -/
theorem boxAverage_allowance_le_meanValue_allowance (m : ℕ) (h : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ((m : ℝ) + 3) / 24 * h ^ 2 * B ≤ (((m : ℝ) + 1) * h) ^ 2 / 8 * B := by
  have h1 := mul_le_mul_of_nonneg_right (add_three_div_le_add_one_sq_div m)
    (mul_nonneg (sq_nonneg h) hB)
  linarith

/-- At order `8` the allowance from mean value points is `81 h² / 8` and the centred allowance
is `11 h² / 24`. Their ratio is `243 / 11`, about `22.09`. -/
theorem meanValue_div_boxAverage_eight :
    ((8 : ℝ) + 1) ^ 2 / 8 / (((8 : ℝ) + 3) / 24) = 243 / 11 := by
  norm_num

end PDE.Analysis.Approximation
