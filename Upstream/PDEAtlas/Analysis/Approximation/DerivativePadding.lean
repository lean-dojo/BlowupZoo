/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Upstream.PDEAtlas.Analysis.Approximation.FiniteDifference

/-!
# The downward recursion of derivative bounds and its padding

## Motivation

The bound of a derivative of order `j` from finite differences needs a bound of order `j + 2`
on a larger interval. Starting from bounds of two high orders, how many extra grid layers must
the samples and the two starting bounds cover so that all lower orders are bounded on the
target interval?

## The idea

The bound of order `j` on an interval uses the centred differences whose centres bracket the
interval, and it needs the bound of order `j + 2` on the union of their stencils. That union is
larger by `⌈j / 2⌉` grid steps on each side: an even order `j = 2 r` has stencils of radius `r`,
and an odd order `j = 2 r - 1` has stencils of radius `r - 1 / 2` whose centres lie half a step
outside. So if order `j` is wanted on the target interval enlarged by `p_j` steps, order
`j + 2` is needed with `p_{j+2} = p_j + ⌈j / 2⌉`. With `p_0 = p_1 = 0` this gives
`p_j = r (r - 1) / 2` for `r = ⌈j / 2⌉`. To bound the orders `0, ..., k` one starts from the
orders `k + 1` and `k + 2`, on the enlargement by
`P(k) = max (p_{k+1}, p_{k+2}) = q (q + 1) / 2`, `q = ⌈k / 2⌉`: ten layers for `k = 8` and
fifteen for `k = 10`.

The recursion itself is a descending induction. The bounds of orders `k + 1` and `k + 2` are
given. The bound of order `j ≤ k` follows from the bound of order `j + 2` by
`abs_le_of_centralDiff_grid`, on the nested intervals above.

## Main results

* `paddingLayers`, `derivativePadding`: the numbers `p_j` and `P(k)`.
* `paddingLayers_eq_choose` (all `j`): `p_j = C(⌈j / 2⌉, 2)`.
* `derivativePadding_eq` (all `k`): `P(k) = q (q + 1) / 2` with `q = ⌈k / 2⌉`.
  `derivativePadding_eight` and `derivativePadding_ten` are the values `10` and `15`.
* `abs_le_of_downward_recursion` (all chains, all nested families of intervals): the bounds
  `R j ≥ S j + ((j + 3) / 24) h² R (j + 2)` hold for all orders `j ≤ k + 2` when they hold for
  the two seed orders.
* `abs_le_of_padded_grid` (all chains, uniform grid with `P(k)` layers of padding): the same
  with the intervals `I_{p_j}` of the padding count, and with `S j` a bound of all differences
  of order `j` that fit in the samples.

## Relations

The one step of the recursion is `abs_le_of_centralDiff_grid` of the module `FiniteDifference`.
`abs_le_of_padded_grid` is `abs_le_of_downward_recursion` for the intervals
`[x₀ + (P - p_j) h, x₀ + (N + P + p_j) h]`.

The statements follow the note `docs/technical_notes/matrix_func.md`, lines 415 to 487, of the
code of Hou, Wang and Yang for arXiv:2509.25116v3 (commit `1e20aa4`). `derivativePadding` is
`derivative_padding` of `src/Matrix_Func.jl`, and the recursion is `get_Wk∞_norm_lst` with two
seed bounds in its first slot and nothing in the second. The paper says only that the orders
twelve, ten and eight are estimated recursively (Section 7.3, p. 67) and does not mention the
padding.

## What stays open

The recursion with a correction across a second variable, explicit or by a frequency, is the
same induction with `abs_le_of_centralDiff_grid₂` or
`abs_le_of_centralDiff_of_transverse_mem_trigSums` as its step. It is not stated here. With
more than `P(k)` layers of padding the theorem applies to a larger target interval, which gives
all orders on the common enlargement, as the note says.
-/

@[expose] public section

namespace PDE.Analysis.Approximation

open Set

/-! ### The padding count -/

/-- The number `p_j` of grid layers beyond the target interval on which the bound of order `j`
of the downward recursion holds: `p_0 = p_1 = 0` and `p_{j+2} = p_j + ⌈j / 2⌉`. -/
def paddingLayers : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | j + 2 => paddingLayers j + (j + 1) / 2

/-- The recursion of the padding count: `p_{j+2} = p_j + ⌈j / 2⌉`. -/
theorem paddingLayers_add_two (j : ℕ) :
    paddingLayers (j + 2) = paddingLayers j + (j + 1) / 2 :=
  rfl

/-- The padding count in closed form: `p_j = C(⌈j / 2⌉, 2) = r (r - 1) / 2` for
`r = ⌈j / 2⌉`. -/
theorem paddingLayers_eq_choose : ∀ j : ℕ, paddingLayers j = ((j + 1) / 2).choose 2
  | 0 => by decide
  | 1 => by decide
  | j + 2 => by
    rw [paddingLayers_add_two, paddingLayers_eq_choose j,
      show (j + 2 + 1) / 2 = (j + 1) / 2 + 1 by omega, Nat.choose_succ_succ',
      Nat.choose_one_right]
    exact Nat.add_comm _ _

/-- The padding count does not decrease with the order. -/
theorem paddingLayers_mono : Monotone paddingLayers := fun i j hij ↦ by
  rw [paddingLayers_eq_choose, paddingLayers_eq_choose]
  exact Nat.choose_le_choose 2 (by omega)

/-- The padding `P(k) = max (p_{k+1}, p_{k+2})` that the two seed bounds of orders `k + 1` and
`k + 2` must cover so that the orders `0, ..., k` are bounded on the target interval. This is
`derivative_padding` of the code of Hou, Wang and Yang. -/
def derivativePadding (k : ℕ) : ℕ :=
  max (paddingLayers (k + 1)) (paddingLayers (k + 2))

/-- The maximum is attained by the higher seed order: `P(k) = p_{k+2}`. -/
theorem derivativePadding_eq_paddingLayers (k : ℕ) :
    derivativePadding k = paddingLayers (k + 2) :=
  max_eq_right (paddingLayers_mono (Nat.le_succ (k + 1)))

/-- **The padding in closed form**: `P(k) = q (q + 1) / 2` with `q = ⌈k / 2⌉`. -/
theorem derivativePadding_eq (k : ℕ) :
    derivativePadding k = (k + 1) / 2 * ((k + 1) / 2 + 1) / 2 := by
  rw [derivativePadding_eq_paddingLayers, paddingLayers_eq_choose,
    show (k + 2 + 1) / 2 = (k + 1) / 2 + 1 by omega, Nat.choose_two_right, Nat.add_sub_cancel,
    Nat.mul_comm]

/-- Refinement through order eight needs ten layers. -/
theorem derivativePadding_eight : derivativePadding 8 = 10 := by decide

/-- Refinement through order ten needs fifteen layers. -/
theorem derivativePadding_ten : derivativePadding 10 = 15 := by decide

/-! ### The downward recursion -/

/-- **The downward recursion on nested intervals.** Let `F 0, ..., F (k + 2)` be a chain of
derivatives on `[A, B]`. For every order `j ≤ k + 2` let `[lo j, up j]` be the interval on which
order `j` is to be bounded, and for `j ≤ k` let the centres `c j + i h`, `i ≤ n j`, of the
centred differences of order `j` bracket `[lo j, up j]`, with their stencils inside
`[lo (j + 2), up (j + 2)]` and inside `[A, B]`. Let `S j` bound these differences, and let
`R j ≥ S j + ((j + 3) / 24) h² R (j + 2)` for `j ≤ k`. If `R (k + 1)` and `R (k + 2)` bound
`F (k + 1)` and `F (k + 2)` on their intervals, then `R j` bounds `F j` on `[lo j, up j]` for
every `j ≤ k + 2`.

This is the recursion of `get_Wk∞_norm_lst` from two seed bounds: order `k` is refined with the
second seed, order `k - 1` with the first, and each lower order with the bound two orders up.
The proof is a descending induction with `abs_le_of_centralDiff_grid` as its step. -/
theorem abs_le_of_downward_recursion {F : ℕ → ℝ → ℝ} {h A B : ℝ} {k : ℕ}
    {lo up c S R : ℕ → ℝ} {n : ℕ → ℕ} (hh : 0 < h)
    (hF : ∀ i < k + 2, ∀ y ∈ Icc A B, HasDerivAt (F i) (F (i + 1) y) y)
    (hn : ∀ j ≤ k, 0 < n j)
    (hcover : ∀ j ≤ k, c j ≤ lo j ∧ up j ≤ c j + n j * h)
    (hstencil : ∀ j ≤ k,
      lo (j + 2) ≤ c j - j * h / 2 ∧ c j + n j * h + j * h / 2 ≤ up (j + 2))
    (hdom : ∀ j ≤ k, A ≤ lo (j + 2) ∧ up (j + 2) ≤ B)
    (hS : ∀ j ≤ k, ∀ i ≤ n j, |centralDiff h j (F 0) (c j + i * h)| ≤ S j)
    (hR : ∀ j ≤ k, S j + (j + 3) / 24 * h ^ 2 * R (j + 2) ≤ R j)
    (hseed₁ : ∀ y ∈ Icc (lo (k + 1)) (up (k + 1)), |F (k + 1) y| ≤ R (k + 1))
    (hseed₂ : ∀ y ∈ Icc (lo (k + 2)) (up (k + 2)), |F (k + 2) y| ≤ R (k + 2)) :
    ∀ j ≤ k + 2, ∀ y ∈ Icc (lo j) (up j), |F j y| ≤ R j := by
  -- induction on the distance `d` of the order `j` from the top order `k + 2`
  suffices H : ∀ d j, j + d = k + 2 → ∀ y ∈ Icc (lo j) (up j), |F j y| ≤ R j from
    fun j hj y hy ↦ H (k + 2 - j) j (by omega) y hy
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j hjd y hy
    rcases d with _ | _ | d
    · obtain rfl : j = k + 2 := by omega
      exact hseed₂ y hy
    · obtain rfl : j = k + 1 := by omega
      exact hseed₁ y hy
    · have hjk : j ≤ k := by omega
      -- the bound two orders up, on its interval
      have hup : ∀ z ∈ Icc (lo (j + 2)) (up (j + 2)), |F (j + 2) z| ≤ R (j + 2) :=
        ih d (by omega) (j + 2) (by omega)
      have hsub : Icc (c j - j * h / 2) (c j + n j * h + j * h / 2) ⊆
          Icc (lo (j + 2)) (up (j + 2)) := fun z hz ↦
        ⟨(hstencil j hjk).1.trans hz.1, hz.2.trans (hstencil j hjk).2⟩
      have hsubAB : Icc (lo (j + 2)) (up (j + 2)) ⊆ Icc A B := fun z hz ↦
        ⟨(hdom j hjk).1.trans hz.1, hz.2.trans (hdom j hjk).2⟩
      have hb := abs_le_of_centralDiff_grid (F := F) (c₀ := c j) (N := n j) (B := R (j + 2))
        (S := S j) j hh (hn j hjk) (fun i hij z hz ↦ hF i (by omega) z (hsubAB (hsub hz)))
        (fun z hz ↦ hup z (hsub hz)) (hS j hjk)
        ⟨(hcover j hjk).1.trans hy.1, hy.2.trans (hcover j hjk).2⟩
      exact hb.trans (hR j hjk)

/-- **The downward recursion on a padded uniform grid.** Let the samples be at `x₀ + i h`,
`i ≤ N + 2 P`, with `P = derivativePadding k`, so that the target interval
`[x₀ + P h, x₀ + (N + P) h]` of `N` cells has `P` layers of padding on each side. Let
`F 0, ..., F (k + 2)` be a chain of derivatives on the sampled interval, let `S j` bound all
centred differences of order `j ≤ k` whose stencils fit in the samples, and let
`R j ≥ S j + ((j + 3) / 24) h² R (j + 2)` for `j ≤ k`. If `R (k + 1)` and `R (k + 2)` bound
`F (k + 1)` and `F (k + 2)` on the sampled interval, then for every `j ≤ k + 2`
`|F j| ≤ R j` on `[x₀ + (P - p_j) h, x₀ + (N + P + p_j) h]`,
the target interval enlarged by `p_j = paddingLayers j` layers. In particular all orders are
bounded on the target interval.

The stencil that starts at the sample `s` has the centre `x₀ + (s + j / 2) h`. The differences
used at order `j` start at `s = P - p_{j+2}, ..., N + P + p_{j+2} - j`, a part of all
differences that fit, as the note says. The code takes the maximum over all of them. -/
theorem abs_le_of_padded_grid {F : ℕ → ℝ → ℝ} {x₀ h : ℝ} {k N : ℕ} {S R : ℕ → ℝ} (hh : 0 < h)
    (hN : 0 < N)
    (hF : ∀ i < k + 2, ∀ y ∈ Icc x₀ (x₀ + (N + 2 * derivativePadding k) * h),
      HasDerivAt (F i) (F (i + 1) y) y)
    (hS : ∀ j ≤ k, ∀ s : ℕ, s + j ≤ N + 2 * derivativePadding k →
      |centralDiff h j (F 0) (x₀ + (s + j / 2) * h)| ≤ S j)
    (hR : ∀ j ≤ k, S j + (j + 3) / 24 * h ^ 2 * R (j + 2) ≤ R j)
    (hseed₁ : ∀ y ∈ Icc x₀ (x₀ + (N + 2 * derivativePadding k) * h),
      |F (k + 1) y| ≤ R (k + 1))
    (hseed₂ : ∀ y ∈ Icc x₀ (x₀ + (N + 2 * derivativePadding k) * h),
      |F (k + 2) y| ≤ R (k + 2)) :
    ∀ j ≤ k + 2, ∀ y ∈ Icc (x₀ + ((derivativePadding k : ℝ) - paddingLayers j) * h)
      (x₀ + ((N : ℝ) + derivativePadding k + paddingLayers j) * h), |F j y| ≤ R j := by
  -- the padding of every order up to `k + 2` is at most `P`
  have hPle : ∀ j ≤ k + 2, paddingLayers j ≤ derivativePadding k := fun j hj ↦ by
    rw [derivativePadding_eq_paddingLayers]
    exact paddingLayers_mono hj
  generalize derivativePadding k = P at hF hS hseed₁ hseed₂ hPle ⊢
  have hPleR : ∀ j ≤ k + 2, (paddingLayers j : ℝ) ≤ P := fun j hj ↦ by
    exact_mod_cast hPle j hj
  -- the two relations between `p_j`, `p_{j+2}`, `⌈j / 2⌉` and the parity of `j`, in `ℝ`
  have hrel : ∀ j : ℕ, (paddingLayers (j + 2) : ℝ) = paddingLayers j + ((j + 1) / 2 : ℕ) :=
    fun j ↦ by exact_mod_cast paddingLayers_add_two j
  have hpar : ∀ j : ℕ, ((j % 2 : ℕ) : ℝ) + j = 2 * ((j + 1) / 2 : ℕ) := fun j ↦ by
    exact_mod_cast (by omega : j % 2 + j = 2 * ((j + 1) / 2))
  have hmul : ∀ {s t : ℝ}, s ≤ t → x₀ + s * h ≤ x₀ + t * h := fun hst ↦ by
    linarith [mul_le_mul_of_nonneg_right hst hh.le]
  -- every interval of the family lies in the sampled interval
  have hsubJ : ∀ j ≤ k + 2, Icc (x₀ + ((P : ℝ) - paddingLayers j) * h)
      (x₀ + ((N : ℝ) + P + paddingLayers j) * h) ⊆ Icc x₀ (x₀ + ((N : ℝ) + 2 * P) * h) :=
    fun j hj y hy ↦
      ⟨by linarith [hy.1, mul_nonneg (sub_nonneg.mpr (hPleR j hj)) hh.le],
        hy.2.trans (hmul (by linarith [hPleR j hj]))⟩
  refine abs_le_of_downward_recursion (A := x₀) (B := x₀ + ((N : ℝ) + 2 * P) * h)
    (lo := fun j ↦ x₀ + ((P : ℝ) - paddingLayers j) * h)
    (up := fun j ↦ x₀ + ((N : ℝ) + P + paddingLayers j) * h)
    (c := fun j ↦ x₀ + ((P : ℝ) - paddingLayers (j + 2) + j / 2) * h)
    (n := fun j ↦ N + 2 * paddingLayers j + j % 2) (S := S) (R := R) hh hF
    (fun j _ ↦ by show 0 < N + 2 * paddingLayers j + j % 2; omega)
    (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj i hi ↦ ?_) hR
    (fun y hy ↦ hseed₁ y (hsubJ (k + 1) (by omega) hy))
    (fun y hy ↦ hseed₂ y (hsubJ (k + 2) le_rfl hy))
  · -- the centres bracket the interval of order `j`
    show x₀ + ((P : ℝ) - paddingLayers (j + 2) + j / 2) * h ≤
        x₀ + ((P : ℝ) - paddingLayers j) * h ∧
      x₀ + ((N : ℝ) + P + paddingLayers j) * h ≤
        x₀ + ((P : ℝ) - paddingLayers (j + 2) + j / 2) * h +
          ((N + 2 * paddingLayers j + j % 2 : ℕ) : ℝ) * h
    have hr := hrel j
    have hp := hpar j
    have hr0 : (0 : ℝ) ≤ ((j % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast
    refine ⟨hmul (by linarith), ?_⟩
    have := mul_le_mul_of_nonneg_right (by linarith : (N : ℝ) + P + paddingLayers j ≤
      (P : ℝ) - paddingLayers (j + 2) + j / 2 + (N + 2 * paddingLayers j + ((j % 2 : ℕ) : ℝ)))
      hh.le
    linarith
  · -- the stencils of order `j` lie in the interval of order `j + 2`
    show x₀ + ((P : ℝ) - paddingLayers (j + 2)) * h ≤
        x₀ + ((P : ℝ) - paddingLayers (j + 2) + j / 2) * h - j * h / 2 ∧
      x₀ + ((P : ℝ) - paddingLayers (j + 2) + j / 2) * h +
          ((N + 2 * paddingLayers j + j % 2 : ℕ) : ℝ) * h + j * h / 2 ≤
        x₀ + ((N : ℝ) + P + paddingLayers (j + 2)) * h
    have hr := hrel j
    have hp := hpar j
    push_cast
    refine ⟨le_of_eq (by ring), ?_⟩
    have := mul_le_mul_of_nonneg_right (by linarith : (P : ℝ) - paddingLayers (j + 2) + j / 2 +
      (N + 2 * paddingLayers j + ((j % 2 : ℕ) : ℝ)) + j / 2 ≤
      (N : ℝ) + P + paddingLayers (j + 2)) hh.le
    linarith
  · -- the interval of order `j + 2` lies in the sampled interval
    show x₀ ≤ x₀ + ((P : ℝ) - paddingLayers (j + 2)) * h ∧
      x₀ + ((N : ℝ) + P + paddingLayers (j + 2)) * h ≤ x₀ + ((N : ℝ) + 2 * P) * h
    have hP2 := hPleR (j + 2) (by omega)
    exact ⟨by linarith [mul_nonneg (sub_nonneg.mpr hP2) hh.le], hmul (by linarith)⟩
  · -- the difference at the centre `c j + i h` starts at the sample `P - p_{j+2} + i`
    have hi' : i ≤ N + 2 * paddingLayers j + j % 2 := hi
    have hadd := paddingLayers_add_two j
    have hP2 : paddingLayers (j + 2) ≤ P := hPle (j + 2) (by omega)
    have e : x₀ + ((P : ℝ) - paddingLayers (j + 2) + j / 2) * h + i * h =
        x₀ + (((P - paddingLayers (j + 2) + i : ℕ) : ℝ) + j / 2) * h := by
      rw [Nat.cast_add, Nat.cast_sub hP2]
      ring
    change |centralDiff h j (F 0) (x₀ + ((P : ℝ) - paddingLayers (j + 2) + j / 2) * h + i * h)| ≤
      S j
    rw [e]
    exact hS j hj (P - paddingLayers (j + 2) + i) (by omega)

end PDE.Analysis.Approximation
