/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.FirstStages
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The polar stencil of a profile moved from the data to the modes

## Motivation

The polar first stage of a profile is the sum of the integer stencil of its radial rows
against the mode values (`abs_profRow_one_sub_stage_le`). The row program of the operator
part of the residuals of (4.77) of arXiv:2509.25116v3 (p. 43) does not form the stencil of
the data. It combines the radial rows themselves with the coefficients
`3 c_i + (i+1) c_{i+1} - i c_{i-1}` of the mode values (`polTransposed`). Is this the same
number, and what is its error?

## The idea

Summation by parts. The stencil `S_m = 3 x_m + m x_{m-1} - (m+1) x_{m+1}` of a column `x`
that vanishes from the index `M` on, summed against any sequence `y` over `m ≤ M`, is the
sum over `i < M` of `x_i (3 y_i + (i+1) y_{i+1} - i y_{i-1})`: each `x_i` is collected from
the three rows `m = i`, `i + 1`, `i - 1`. So `-2 μ_l` times the polar first stage is a first
stage of the radial data with the transposed modes `3 κ_i + (i+1) κ_{i+1} - i κ_{i-1}`, and
the general first stage applies with the weight `3 w_i + (i+1) w_{i+1} + i w_{i-1}`.

## Main results

* `zeroExt_of_lt`, `zeroExt_of_le` (all columns): the two cases of the extension by zero.
* `sum_range_succ_stencil` (all sequences that vanish from `M` on, all coefficient
  sequences): summation by parts for a stencil with three terms.
* `sum_profPolarStencil_mul` (all integer columns, all real sequences): the stencil of a
  profile moved to the other factor.
* `profTransposed`, `neg_two_mul_profRow_one_eq` (all profiles with integer radial data, all
  families of functions, every `β`): `-2 μ_l` times the polar first stage as a first stage of
  the radial data, with no error.
* `abs_profTransposed_sub_le` (all families with a bound on three modes): the error of a
  transposed mode.
* `abs_profRow_one_sub_transposed_stage_le` (all profiles with integer radial data): the
  polar first stage against the integer that the program forms.
* `cast_transposed_coef_sub` (all natural coefficients with `c (i-1) ≤ 2 b`, `i ≤ N₁`): the
  biased natural number `3 c_i + (i+1) c_{i+1} + 2 b N₁ - i c_{i-1}` without the bias
  `(2 N₁ + 4) b`.

## Relations

`profPolarStencil`, `zeroExt`, `neg_two_mul_overwrittenPolar_eq_stencil`,
`abs_sum_range_mul_sub_stage_le`, `abs_profRow_one_sub_stage_le`
(`Exact/InverseResidual/FirstStages.lean`); `Determinant.profRow`
(`Determinant/ProfileLaurent.lean`). The program's coefficient function is
`InverseResidual.polTransposed` (`Exact/InverseResidual/OperatorRowPrograms.lean`), which
unfolds to the natural number of `cast_transposed_coef_sub`; this module does not import
the program. The mode bounds for `sinMode` and `sinModeDeriv` are
`abs_sinMode_node_sub_le`, `abs_sinModeDeriv_node_sub_le`
(`Exact/InverseResidual/NodeModes.lean`).

## What stays open

The same move for the stencil of an even field is not written: the program stores the polar
numerators of the fields. The decoding of `polTransposed` itself and the bound
`c (i-1) ≤ 2 b` for the coefficients of the profile are left to the module that proves the
program sound.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open Finset
open NavierStokes.SpectralProfile (CandidateCoefficients evenAngularEigenvalue)
open NavierStokes.Nonuniqueness.Determinant (profRow)

/-! ### The extension by zero -/

/-- A column read as zero from the index `M` on is the column itself below `M`. -/
theorem zeroExt_of_lt {M : ℕ} (x : ℕ → ℤ) {i : ℕ} (h : i < M) : zeroExt M x i = x i := by
  unfold zeroExt
  rw [ite_eq_left h]

/-- A column read as zero from the index `M` on vanishes from `M` on. -/
theorem zeroExt_of_le {M : ℕ} (x : ℕ → ℤ) {i : ℕ} (h : M ≤ i) : zeroExt M x i = 0 := by
  unfold zeroExt
  rw [ite_eq_right (Nat.not_lt.mpr h)]

/-! ### Summation by parts -/

/-- **Summation by parts for a stencil with three terms.** For a real sequence `z` that
vanishes from the index `M` on and coefficient sequences `f`, `g`, `h` with `g 0 = 0`: the sum
over `m ≤ M` of `f_m z_m + g_m z_{m-1} - h_m z_{m+1}` is the sum over `i < M` of
`(f_i + g_{i+1} - h_{i-1}) z_i`, where the last coefficient is absent for `i = 0`. -/
theorem sum_range_succ_stencil (M : ℕ) {z : ℕ → ℝ} (hz : ∀ i, M ≤ i → z i = 0)
    (f g h : ℕ → ℝ) (hg : g 0 = 0) :
    ∑ m ∈ range (M + 1), (f m * z m + g m * z (m - 1) - h m * z (m + 1)) =
      ∑ i ∈ range M, (f i + g (i + 1) - (if 1 ≤ i then h (i - 1) else 0)) * z i := by
  have h1 : ∑ m ∈ range (M + 1), f m * z m = ∑ i ∈ range M, f i * z i := by
    rw [sum_range_succ, hz M le_rfl, mul_zero, add_zero]
  have h2 : ∑ m ∈ range (M + 1), g m * z (m - 1) = ∑ i ∈ range M, g (i + 1) * z i := by
    rw [sum_range_succ', hg, zero_mul, add_zero]
    exact sum_congr rfl fun i _ ↦ by rw [Nat.add_sub_cancel]
  have h3 : ∑ m ∈ range (M + 1), h m * z (m + 1) =
      ∑ i ∈ range M, (if 1 ≤ i then h (i - 1) else 0) * z i := by
    rw [sum_range_succ, hz (M + 1) (Nat.le_succ M), mul_zero, add_zero]
    cases M with
    | zero => rw [sum_range_zero, sum_range_zero]
    | succ K =>
      rw [sum_range_succ, hz (K + 1) le_rfl, mul_zero, add_zero,
        sum_range_succ' (fun i ↦ (if 1 ≤ i then h (i - 1) else 0) * z i),
        ite_eq_right (show ¬ 1 ≤ 0 by omega), zero_mul, add_zero]
      exact sum_congr rfl fun i _ ↦ by
        rw [ite_eq_left (show 1 ≤ i + 1 by omega), Nat.add_sub_cancel]
  rw [sum_sub_distrib, sum_add_distrib, h1, h2, h3, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

/-- **The stencil of a profile moved to the other factor.** For an integer column `x` with
`M` modes and every real sequence `y`: the sum over `m ≤ M` of the stencil of `x` times `y_m`
is the sum over `i < M` of `x_i (3 y_i + (i+1) y_{i+1} - i y_{i-1})`. -/
theorem sum_profPolarStencil_mul (M : ℕ) (x : ℕ → ℤ) (y : ℕ → ℝ) :
    ∑ m ∈ range (M + 1), (profPolarStencil M x m : ℝ) * y m =
      ∑ i ∈ range M,
        (x i : ℝ) * (3 * y i + ((i : ℝ) + 1) * y (i + 1) - (i : ℝ) * y (i - 1)) := by
  have hz : ∀ i, M ≤ i → ((zeroExt M x i : ℤ) : ℝ) = 0 := fun i hi ↦ by
    rw [zeroExt_of_le x hi, Int.cast_zero]
  have e := sum_range_succ_stencil M (z := fun i ↦ ((zeroExt M x i : ℤ) : ℝ)) hz
    (fun m ↦ 3 * y m) (fun m ↦ (m : ℝ) * y m) (fun m ↦ ((m : ℝ) + 1) * y m)
    (by rw [Nat.cast_zero, zero_mul])
  have el : ∀ m ∈ range (M + 1), (profPolarStencil M x m : ℝ) * y m =
      3 * y m * (zeroExt M x m : ℝ) + (m : ℝ) * y m * (zeroExt M x (m - 1) : ℝ) -
        ((m : ℝ) + 1) * y m * (zeroExt M x (m + 1) : ℝ) := fun m _ ↦ by
    unfold profPolarStencil
    push_cast
    ring
  have er : ∀ i ∈ range M,
      (3 * y i + ((i + 1 : ℕ) : ℝ) * y (i + 1) -
          (if 1 ≤ i then (((i - 1 : ℕ) : ℝ) + 1) * y (i - 1) else 0)) * (zeroExt M x i : ℝ) =
        (x i : ℝ) * (3 * y i + ((i : ℝ) + 1) * y (i + 1) - (i : ℝ) * y (i - 1)) :=
    fun i hi ↦ by
      rw [zeroExt_of_lt x (mem_range.mp hi)]
      by_cases h1 : 1 ≤ i
      · rw [ite_eq_left h1, Nat.cast_sub h1, Nat.cast_one, sub_add_cancel]
        push_cast
        ring
      · obtain rfl : i = 0 := by omega
        rw [ite_eq_right h1]
        push_cast
        ring
  rw [sum_congr rfl el, e]
  exact sum_congr rfl er

/-! ### The polar first stage of a profile with transposed modes -/

/-- The transposed stencil of a profile on a family `κ` of functions of `β`:
`3 κ_i + (i+1) κ_{i+1} - i κ_{i-1}`. -/
def profTransposed (κ : ℕ → ℝ → ℝ) (i : ℕ) (β : ℝ) : ℝ :=
  3 * κ i β + ((i : ℝ) + 1) * κ (i + 1) β - (i : ℝ) * κ (i - 1) β

/-- **The polar first stage of a profile as a first stage of its radial data.** For a profile
whose radial coefficients at the angular index `l` are `D m l / 2^g`, every family `κ` and
every `β`: `-2 μ_l` times `profRow A 1 κ l β` is the sum over `i < M` of `D i l / 2^g` times
the transposed mode `3 κ_i + (i+1) κ_{i+1} - i κ_{i-1}` at `β`, with no error. -/
theorem neg_two_mul_profRow_one_eq {M L : ℕ} (A : CandidateCoefficients M L)
    {D : ℕ → ℕ → ℤ} {g : ℕ} (l : Fin L) (hD : ∀ m : Fin M, A.radial m l = (D m l : ℝ) / 2 ^ g)
    (κ : ℕ → ℝ → ℝ) (β : ℝ) :
    -(2 * evenAngularEigenvalue l) * profRow A 1 κ l β =
      ∑ i ∈ range M, (D i l : ℝ) / 2 ^ g * profTransposed κ i β := by
  have e : -(2 * evenAngularEigenvalue l) * profRow A 1 κ l β =
      ∑ m ∈ range (M + 1),
        (profPolarStencil M (fun i ↦ D i l) m : ℝ) * (κ m β / 2 ^ g) := by
    change -(2 * evenAngularEigenvalue l) * ∑ m : Fin (M + 1), A.overwrittenPolar m l * κ m β =
      _
    rw [mul_sum, ← Fin.sum_univ_eq_sum_range
      (fun m ↦ (profPolarStencil M (fun i ↦ D i l) m : ℝ) * (κ m β / 2 ^ g)) (M + 1)]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← mul_assoc, neg_two_mul_overwrittenPolar_eq_stencil A l hD m]
    ring
  rw [e, sum_profPolarStencil_mul M (fun i ↦ D i l) (fun m ↦ κ m β / 2 ^ g)]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold profTransposed
  ring

/-- **The error of a transposed mode.** If the three modes `κ_i`, `κ_{i+1}`, `κ_{i-1}` at `β`
are within `w / 2^62` of `c / 2^62` at their indices, then the transposed mode
`3 κ_i + (i+1) κ_{i+1} - i κ_{i-1}` is within `(3 w_i + (i+1) w_{i+1} + i w_{i-1}) / 2^62` of
`(3 c_i + (i+1) c_{i+1} - i c_{i-1}) / 2^62`. -/
theorem abs_profTransposed_sub_le {κ : ℕ → ℝ → ℝ} {β : ℝ} {c w : ℕ → ℝ} {i : ℕ}
    (h0 : |κ i β - c i / 2 ^ 62| ≤ w i / 2 ^ 62)
    (h1 : |κ (i + 1) β - c (i + 1) / 2 ^ 62| ≤ w (i + 1) / 2 ^ 62)
    (h2 : |κ (i - 1) β - c (i - 1) / 2 ^ 62| ≤ w (i - 1) / 2 ^ 62) :
    |profTransposed κ i β -
        (3 * c i + ((i : ℝ) + 1) * c (i + 1) - (i : ℝ) * c (i - 1)) / 2 ^ 62| ≤
      (3 * w i + ((i : ℝ) + 1) * w (i + 1) + (i : ℝ) * w (i - 1)) / 2 ^ 62 := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hi1 : (0 : ℝ) ≤ (i : ℝ) + 1 := by linarith
  have e : profTransposed κ i β -
      (3 * c i + ((i : ℝ) + 1) * c (i + 1) - (i : ℝ) * c (i - 1)) / 2 ^ 62 =
      3 * (κ i β - c i / 2 ^ 62) + ((i : ℝ) + 1) * (κ (i + 1) β - c (i + 1) / 2 ^ 62) -
        (i : ℝ) * (κ (i - 1) β - c (i - 1) / 2 ^ 62) := by
    unfold profTransposed
    ring
  have a0 := abs_le.mp h0
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have p1u := mul_le_mul_of_nonneg_left a1.2 hi1
  have p1l := mul_le_mul_of_nonneg_left a1.1 hi1
  have p2u := mul_le_mul_of_nonneg_left a2.2 hi
  have p2l := mul_le_mul_of_nonneg_left a2.1 hi
  rw [e, abs_le]
  constructor <;> nlinarith [a0.1, a0.2, p1u, p1l, p2u, p2l]

/-- **The polar first stage of a profile against the integer of the program.** For a profile
whose radial coefficients at the angular index `l` are `D m l / 2^g`, a family `κ` and biased
coefficients with the transposed mode `3 κ_i + (i+1) κ_{i+1} - i κ_{i-1}` at `β` within
`w_i 2⁻⁶²` of `(coef_i - bias) / 2^62` for `i < M`: `-2 μ_l` times `profRow A 1 κ l β` is
within `(∑_i |D i l / 2^g| w_i) 2⁻⁶²` of `∑_i D i l (coef_i - bias)` over `2^(g+62)`, the sums
over the `M` radial rows. -/
theorem abs_profRow_one_sub_transposed_stage_le {M L : ℕ} (A : CandidateCoefficients M L)
    {D : ℕ → ℕ → ℤ} {g : ℕ} (l : Fin L) (hD : ∀ m : Fin M, A.radial m l = (D m l : ℝ) / 2 ^ g)
    (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef : ℕ → ℕ} {bias : ℕ} {w : ℕ → ℝ}
    (hκ : ∀ i < M,
      |profTransposed κ i β - ((coef i : ℝ) - bias) / 2 ^ 62| ≤ w i / 2 ^ 62) :
    |-(2 * evenAngularEigenvalue l) * profRow A 1 κ l β -
        (∑ i ∈ range M, (D i l : ℝ) * ((coef i : ℝ) - bias)) / 2 ^ (g + 62)| ≤
      (∑ i ∈ range M, |(D i l : ℝ) / 2 ^ g| * w i) / 2 ^ 62 := by
  rw [neg_two_mul_profRow_one_eq A l hD κ β]
  exact abs_sum_range_mul_sub_stage_le M g (fun i ↦ D i l) hκ

/-! ### The biased coefficient of a transposed mode -/

/-- **The transposed coefficient without its bias.** For natural coefficients `c` at the bias
`b` with `c (i-1) ≤ 2 b` and `i ≤ N₁`: the natural number
`3 c_i + (i+1) c_{i+1} + 2 b N₁ - i c_{i-1}` minus `(2 N₁ + 4) b` is
`3 (c_i - b) + (i+1) (c_{i+1} - b) - i (c_{i-1} - b)`; the subtraction of natural numbers
does not truncate. -/
theorem cast_transposed_coef_sub {c : ℕ → ℕ} {b N₁ i : ℕ} (hc : c (i - 1) ≤ 2 * b)
    (hi : i ≤ N₁) :
    ((3 * c i + (i + 1) * c (i + 1) + 2 * b * N₁ - i * c (i - 1) : ℕ) : ℝ) -
        ((2 * N₁ + 4) * b : ℕ) =
      3 * ((c i : ℝ) - b) + ((i : ℝ) + 1) * ((c (i + 1) : ℝ) - b) -
        (i : ℝ) * ((c (i - 1) : ℝ) - b) := by
  have h : i * c (i - 1) ≤ 3 * c i + (i + 1) * c (i + 1) + 2 * b * N₁ :=
    calc i * c (i - 1) ≤ i * (2 * b) := Nat.mul_le_mul_left i hc
      _ ≤ N₁ * (2 * b) := Nat.mul_le_mul_right (2 * b) hi
      _ = 2 * b * N₁ := Nat.mul_comm _ _
      _ ≤ 3 * c i + (i + 1) * c (i + 1) + 2 * b * N₁ := Nat.le_add_left _ _
  rw [Nat.cast_sub h]
  push_cast
  ring

end NavierStokes.Nonuniqueness.Exact.InverseResidual
