/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorLeafNear
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# The vectors of scalars of a mesh row, summed over the columns

## Motivation

A leaf of the row program of the operator family of (4.77) of arXiv:2509.25116v3 (p. 43) is a
series of a vector of scalars against stored angular rows, and its distance from the exact leaf
(`SeriesNear`, fields `scal` and `size`) asks for two numbers of the vector: the sum over the
columns of the distances of its entries from the exact scalars, and the sum of the sizes of the
exact scalars. The vectors that are not first stages are rounded combinations of first stages
with the words of the node. What are the two numbers of a combination, from the two numbers of
each of its stages?

## The idea

The two numbers travel together as one record, `ColsNear`, so a vector is described once and
each rule maps the records of the stages to the record of the combination. There are six
rules. `OperatorLeafNear.lean` bounds one entry of a combination by a combination with fixed
nonnegative coefficients of the distances `|x_l / 2^m - X_l|` and the sizes `|X_l|` of the
entries of the stages at the same column, plus the rounding `2^-(m+1)`. Summed over the `L`
columns it is the same combination of the summed distances and sizes, plus `L` times the
rounding: `sum_fin_le_of_le_add` takes the constant term, the linearity of the sum the rest.
The size of the exact combination is the triangle inequality with `|sin β|, |cos β| ≤ 1` and
the bounds `245`, `246`, `1` of the three node constants at the scale `22` of the fields, which
the program has built in (its word `cu` is `22²` times a coefficient).

## Main results

All for every record, node with node words, grid `2^-m` and number `L` of columns
(scope: all); the rules with the node constants are for fields of the scale `22`.

* `sum_fin_le_of_le_add`, `sum_abs_const_mul_le` (all real functions on `Fin L`): from
  `f l ≤ g l + c` at every `l` and `∑ g ≤ G`, `∑ f ≤ G + L c`; the sizes `|c T_l|` sum to at
  most `|c| B` when the sizes `|T_l|` sum to at most `B`.
* `abs_sub_le_of_eq` (all real numbers): an exact value is within every distance `η ≥ 0`.
* `ColsNear` (structure): integers `x_l` over `2^m` with `∑ |x_l / 2^m - X_l| ≤ E` and
  `∑ |X_l| ≤ Ξ`.
* `abs_drift_le` (all real `s`, `c` of absolute value at most `1`): a drift is at most
  `245 |x₁| + 246 |x₂| + |x₃|`.
* `ColsNear.mono`, `ColsNear.neg`, `ColsNear.mulAdd`, `ColsNear.addMul` (the sums `k x₀ + x₁`
  and `x₁ + k x₀` with a nonnegative integer `k`), and for a record with node words
  `ColsNear.weighted` (the vectors `3, 4, 5, 20, 21, 22`), `ColsNear.drift` (`8`, `10`),
  `ColsNear.driftQuot` (`6`), `ColsNear.cosMul` (`7`, and `9` after `addMul`),
  `ColsNear.negCosMul` (`11`), `ColsNear.pressure` (`15`): the record of each kind of
  combination from the records of its stages.
* `SeriesNear.of_colsNear`: the record of a series from the record of its scalars and the two
  statements about its stored rows.

## Relations

The six entry statements `OperatorKernel.abs_weightedVec_sub_le`, `abs_driftVec_sub_le`,
`abs_driftQuot_sub_le`, `abs_cos_mul_sub_le`, `abs_neg_cos_mul_sub_le`, `abs_pressure_sub_le`,
the linear ones `abs_cast_mul_add_div_sub_le`, `abs_cast_add_mul_div_sub_le`,
`abs_mul_add_le_of_le`, the bounds `abs_nodeU_le`, `abs_nodeD1_le`, `abs_nodeD2_le` and the
record `SeriesNear` (`Exact/InverseResidual/OperatorLeafNear.lean`);
`abs_mul_le_of_abs_le_one` (`Exact/Transport/RowValues.lean`); `NodeWords` (`Determinant/`),
`nodeU`, `nodeD1`, `nodeD2` (`OperatorLeavesCleared.lean`). The records of the first stages of
the November data are in `ExactCert/OperatorRows/NodeStages.lean`; the 23 vectors of a program
are put together from these rules in `OperatorVecSpec.lean`.

## What stays open

Nothing here. The statements are not applied to the November record in this module.
`sum_fin_le_of_le_add`, `sum_abs_const_mul_le` and `abs_sub_le_of_eq` are facts on real
numbers and finite sums, candidates for PDEAtlas.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open Finset
open NavierStokes.Nonuniqueness.Determinant (NodeWords)
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (abs_mul_le_of_abs_le_one)

/-! ### Sums over the columns, and an exact value -/

/-- **A sum of bounds with a constant term.** If `f l ≤ g l + c` at every `l : Fin L` and
`∑ g ≤ G`, then `∑ f ≤ G + L c`. -/
theorem sum_fin_le_of_le_add {L : ℕ} {f g : Fin L → ℝ} {c G : ℝ} (h : ∀ l, f l ≤ g l + c)
    (hG : ∑ l, g l ≤ G) : ∑ l, f l ≤ G + L * c :=
  calc ∑ l, f l ≤ ∑ l, (g l + c) := sum_le_sum fun l _ ↦ h l
    _ = ∑ l, g l + L * c := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ G + L * c := add_le_add hG le_rfl

/-- **The summed size of a multiple.** If the sizes `|T_l|` sum to at most `B`, the sizes
`|c T_l|` sum to at most `|c| B`. -/
theorem sum_abs_const_mul_le {L : ℕ} {c B : ℝ} {T : Fin L → ℝ} (h : ∑ l, |T l| ≤ B) :
    ∑ l, |c * T l| ≤ |c| * B := by
  have e : ∑ l, |c * T l| = |c| * ∑ l, |T l| := by
    rw [mul_sum]
    exact sum_congr rfl fun l _ ↦ abs_mul c (T l)
  rw [e]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg c)

/-- **An exact value is within every distance.** If `x = y`, then `|x - y| ≤ η` for every
`η ≥ 0`. It puts stored rows that are exact in the form of the rounded ones. -/
theorem abs_sub_le_of_eq {x y η : ℝ} (h : x = y) (hη : 0 ≤ η) : |x - y| ≤ η :=
  (abs_eq_zero.mpr (sub_eq_zero.mpr h)).trans_le hη

/-! ### The two numbers of a vector as one record -/

/-- **The columns of a vector of scalars against exact values.** For integers `x_l` on the
grid `2^-m` and exact values `X_l` at the `L` columns: the distances `|x_l / 2^m - X_l|` sum to
at most `E`, and the sizes `|X_l|` sum to at most `Ξ`. These are the two numbers that a series
of the vector needs (`SeriesNear`, fields `scal` and `size`). -/
structure ColsNear {L : ℕ} (m : ℕ) (x : Fin L → ℤ) (X : Fin L → ℝ) (E Ξ : ℝ) : Prop where
  /-- The distances of the integers over `2 ^ m` from the exact values sum to at most `E`. -/
  near : ∑ l, |(x l : ℝ) / 2 ^ m - X l| ≤ E
  /-- The exact values sum to at most `Ξ` in absolute value. -/
  size : ∑ l, |X l| ≤ Ξ

/-- **The size of a drift**: `|nodeU 22 s c x₁ + nodeD1 22 s c x₂ + nodeD2 s c x₃|` is at most
`245 |x₁| + 246 |x₂| + |x₃|`, for `|s|, |c| ≤ 1`. -/
theorem abs_drift_le {s c : ℝ} (hs : |s| ≤ 1) (hc : |c| ≤ 1) (x₁ x₂ x₃ : ℝ) :
    |nodeU 22 s c * x₁ + nodeD1 22 s c * x₂ + nodeD2 s c * x₃| ≤
      245 * |x₁| + 246 * |x₂| + |x₃| := by
  have h1 : |nodeU 22 s c * x₁| ≤ 245 * |x₁| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_nodeU_le hs hc) (abs_nonneg _)
  have h2 : |nodeD1 22 s c * x₂| ≤ 246 * |x₂| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_nodeD1_le hs hc) (abs_nonneg _)
  have h3 : |nodeD2 s c * x₃| ≤ |x₃| := abs_mul_le_of_abs_le_one (abs_nodeD2_le hs hc) le_rfl
  exact (abs_add_three _ _ _).trans (add_le_add (add_le_add h1 h2) h3)

namespace ColsNear

variable {L m : ℕ}

/-- A record holds with larger numbers. -/
theorem mono {x : Fin L → ℤ} {X : Fin L → ℝ} {E Ξ E' Ξ' : ℝ} (h : ColsNear m x X E Ξ)
    (hE : E ≤ E') (hΞ : Ξ ≤ Ξ') : ColsNear m x X E' Ξ' :=
  ⟨h.near.trans hE, h.size.trans hΞ⟩

/-- **Minus a vector.** The integers `-x_l` against exact values `Y_l = -X_l` have the two
numbers of `x` against `X`: the summed distance and the summed size do not change. -/
theorem neg {x : Fin L → ℤ} {X Y : Fin L → ℝ} {E Ξ : ℝ} (h : ColsNear m x X E Ξ)
    (hY : ∀ l, Y l = -X l) : ColsNear m (fun l ↦ -x l) Y E Ξ := by
  have e1 : ∀ l, |((-x l : ℤ) : ℝ) / 2 ^ m - Y l| = |(x l : ℝ) / 2 ^ m - X l| := fun l ↦ by
    rw [hY l, Int.cast_neg, neg_div, neg_sub_neg]
    exact abs_sub_comm _ _
  have e2 : ∀ l, |Y l| = |X l| := fun l ↦ by
    rw [hY l]
    exact abs_neg _
  exact ⟨le_of_eq_of_le (sum_congr rfl fun l _ ↦ e1 l) h.near,
    le_of_eq_of_le (sum_congr rfl fun l _ ↦ e2 l) h.size⟩

/-- **The sum `k x₀ + x₁`** of two vectors with an integer `k` of real value `w ≥ 0`: the
numbers are `w E₀ + E₁` and `w Ξ₀ + Ξ₁`. -/
theorem mulAdd {k : ℤ} {w : ℝ} (hk : (k : ℝ) = w) (hw : 0 ≤ w) {q₀ q₁ : Fin L → ℤ}
    {Q₀ Q₁ : Fin L → ℝ} {E₀ E₁ Ξ₀ Ξ₁ : ℝ} (h₀ : ColsNear m q₀ Q₀ E₀ Ξ₀)
    (h₁ : ColsNear m q₁ Q₁ E₁ Ξ₁) :
    ColsNear m (fun l ↦ k * q₀ l + q₁ l) (fun l ↦ w * Q₀ l + Q₁ l) (w * E₀ + E₁)
      (w * Ξ₀ + Ξ₁) where
  near := by
    refine (sum_le_sum fun l _ ↦ abs_cast_mul_add_div_sub_le hk hw le_rfl le_rfl).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left h₀.near hw) h₁.near
  size := by
    refine (sum_le_sum fun l _ ↦ abs_mul_add_le_of_le hw le_rfl le_rfl).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left h₀.size hw) h₁.size

/-- **The sum `x₁ + k x₀`** of two vectors with an integer `k` of real value `w ≥ 0`: the
numbers are `E₁ + w E₀` and `Ξ₁ + w Ξ₀`. -/
theorem addMul {k : ℤ} {w : ℝ} (hk : (k : ℝ) = w) (hw : 0 ≤ w) {q₀ q₁ : Fin L → ℤ}
    {Q₀ Q₁ : Fin L → ℝ} {E₀ E₁ Ξ₀ Ξ₁ : ℝ} (h₀ : ColsNear m q₀ Q₀ E₀ Ξ₀)
    (h₁ : ColsNear m q₁ Q₁ E₁ Ξ₁) :
    ColsNear m (fun l ↦ q₁ l + k * q₀ l) (fun l ↦ Q₁ l + w * Q₀ l) (E₁ + w * E₀)
      (Ξ₁ + w * Ξ₀) where
  near := by
    refine (sum_le_sum fun l _ ↦ abs_cast_add_mul_div_sub_le hk hw le_rfl le_rfl).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    exact add_le_add h₁.near (mul_le_mul_of_nonneg_left h₀.near hw)
  size := by
    refine (sum_le_sum fun l _ ↦ (abs_add_le _ _).trans
      (add_le_add le_rfl (le_of_eq (by rw [abs_mul, abs_of_nonneg hw])))).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    exact add_le_add h₁.size (mul_le_mul_of_nonneg_left h₀.size hw)

variable (K : OperatorKernel) {a : ℕ} {β : ℝ}

/-- **A weighted derivative** `cos β D - sin β E` (the vectors `3, 4, 5` and `20, 21, 22`) from
the records of its two stages. The distance is the sum over the columns of the bound of one
entry (`OperatorKernel.abs_weightedVec_sub_le`). -/
theorem weighted (h : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β))
    {D E : Fin L → ℝ} {d e : Fin L → ℤ} {Ed Ee Ξd Ξe : ℝ} (hd : ColsNear m d D Ed Ξd)
    (he : ColsNear m e E Ee Ξe) :
    ColsNear m (fun l ↦ (K.cosB a * d l - K.sinB a * e l + 2 ^ (62 - 1)) / 2 ^ 62)
      (fun l ↦ Real.cos β * D l - Real.sin β * E l)
      ((Ξd + Ed) / 2 ^ 62 + Ed + ((Ξe + Ee) / 2 ^ 62 + Ee) + L * (1 / 2 ^ (m + 1)))
      (Ξd + Ξe) where
  near := by
    obtain ⟨hD, hΞd⟩ := hd
    obtain ⟨hE, hΞe⟩ := he
    refine sum_fin_le_of_le_add
      (fun l ↦ K.abs_weightedVec_sub_le h le_rfl le_rfl le_rfl le_rfl) ?_
    simp only [sum_add_distrib, ← sum_div]
    gcongr
  size := by
    refine (sum_le_sum fun l _ ↦ (abs_sub _ _).trans (add_le_add
      (abs_mul_le_of_abs_le_one (Real.abs_cos_le_one β) le_rfl)
      (abs_mul_le_of_abs_le_one (Real.abs_sin_le_one β) le_rfl))).trans ?_
    rw [sum_add_distrib]
    exact add_le_add hd.size he.size

/-- **A drift** `nodeU X₁ + nodeD1 X₂ + nodeD2 X₃` (the vectors `8` and `10`) from the records
of its three stages. -/
theorem drift (h : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β))
    {X₁ X₂ X₃ : Fin L → ℝ} {x₁ x₂ x₃ : Fin L → ℤ} {E₁ E₂ E₃ Ξ₁ Ξ₂ Ξ₃ : ℝ}
    (h₁ : ColsNear m x₁ X₁ E₁ Ξ₁) (h₂ : ColsNear m x₂ X₂ E₂ Ξ₂) (h₃ : ColsNear m x₃ X₃ E₃ Ξ₃) :
    ColsNear m
      (fun l ↦ (K.cu a * x₁ l + K.cd1 a * x₂ l + K.cd2 a * x₃ l + 2 ^ (62 - 1)) / 2 ^ 62)
      (fun l ↦ nodeU 22 (Real.sin β) (Real.cos β) * X₁ l +
        nodeD1 22 (Real.sin β) (Real.cos β) * X₂ l + nodeD2 (Real.sin β) (Real.cos β) * X₃ l)
      (497 / 2 ^ 62 * (Ξ₁ + E₁) + 245 * E₁ + (501 / 2 ^ 62 * (Ξ₂ + E₂) + 246 * E₂) +
        (5 / 2 ^ 62 * (Ξ₃ + E₃) + E₃) + L * (1 / 2 ^ (m + 1)))
      (245 * Ξ₁ + 246 * Ξ₂ + Ξ₃) where
  near := by
    obtain ⟨hX₁, hΞ₁⟩ := h₁
    obtain ⟨hX₂, hΞ₂⟩ := h₂
    obtain ⟨hX₃, hΞ₃⟩ := h₃
    refine sum_fin_le_of_le_add
      (fun l ↦ K.abs_driftVec_sub_le h le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl) ?_
    simp only [sum_add_distrib, ← mul_sum]
    gcongr
  size := by
    refine (sum_le_sum fun l _ ↦ abs_drift_le (Real.abs_sin_le_one β) (Real.abs_cos_le_one β)
      (X₁ l) (X₂ l) (X₃ l)).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁.size (by norm_num))
      (mul_le_mul_of_nonneg_left h₂.size (by norm_num))) h₃.size

/-- **The radial field-only vector** `nodeU X₁ + nodeD1 X₂ + nodeD2 X₃ + cos β / 2 · Y` (the
vector `6`) from the records of the three stages of the drift and of the stage `Y`. -/
theorem driftQuot (h : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β))
    {X₁ X₂ X₃ Y : Fin L → ℝ} {x₁ x₂ x₃ y : Fin L → ℤ} {E₁ E₂ E₃ E₄ Ξ₁ Ξ₂ Ξ₃ Ξ₄ : ℝ}
    (h₁ : ColsNear m x₁ X₁ E₁ Ξ₁) (h₂ : ColsNear m x₂ X₂ E₂ Ξ₂) (h₃ : ColsNear m x₃ X₃ E₃ Ξ₃)
    (hy : ColsNear m y Y E₄ Ξ₄) :
    ColsNear m
      (fun l ↦ (2 * (K.cu a * x₁ l + K.cd1 a * x₂ l + K.cd2 a * x₃ l) + K.cosB a * y l +
        2 ^ (63 - 1)) / 2 ^ 63)
      (fun l ↦ nodeU 22 (Real.sin β) (Real.cos β) * X₁ l +
        nodeD1 22 (Real.sin β) (Real.cos β) * X₂ l +
        nodeD2 (Real.sin β) (Real.cos β) * X₃ l + Real.cos β / 2 * Y l)
      (497 / 2 ^ 62 * (Ξ₁ + E₁) + 245 * E₁ + (501 / 2 ^ 62 * (Ξ₂ + E₂) + 246 * E₂) +
        (5 / 2 ^ 62 * (Ξ₃ + E₃) + E₃) + ((Ξ₄ + E₄) / 2 ^ 62 + E₄) / 2 +
        L * (1 / 2 ^ (m + 1)))
      (245 * Ξ₁ + 246 * Ξ₂ + Ξ₃ + Ξ₄ / 2) where
  near := by
    obtain ⟨hX₁, hΞ₁⟩ := h₁
    obtain ⟨hX₂, hΞ₂⟩ := h₂
    obtain ⟨hX₃, hΞ₃⟩ := h₃
    obtain ⟨hY, hΞ₄⟩ := hy
    refine sum_fin_le_of_le_add (fun l ↦ K.abs_driftQuot_sub_le h le_rfl le_rfl le_rfl le_rfl
      le_rfl le_rfl le_rfl le_rfl) ?_
    simp only [sum_add_distrib, ← mul_sum, ← sum_div]
    gcongr
  size := by
    have hc : ∀ l, |Real.cos β / 2 * Y l| ≤ |Y l| / 2 := fun l ↦ by
      rw [div_mul_eq_mul_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right
        (abs_mul_le_of_abs_le_one (Real.abs_cos_le_one β) le_rfl) (by norm_num)
    refine (sum_le_sum fun l _ ↦ (abs_add_le _ _).trans (add_le_add
      (abs_drift_le (Real.abs_sin_le_one β) (Real.abs_cos_le_one β) (X₁ l) (X₂ l) (X₃ l))
      (hc l))).trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div]
    exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁.size (by norm_num))
      (mul_le_mul_of_nonneg_left h₂.size (by norm_num))) h₃.size)
      (div_le_div_of_nonneg_right hy.size (by norm_num))

/-- **A stage times `cos β`** (the vector `7`, and the vector `9` for a sum of two stages)
from the record of the stage. -/
theorem cosMul (h : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β))
    {X : Fin L → ℝ} {x : Fin L → ℤ} {E Ξ : ℝ} (hx : ColsNear m x X E Ξ) :
    ColsNear m (fun l ↦ (K.cosB a * x l + 2 ^ (62 - 1)) / 2 ^ 62) (fun l ↦ Real.cos β * X l)
      ((Ξ + E) / 2 ^ 62 + E + L * (1 / 2 ^ (m + 1))) Ξ where
  near := by
    obtain ⟨hX, hΞ⟩ := hx
    refine sum_fin_le_of_le_add (fun l ↦ K.abs_cos_mul_sub_le h le_rfl le_rfl) ?_
    simp only [sum_add_distrib, ← sum_div]
    gcongr
  size := (sum_le_sum fun l _ ↦
    abs_mul_le_of_abs_le_one (x := X l) (Real.abs_cos_le_one β) le_rfl).trans hx.size

/-- **Minus a stage times `cos β`** (the vector `11`) from the record of the stage. -/
theorem negCosMul (h : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β))
    {X : Fin L → ℝ} {x : Fin L → ℤ} {E Ξ : ℝ} (hx : ColsNear m x X E Ξ) :
    ColsNear m (fun l ↦ (-(K.cosB a * x l) + 2 ^ (62 - 1)) / 2 ^ 62)
      (fun l ↦ -(Real.cos β * X l)) ((Ξ + E) / 2 ^ 62 + E + L * (1 / 2 ^ (m + 1))) Ξ where
  near := by
    obtain ⟨hX, hΞ⟩ := hx
    refine sum_fin_le_of_le_add (fun l ↦ K.abs_neg_cos_mul_sub_le h le_rfl le_rfl) ?_
    simp only [sum_add_distrib, ← sum_div]
    gcongr
  size := (sum_le_sum fun l _ ↦ le_of_eq_of_le (abs_neg _)
    (abs_mul_le_of_abs_le_one (x := X l) (Real.abs_cos_le_one β) le_rfl)).trans hx.size

/-- **The radial pressure vector** `sin β P - sin² β Q` (the vector `15`) from the records of
the two stages of the pressure. -/
theorem pressure (h : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β))
    {P Q : Fin L → ℝ} {p q : Fin L → ℤ} {E₁ E₂ Ξ₁ Ξ₂ : ℝ} (hp : ColsNear m p P E₁ Ξ₁)
    (hq : ColsNear m q Q E₂ Ξ₂) :
    ColsNear m (fun l ↦ (K.sinB a * p l - K.sinSq a * q l + 2 ^ (62 - 1)) / 2 ^ 62)
      (fun l ↦ Real.sin β * P l - Real.sin β ^ 2 * Q l)
      ((Ξ₁ + E₁) / 2 ^ 62 + E₁ + (3 / 2 ^ 62 * (Ξ₂ + E₂) + E₂) + L * (1 / 2 ^ (m + 1)))
      (Ξ₁ + Ξ₂) where
  near := by
    obtain ⟨hP, hΞ₁⟩ := hp
    obtain ⟨hQ, hΞ₂⟩ := hq
    refine sum_fin_le_of_le_add
      (fun l ↦ K.abs_pressure_sub_le h le_rfl le_rfl le_rfl le_rfl) ?_
    simp only [sum_add_distrib, ← mul_sum, ← sum_div]
    gcongr
  size := by
    have hs : |Real.sin β ^ 2| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one β)
    refine (sum_le_sum fun l _ ↦ (abs_sub _ _).trans (add_le_add
      (abs_mul_le_of_abs_le_one (Real.abs_sin_le_one β) le_rfl)
      (abs_mul_le_of_abs_le_one hs le_rfl))).trans ?_
    rw [sum_add_distrib]
    exact add_le_add hp.size hq.size

end ColsNear

/-- **The record of a series from the record of its scalars**: the two numbers of the scalars
(`ColsNear`) with the size `A₁ 2^b` of every stored row and the distance `η` of its entries
from the exact row. -/
theorem SeriesNear.of_colsNear {L a b n : ℕ} {s : ℕ → ℤ} {Λ : ℕ → ℕ → ℤ} {H : Fin L → ℝ}
    {R : Fin L → ℕ → ℝ} {E Hs η : ℝ} {A₁ : ℤ} (h : ColsNear a (fun l : Fin L ↦ s l) H E Hs)
    (hA : ∀ l : Fin L, ∑ k ∈ range n, |Λ l k| ≤ A₁ * 2 ^ b) (hA₀ : 0 ≤ A₁)
    (hη : ∀ l : Fin L, ∀ k < n, |(Λ l k : ℝ) / 2 ^ b - R l k| ≤ η) (hη₀ : 0 ≤ η) :
    SeriesNear a b n s Λ H R E Hs A₁ η :=
  ⟨h.near, h.size, hA, hA₀, hη, hη₀⟩

end NavierStokes.Nonuniqueness.Exact.InverseResidual
