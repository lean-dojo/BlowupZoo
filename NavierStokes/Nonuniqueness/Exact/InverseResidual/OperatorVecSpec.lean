/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorVecDefs
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorLeafSpec
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowSpec
public import NavierStokes.Nonuniqueness.Exact.Transport.RowSizes
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The 23 vectors of scalars of a row program: packed rows, fits and their two numbers

## Motivation

The row program of the operator family of (4.77) of arXiv:2509.25116v3 (p. 43) forms, at a
mesh node, 23 vectors of scalars from its 23 first stages. Which packed rows are these
vectors, do their entries fit their slots, and how far are they from the exact vectors, summed
over the columns, when the same is known of the first stages?

## The idea

A vector is a first stage, or one of six kinds of combinations of first stages with the words
of the node, rounded in place: a weighted derivative, a drift, the radial field-only vector, a
stage times the cosine word, a sum of two stages times the cosine word, minus a stage times
the cosine word. As a packed row the radial pressure `15` is a weighted derivative, with the
words `sinB`, `sinSq` in the place of `cosB`, `sinB`; for its two numbers it has a rule of its
own in `OperatorVecSums.lean`, where the vectors `7` and `9` share the rule
`ColsNear.cosMul`. The definitions `OperatorKernel.vecRow`, `vecExact`, `profVecExact`, `vecErr`
and `vecSize` list, vector by vector, the integers, the exact values and the two numbers. So
every statement about all vectors is a list of cases: one lemma for each kind, applied at each
index to the stages that the vector reads.

* Packed rows. Rounding a packed row in place is right when every entry `x` satisfies
  `|x| + 2 ^ (s - 1) < 2 ^ (w - 1)`. The entries of the stages are at most `2 ^ b`, the two
  words of the node and the square of the sine at most `2 ^ 63`, the three constants of the
  drift at most `2 ^ 70`. So an entry of a combination is at most `2 ^ g 2 ^ b` with `g ≤ 74`,
  and it fits when the slot has `g + 3` bits more than `b`. The same bound gives the fit of
  the rounded entries.
* The two numbers. `OperatorVecSums.lean` has one rule for each kind: it maps the records
  `ColsNear` of the stages that the combination reads to the record of the combination, and
  `vecErr`, `vecSize` are written in the form in which the rules give them.

## Main results

General facts (all integers, widths and bounds):

* `zFits_round_of_abs`: rounded entries fit their slots when `|c q| + 2 ^ (s - 1) < 2 ^ (W - 1)`.
* `abs_add_half_lt`: `|x| + 2 ^ (s - 1) < 2 ^ (w - 1)` from `|x| ≤ 2 ^ g 2 ^ b`, `s ≤ g + 1`
  and `b + g + 3 ≤ w`.
* `abs_three_mul_le`: a sum of three products of integers of absolute value at most `2 ^ 70`
  and `B` is at most `2 ^ 72 B`.
* `abs_two_pow_mul_le`: `|2 ^ a z| ≤ 2 ^ c` from `|z| ≤ 2 ^ b` and `a + b ≤ c`.
* `abs_le_of_abs_div_sub_le`, `abs_nodeWords_le`: integer bounds from the real statements
  about a node constant and about the two words of a node.

For every record (scope: all records, all nodes with node words):

* `OperatorKernel.vecLen_of_lt`, `vecLen_of_le`: the number of slots of a stage or a vector is
  `K.nF` below the 17th and `K.K` from the 17th on.
* `OperatorKernel.abs_cu_le`, `abs_cd1_le`, `abs_cd2_le`, `abs_sinSq_le`: the four node
  constants are at most `246`, `247`, `2`, `2` times `2 ^ 62` in absolute value.
* `OperatorKernel.stageVec_zPack_of_le`, `weightedVec_zPack_of_le`, `zRound_mul_zPack_of_le`,
  `zRound_neg_mul_zPack_of_le`, `zRound_mul_add_mul_zPack_of_le`,
  `zRound_driftVec_zPack_of_le`, `zRound_driftQuot_zPack_of_le` (all widths, lengths, integer
  constants and entries within the stated bounds): each kind of vector is the packed row of
  its entries, and the entries fit their slots.
* `OperatorKernel.scalars_getD_eq_zPack`: every vector `v < 23` of `scalars` is the packed
  row of `vecRow a st v`, and these entries fit, from the 23 stages as packed rows and bounds
  `2 ^ bF`, `2 ^ bT`, `2 ^ bP` of their entries with `bF + 80 ≤ K.w`, `bT + 2 ≤ K.wt`,
  `bP + 70 ≤ K.v` for the three slot widths of the record.
* `OperatorKernel.vecRow_colsNear`: the record `ColsNear` of the vector `v < 17` of a field
  of scale `22`, with the exact vector `vecExact` and the numbers `vecErr`, `vecSize`, from the
  records of the first stages `s < 17`, for every grid `2^-m`, every number `L` of columns
  and every choice `idx` of the columns.
* `OperatorKernel.vecRow_profColsNear`: the same for the vectors `17 ≤ v < 23` of the profile,
  with the exact vector `profVecExact`, from the records of the first stages `17 ≤ s < 23`.

## Relations

`OperatorKernel.vecRow`, `stageWidth`, `vecWidth`, `vecLen`, `vecExact`, `profVecExact`,
`vecErr`, `vecSize` (`OperatorVecDefs.lean`); `OperatorKernel.scalarsOf_getD_zero` to
`scalarsOf_getD_twentyTwo`, `weightedVec_zPack`, `zRound_mul_zPack`, `zRound_neg_mul_zPack`,
`zRound_mul_add_mul_zPack`, `zRound_driftVec_zPack`, `zRound_driftQuot_zPack`
(`OperatorLeafSpec.lean`); `zFits_round` (`OperatorRowSpec.lean`); SymLean's `zFits_of_abs_le`;
`abs_mul_le_of_abs_le` (`Exact/Transport/RowSizes.lean`), `abs_le_add_of_abs_sub_le`
(`Exact/Transport/RowValues.lean`); `NodeWords.abs_S`, `abs_C`
(`Determinant/ResidualNodeConstBounds.lean`); `OperatorKernel.abs_cu_sub_nodeU_le`,
`abs_cd1_sub_nodeD1_le`, `abs_cd2_sub_nodeD2_le`, `abs_sinSq_sub_sq_le`, `abs_nodeU_le`,
`abs_nodeD1_le`, `abs_nodeD2_le` (`OperatorLeafNear.lean`); the record `ColsNear` and its rules
`ColsNear.weighted`, `drift`, `driftQuot`, `cosMul`, `negCosMul`, `pressure`, `mulAdd`, `addMul`
(`OperatorVecSums.lean`). The statements are applied to the record of the November data in
`ExactCert/OperatorRows/NodeVectors.lean`.

## What stays open

Nothing here. The stages as packed rows, the bounds of their entries and their records are
hypotheses; for the November data they are in `ExactCert/OperatorRows/NodeStages.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (NodeWords)
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (abs_le_add_of_abs_sub_le
  abs_mul_le_of_abs_le)

/-! ### Fits of rounded entries -/

/-- **Rounded entries fit their slots, from a bound of the entries**: under the hypothesis of
`zRound_zPack_of_abs`, `|c q| + 2 ^ (s - 1) < 2 ^ (W - 1)` for `q < n`, the rounded entries
`(c q + 2 ^ (s - 1)) / 2 ^ s` lie in `[-2 ^ (W - 1), 2 ^ (W - 1))`. -/
theorem zFits_round_of_abs {W n s : ℕ} {c : ℕ → ℤ}
    (h : ∀ q < n, |c q| + 2 ^ (s - 1) < 2 ^ (W - 1)) :
    ZFits W n fun q ↦ (c q + 2 ^ (s - 1)) / 2 ^ s :=
  zFits_round fun q hq ↦ by
    have h0 := h q hq
    have h1 := neg_abs_le (c q)
    have h3 := le_abs_self (c q)
    have h4 : (0 : ℤ) ≤ 2 ^ (s - 1) := by positivity
    constructor <;> linarith

/-- **The fit of an entry with its rounding offset, from a bound by powers of two.** An
integer `x` with `|x| ≤ 2 ^ g 2 ^ b` satisfies `|x| + 2 ^ (s - 1) < 2 ^ (w - 1)` when
`s ≤ g + 1` and `b + g + 3 ≤ w`: both terms are at most `2 ^ g 2 ^ b`, and four times this
number is at most `2 ^ (w - 1)`. -/
theorem abs_add_half_lt {w b g s : ℕ} {x : ℤ} (hx : |x| ≤ 2 ^ g * 2 ^ b) (hs : s ≤ g + 1)
    (hw : b + g + 3 ≤ w) : |x| + 2 ^ (s - 1) < 2 ^ (w - 1) := by
  have hb : (1 : ℤ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  have hg : (0 : ℤ) ≤ 2 ^ g := by positivity
  have h1 : (2 : ℤ) ^ (s - 1) ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℤ) ^ g ≤ 2 ^ g * 2 ^ b := le_mul_of_one_le_right hg hb
  have h3 : (2 : ℤ) ^ (b + g + 2) ≤ 2 ^ (w - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : (2 : ℤ) ^ (b + g + 2) = 4 * (2 ^ g * 2 ^ b) := by ring
  have h5 : (0 : ℤ) < 2 ^ g * 2 ^ b := by positivity
  linarith

/-- **A sum of three products** of integers `c_i` of absolute value at most `2 ^ 70` with
integers `x_i` of absolute value at most `B` is at most `2 ^ 72 B` in absolute value. -/
theorem abs_three_mul_le {c₁ c₂ c₃ x₁ x₂ x₃ B : ℤ} (h₁ : |c₁| ≤ 2 ^ 70) (h₂ : |c₂| ≤ 2 ^ 70)
    (h₃ : |c₃| ≤ 2 ^ 70) (hx₁ : |x₁| ≤ B) (hx₂ : |x₂| ≤ B) (hx₃ : |x₃| ≤ B) :
    |c₁ * x₁ + c₂ * x₂ + c₃ * x₃| ≤ 2 ^ 72 * B := by
  have hB : 0 ≤ B := (abs_nonneg x₁).trans hx₁
  have p₁ := abs_le.mp (abs_mul_le_of_abs_le h₁ hx₁)
  have p₂ := abs_le.mp (abs_mul_le_of_abs_le h₂ hx₂)
  have p₃ := abs_le.mp (abs_mul_le_of_abs_le h₃ hx₃)
  rw [abs_le]
  constructor <;> linarith [p₁.1, p₁.2, p₂.1, p₂.2, p₃.1, p₃.2]

/-- **A multiple by a power of two.** If `|z| ≤ 2 ^ b` and `a + b ≤ c`, then
`|2 ^ a z| ≤ 2 ^ c`, for all natural numbers `a`, `b`, `c` and every integer `z`. No power is
evaluated. -/
theorem abs_two_pow_mul_le {a b c : ℕ} {z : ℤ} (h : |z| ≤ 2 ^ b) (hc : a + b ≤ c) :
    |2 ^ a * z| ≤ 2 ^ c := by
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ a)]
  calc (2 : ℤ) ^ a * |z| ≤ 2 ^ a * 2 ^ b := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2 ^ (a + b) := (pow_add (2 : ℤ) a b).symm
    _ ≤ 2 ^ c := pow_le_pow_right₀ (by norm_num) hc

/-! ### Integer bounds of the node constants -/

/-- **An integer bound from a real statement about a node constant.** If the integer `x` over
`2 ^ 62` is within `e / 2 ^ 62` of a number `u` with `|u| ≤ M`, then `|x| ≤ N` for every
integer `N` with `M 2 ^ 62 + e ≤ N`. -/
theorem abs_le_of_abs_div_sub_le {x N : ℤ} {u e M : ℝ}
    (h : |(x : ℝ) / 2 ^ 62 - u| ≤ e / 2 ^ 62) (hu : |u| ≤ M) (hN : M * 2 ^ 62 + e ≤ (N : ℝ)) :
    |x| ≤ N := by
  have hp : (0 : ℝ) < 2 ^ 62 := by positivity
  have h1 : |(x : ℝ) / 2 ^ 62| ≤ M + e / 2 ^ 62 := abs_le_add_of_abs_sub_le hu h
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, add_mul, div_mul_cancel₀ e hp.ne'] at h1
  have h2 : |(x : ℝ)| ≤ (N : ℝ) := h1.trans hN
  rw [← Int.cast_abs] at h2
  exact Int.cast_le.mp h2

/-- **The two words of a node as integers** are at most `2 ^ 62 + 1` in absolute value. -/
theorem abs_nodeWords_le {S C : ℤ} {s c : ℝ} (h : NodeWords S C s c) :
    |S| ≤ 2 ^ 62 + 1 ∧ |C| ≤ 2 ^ 62 + 1 := by
  have hS : |(S : ℝ)| ≤ ((2 ^ 62 + 1 : ℤ) : ℝ) := h.abs_S.trans (by norm_num)
  have hC : |(C : ℝ)| ≤ ((2 ^ 62 + 1 : ℤ) : ℝ) := h.abs_C.trans (by norm_num)
  rw [← Int.cast_abs] at hS hC
  exact ⟨Int.cast_le.mp hS, Int.cast_le.mp hC⟩

namespace OperatorKernel

variable (K : OperatorKernel)

/-- A stage or a vector below the 17th has the slots of the columns of all fields. -/
theorem vecLen_of_lt {v : ℕ} (h : v < 17) : K.vecLen v = K.nF := by
  interval_cases v <;> rfl

/-- A stage or a vector from the 17th on has the slots of the columns of the profile. -/
theorem vecLen_of_le {v : ℕ} (h : 17 ≤ v) : K.vecLen v = K.K := by
  rw [vecLen, Nat.ble_eq_true_of_le h, Bool.cond_true]

/-- The node constant `cu` of a program is at most `246 · 2 ^ 62` in absolute value, for node
words of `β`: it is within `497` units of `2 ^ 62 nodeU 22 (sin β) (cos β)`, which is at most
`245 · 2 ^ 62`. -/
theorem abs_cu_le {a : ℕ} {β : ℝ}
    (hw : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β)) :
    |K.cu a| ≤ 246 * 2 ^ 62 :=
  abs_le_of_abs_div_sub_le (K.abs_cu_sub_nodeU_le hw) (abs_nodeU_le hw.hs hw.hc) (by norm_num)

/-- The node constant `cd1` of a program is at most `247 · 2 ^ 62` in absolute value, for node
words of `β`. -/
theorem abs_cd1_le {a : ℕ} {β : ℝ}
    (hw : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β)) :
    |K.cd1 a| ≤ 247 * 2 ^ 62 :=
  abs_le_of_abs_div_sub_le (K.abs_cd1_sub_nodeD1_le hw) (abs_nodeD1_le hw.hs hw.hc)
    (by norm_num)

/-- The node constant `cd2` of a program is at most `2 · 2 ^ 62` in absolute value, for node
words of `β`. -/
theorem abs_cd2_le {a : ℕ} {β : ℝ}
    (hw : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β)) :
    |K.cd2 a| ≤ 2 * 2 ^ 62 :=
  abs_le_of_abs_div_sub_le (K.abs_cd2_sub_nodeD2_le hw) (abs_nodeD2_le hw.hs hw.hc)
    (by norm_num)

/-- The square `sinSq` of the sine of a program is at most `2 · 2 ^ 62` in absolute value, for
node words of `β`. -/
theorem abs_sinSq_le {a : ℕ} {β : ℝ}
    (hw : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β)) :
    |K.sinSq a| ≤ 2 * 2 ^ 62 := by
  have hsq : |Real.sin β ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one β)
  exact abs_le_of_abs_div_sub_le (K.abs_sinSq_sub_sq_le hw) hsq (by norm_num)

/-! ### The kinds of vectors as packed rows that fit

In each statement `y` is the vector of the program, the integers `x` are the stages it reads,
`w` and `n` are the width and the number of the slots, and `2 ^ b` bounds the entries of the
stages. The conclusion is the packed form of `y` and the fit of its entries. -/

/-- **A vector that is a first stage**: the packed row of the entries of the stage, which fit
their slots when they are at most `2 ^ b` with `b + 1 < w`. -/
theorem stageVec_zPack_of_le {w n b : ℕ} {x y : ℤ} {c : ℕ → ℤ} (hy : y = x)
    (hx : x = zPack w n c) (hc : ∀ k < n, |c k| ≤ 2 ^ b) (hw : b + 1 < w) :
    y = zPack w n c ∧ ZFits w n c :=
  ⟨hy.trans hx, zFits_of_abs_le hw hc⟩

/-- **A weighted derivative** (the vectors `3, 4, 5`, `15` and `20, 21, 22`): for constants
`cb`, `sb` of absolute value at most `2 ^ 63`, stages with entries at most `2 ^ b` and
`b + 70 ≤ w`, the vector is the packed row of the entries `cb d_k - sb e_k` rounded by `62`
bits, and these fit their slots. -/
theorem weightedVec_zPack_of_le {w n b : ℕ} {cb sb x₁ x₂ y : ℤ} {d e : ℕ → ℤ}
    (hy : y = weightedVec w n cb sb x₁ x₂) (h₁ : x₁ = zPack w n d) (h₂ : x₂ = zPack w n e)
    (hcb : |cb| ≤ 2 ^ 63) (hsb : |sb| ≤ 2 ^ 63) (hd : ∀ k < n, |d k| ≤ 2 ^ b)
    (he : ∀ k < n, |e k| ≤ 2 ^ b) (hw : b + 70 ≤ w) :
    y = zPack w n (fun k ↦ (cb * d k - sb * e k + 2 ^ (62 - 1)) / 2 ^ 62) ∧
      ZFits w n fun k ↦ (cb * d k - sb * e k + 2 ^ (62 - 1)) / 2 ^ 62 := by
  have hfit : ∀ k < n, |cb * d k - sb * e k| + 2 ^ (62 - 1) < 2 ^ (w - 1) := fun k hk ↦ by
    have p₁ := abs_le.mp (abs_mul_le_of_abs_le hcb (hd k hk))
    have p₂ := abs_le.mp (abs_mul_le_of_abs_le hsb (he k hk))
    have hx : |cb * d k - sb * e k| ≤ 2 ^ 64 * 2 ^ b := by
      rw [abs_le]
      constructor <;> linarith [p₁.1, p₁.2, p₂.1, p₂.2]
    exact abs_add_half_lt (s := 62) hx (by norm_num) (by omega)
  subst h₁ h₂ hy
  exact ⟨weightedVec_zPack cb sb (by omega) hfit, zFits_round_of_abs hfit⟩

/-- **A stage times a constant** (the vector `7`): for a constant `cb` of absolute value at
most `2 ^ 63`, a stage with entries at most `2 ^ b` and `b + 70 ≤ w`, the vector is the packed
row of the entries `cb c_k` rounded by `62` bits, and these fit their slots. -/
theorem zRound_mul_zPack_of_le {w n b : ℕ} {cb x y : ℤ} {c : ℕ → ℤ}
    (hy : y = zRound w n 62 (Int.mul cb x)) (hx : x = zPack w n c) (hcb : |cb| ≤ 2 ^ 63)
    (hc : ∀ k < n, |c k| ≤ 2 ^ b) (hw : b + 70 ≤ w) :
    y = zPack w n (fun k ↦ (cb * c k + 2 ^ (62 - 1)) / 2 ^ 62) ∧
      ZFits w n fun k ↦ (cb * c k + 2 ^ (62 - 1)) / 2 ^ 62 := by
  have hfit : ∀ k < n, |cb * c k| + 2 ^ (62 - 1) < 2 ^ (w - 1) := fun k hk ↦
    abs_add_half_lt (s := 62) (abs_mul_le_of_abs_le hcb (hc k hk)) (by norm_num) (by omega)
  subst hx hy
  exact ⟨zRound_mul_zPack (s := 62) cb (by omega) hfit, zFits_round_of_abs hfit⟩

/-- **Minus a stage times a constant** (the vector `11`): the statement of
`zRound_mul_zPack_of_le` for the entries `-(cb c_k)`. -/
theorem zRound_neg_mul_zPack_of_le {w n b : ℕ} {cb x y : ℤ} {c : ℕ → ℤ}
    (hy : y = zRound w n 62 (Int.neg (Int.mul cb x))) (hx : x = zPack w n c)
    (hcb : |cb| ≤ 2 ^ 63) (hc : ∀ k < n, |c k| ≤ 2 ^ b) (hw : b + 70 ≤ w) :
    y = zPack w n (fun k ↦ (-(cb * c k) + 2 ^ (62 - 1)) / 2 ^ 62) ∧
      ZFits w n fun k ↦ (-(cb * c k) + 2 ^ (62 - 1)) / 2 ^ 62 := by
  have hfit : ∀ k < n, |-(cb * c k)| + 2 ^ (62 - 1) < 2 ^ (w - 1) := fun k hk ↦ by
    rw [abs_neg]
    exact abs_add_half_lt (s := 62) (abs_mul_le_of_abs_le hcb (hc k hk)) (by norm_num)
      (by omega)
  subst hx hy
  exact ⟨zRound_neg_mul_zPack (s := 62) cb (by omega) hfit, zFits_round_of_abs hfit⟩

/-- **A stage plus eight times a second one, times a constant** (the vector `9`): for a
constant `cb` of absolute value at most `2 ^ 63`, stages with entries at most `2 ^ b` and
`b + 70 ≤ w`, the vector is the packed row of the entries `cb (c₁_k + 8 c₀_k)` rounded by `62`
bits, and these fit their slots. -/
theorem zRound_mul_add_mul_zPack_of_le {w n b : ℕ} {cb x₁ x₀ y : ℤ} {c₁ c₀ : ℕ → ℤ}
    (hy : y = zRound w n 62 (Int.mul cb (Int.add x₁ (Int.mul 8 x₀))))
    (h₁ : x₁ = zPack w n c₁) (h₀ : x₀ = zPack w n c₀) (hcb : |cb| ≤ 2 ^ 63)
    (hc₁ : ∀ k < n, |c₁ k| ≤ 2 ^ b) (hc₀ : ∀ k < n, |c₀ k| ≤ 2 ^ b) (hw : b + 70 ≤ w) :
    y = zPack w n (fun k ↦ (cb * (c₁ k + 8 * c₀ k) + 2 ^ (62 - 1)) / 2 ^ 62) ∧
      ZFits w n fun k ↦ (cb * (c₁ k + 8 * c₀ k) + 2 ^ (62 - 1)) / 2 ^ 62 := by
  have hfit : ∀ k < n, |cb * (c₁ k + 8 * c₀ k)| + 2 ^ (62 - 1) < 2 ^ (w - 1) := fun k hk ↦ by
    have hb : (0 : ℤ) ≤ 2 ^ b := by positivity
    have a₁ := abs_le.mp (hc₁ k hk)
    have a₀ := abs_le.mp (hc₀ k hk)
    have hq : |c₁ k + 8 * c₀ k| ≤ 9 * 2 ^ b := by
      rw [abs_le]
      constructor <;> linarith [a₁.1, a₁.2, a₀.1, a₀.2]
    have hx : |cb * (c₁ k + 8 * c₀ k)| ≤ 2 ^ 67 * 2 ^ b :=
      (abs_mul_le_of_abs_le hcb hq).trans (by linarith)
    exact abs_add_half_lt (s := 62) hx (by norm_num) (by omega)
  subst h₁ h₀ hy
  exact ⟨zRound_mul_add_mul_zPack (s := 62) cb 8 (by omega) hfit, zFits_round_of_abs hfit⟩

/-- **A drift** (the vectors `8` and `10`): for constants `cu`, `cd1`, `cd2` of absolute value
at most `2 ^ 70`, stages with entries at most `2 ^ b` and `b + 80 ≤ w`, the vector is the
packed row of the entries `cu e_k + cd1 d_k + cd2 dd_k` rounded by `62` bits, and these fit
their slots. -/
theorem zRound_driftVec_zPack_of_le {w n b : ℕ} {cu cd1 cd2 x₁ x₂ x₃ y : ℤ}
    {e d dd : ℕ → ℤ} (hy : y = zRound w n 62 (driftVec cu cd1 cd2 x₁ x₂ x₃))
    (h₁ : x₁ = zPack w n e) (h₂ : x₂ = zPack w n d) (h₃ : x₃ = zPack w n dd)
    (hcu : |cu| ≤ 2 ^ 70) (hcd1 : |cd1| ≤ 2 ^ 70) (hcd2 : |cd2| ≤ 2 ^ 70)
    (he : ∀ k < n, |e k| ≤ 2 ^ b) (hd : ∀ k < n, |d k| ≤ 2 ^ b)
    (hdd : ∀ k < n, |dd k| ≤ 2 ^ b) (hw : b + 80 ≤ w) :
    y = zPack w n (fun k ↦ (cu * e k + cd1 * d k + cd2 * dd k + 2 ^ (62 - 1)) / 2 ^ 62) ∧
      ZFits w n fun k ↦ (cu * e k + cd1 * d k + cd2 * dd k + 2 ^ (62 - 1)) / 2 ^ 62 := by
  have hfit : ∀ k < n, |cu * e k + cd1 * d k + cd2 * dd k| + 2 ^ (62 - 1) < 2 ^ (w - 1) :=
    fun k hk ↦ abs_add_half_lt (s := 62)
      (abs_three_mul_le hcu hcd1 hcd2 (he k hk) (hd k hk) (hdd k hk)) (by norm_num) (by omega)
  subst h₁ h₂ h₃ hy
  exact ⟨zRound_driftVec_zPack (s := 62) cu cd1 cd2 (by omega) hfit, zFits_round_of_abs hfit⟩

/-- **The radial field-only vector** (the vector `6`): for constants `cu`, `cd1`, `cd2` of
absolute value at most `2 ^ 70` and `cb` at most `2 ^ 63`, stages with entries at most `2 ^ b`
and `b + 80 ≤ w`, the vector is the packed row of the entries
`2 (cu e_k + cd1 d_k + cd2 dd_k) + cb (4 q₀_k + q₁_k)` rounded by `63` bits, and these fit
their slots. -/
theorem zRound_driftQuot_zPack_of_le {w n b : ℕ} {cu cd1 cd2 cb x₁ x₂ x₃ z₀ z₁ y : ℤ}
    {e d dd q₀ q₁ : ℕ → ℤ}
    (hy : y = zRound w n 63 (Int.add (Int.mul 2 (driftVec cu cd1 cd2 x₁ x₂ x₃))
      (Int.mul cb (Int.add (Int.mul 4 z₀) z₁))))
    (h₁ : x₁ = zPack w n e) (h₂ : x₂ = zPack w n d) (h₃ : x₃ = zPack w n dd)
    (h₄ : z₀ = zPack w n q₀) (h₅ : z₁ = zPack w n q₁)
    (hcu : |cu| ≤ 2 ^ 70) (hcd1 : |cd1| ≤ 2 ^ 70) (hcd2 : |cd2| ≤ 2 ^ 70) (hcb : |cb| ≤ 2 ^ 63)
    (he : ∀ k < n, |e k| ≤ 2 ^ b) (hd : ∀ k < n, |d k| ≤ 2 ^ b)
    (hdd : ∀ k < n, |dd k| ≤ 2 ^ b) (hq₀ : ∀ k < n, |q₀ k| ≤ 2 ^ b)
    (hq₁ : ∀ k < n, |q₁ k| ≤ 2 ^ b) (hw : b + 80 ≤ w) :
    y = zPack w n (fun k ↦ (2 * (cu * e k + cd1 * d k + cd2 * dd k) +
          cb * (4 * q₀ k + q₁ k) + 2 ^ (63 - 1)) / 2 ^ 63) ∧
      ZFits w n fun k ↦ (2 * (cu * e k + cd1 * d k + cd2 * dd k) +
          cb * (4 * q₀ k + q₁ k) + 2 ^ (63 - 1)) / 2 ^ 63 := by
  have hfit : ∀ k < n, |2 * (cu * e k + cd1 * d k + cd2 * dd k) + cb * (4 * q₀ k + q₁ k)| +
      2 ^ (63 - 1) < 2 ^ (w - 1) := fun k hk ↦ by
    have hb : (0 : ℤ) ≤ 2 ^ b := by positivity
    have p := abs_le.mp (abs_three_mul_le hcu hcd1 hcd2 (he k hk) (hd k hk) (hdd k hk))
    have a₀ := abs_le.mp (hq₀ k hk)
    have a₁ := abs_le.mp (hq₁ k hk)
    have hq : |4 * q₀ k + q₁ k| ≤ 5 * 2 ^ b := by
      rw [abs_le]
      constructor <;> linarith [a₀.1, a₀.2, a₁.1, a₁.2]
    have r := abs_le.mp (abs_mul_le_of_abs_le hcb hq)
    have hx : |2 * (cu * e k + cd1 * d k + cd2 * dd k) + cb * (4 * q₀ k + q₁ k)| ≤
        2 ^ 74 * 2 ^ b := by
      rw [abs_le]
      constructor <;> linarith [p.1, p.2, r.1, r.2]
    exact abs_add_half_lt (s := 63) hx (by norm_num) (by omega)
  subst h₁ h₂ h₃ h₄ h₅ hy
  exact ⟨zRound_driftQuot_zPack (s := 63) cu cd1 cd2 cb (by omega) hfit,
    zFits_round_of_abs hfit⟩

/-! ### The 23 vectors as packed rows -/

/-- **The 23 vectors of scalars of a node as packed rows that fit.** At a node with node
words, let the 23 first stages be the packed rows of integers `st s` in their slots (`hst`),
with entries at most `2 ^ bF` for the stages of the fields and of the pressure (`s < 14`),
`2 ^ bT` for the tables (`14 ≤ s < 17`) and `2 ^ bP` for the profile (`17 ≤ s < 23`), and let
the slots be wide enough: `bF + 80 ≤ K.w`, `bT + 2 ≤ K.wt`, `bP + 70 ≤ K.v`. Then every vector
`v < 23` of the program is the packed row of the integers `vecRow a st v` in its slots, and
these integers fit the slots. This is what the series of the leaves read. Each case is the
statement of the kind of the vector at the stages it reads; the constants of the node are
bounded by `abs_nodeWords_le`, `abs_cu_le`, `abs_cd1_le`, `abs_cd2_le` and `abs_sinSq_le`. -/
theorem scalars_getD_eq_zPack {a : ℕ} {β : ℝ}
    (hw : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β)) {st : ℕ → ℕ → ℤ}
    {bF bT bP : ℕ}
    (hst : ∀ s < 23, (K.stageList a).getD s 0 = zPack (K.stageWidth s) (K.vecLen s) (st s))
    (hbF : ∀ s < 14, ∀ k < K.nF, |st s k| ≤ 2 ^ bF)
    (hbT : ∀ s, 14 ≤ s → s < 17 → ∀ k < K.nF, |st s k| ≤ 2 ^ bT)
    (hbP : ∀ s, 17 ≤ s → s < 23 → ∀ k < K.K, |st s k| ≤ 2 ^ bP)
    (hwF : bF + 80 ≤ K.w) (hwT : bT + 2 ≤ K.wt) (hwP : bP + 70 ≤ K.v) {v : ℕ} (hv : v < 23) :
    (K.scalars a).getD v 0 = zPack (K.vecWidth v) (K.vecLen v) (K.vecRow a st v) ∧
      ZFits (K.vecWidth v) (K.vecLen v) (K.vecRow a st v) := by
  -- the constants of the node
  have hS : |K.sinB a| ≤ 2 ^ 63 := (abs_nodeWords_le hw).1.trans (by norm_num)
  have hC : |K.cosB a| ≤ 2 ^ 63 := (abs_nodeWords_le hw).2.trans (by norm_num)
  have hQ : |K.sinSq a| ≤ 2 ^ 63 := (K.abs_sinSq_le hw).trans (by norm_num)
  have hU : |K.cu a| ≤ 2 ^ 70 := (K.abs_cu_le hw).trans (by norm_num)
  have hD1 : |K.cd1 a| ≤ 2 ^ 70 := (K.abs_cd1_le hw).trans (by norm_num)
  have hD2 : |K.cd2 a| ≤ 2 ^ 70 := (K.abs_cd2_le hw).trans (by norm_num)
  -- the widths
  have wF1 : bF + 1 < K.w := by omega
  have wF70 : bF + 70 ≤ K.w := by omega
  have wT1 : bT + 1 < K.wt := by omega
  have wP1 : bP + 1 < K.v := by omega
  interval_cases v
  · exact stageVec_zPack_of_le (K.scalarsOf_getD_zero a (K.stageList a))
      (hst 0 (by norm_num)) (hbF 0 (by norm_num)) wF1
  · exact stageVec_zPack_of_le (K.scalarsOf_getD_one a (K.stageList a))
      (hst 1 (by norm_num)) (hbF 1 (by norm_num)) wF1
  · exact stageVec_zPack_of_le (K.scalarsOf_getD_two a (K.stageList a))
      (hst 2 (by norm_num)) (hbF 2 (by norm_num)) wF1
  · exact weightedVec_zPack_of_le (K.scalarsOf_getD_three a (K.stageList a))
      (hst 3 (by norm_num)) (hst 0 (by norm_num)) hC hS (hbF 3 (by norm_num))
      (hbF 0 (by norm_num)) wF70
  · exact weightedVec_zPack_of_le (K.scalarsOf_getD_four a (K.stageList a))
      (hst 4 (by norm_num)) (hst 1 (by norm_num)) hC hS (hbF 4 (by norm_num))
      (hbF 1 (by norm_num)) wF70
  · exact weightedVec_zPack_of_le (K.scalarsOf_getD_five a (K.stageList a))
      (hst 5 (by norm_num)) (hst 2 (by norm_num)) hC hS (hbF 5 (by norm_num))
      (hbF 2 (by norm_num)) wF70
  · exact zRound_driftQuot_zPack_of_le (K.scalarsOf_getD_six a (K.stageList a))
      (hst 0 (by norm_num)) (hst 3 (by norm_num)) (hst 6 (by norm_num)) (hst 9 (by norm_num))
      (hst 10 (by norm_num)) hU hD1 hD2 hC (hbF 0 (by norm_num)) (hbF 3 (by norm_num))
      (hbF 6 (by norm_num)) (hbF 9 (by norm_num)) (hbF 10 (by norm_num)) hwF
  · exact zRound_mul_zPack_of_le (K.scalarsOf_getD_seven a (K.stageList a))
      (hst 9 (by norm_num)) hC (hbF 9 (by norm_num)) wF70
  · exact zRound_driftVec_zPack_of_le (K.scalarsOf_getD_eight a (K.stageList a))
      (hst 1 (by norm_num)) (hst 4 (by norm_num)) (hst 7 (by norm_num)) hU hD1 hD2
      (hbF 1 (by norm_num)) (hbF 4 (by norm_num)) (hbF 7 (by norm_num)) hwF
  · exact zRound_mul_add_mul_zPack_of_le (K.scalarsOf_getD_nine a (K.stageList a))
      (hst 10 (by norm_num)) (hst 9 (by norm_num)) hC (hbF 10 (by norm_num))
      (hbF 9 (by norm_num)) wF70
  · exact zRound_driftVec_zPack_of_le (K.scalarsOf_getD_ten a (K.stageList a))
      (hst 2 (by norm_num)) (hst 5 (by norm_num)) (hst 8 (by norm_num)) hU hD1 hD2
      (hbF 2 (by norm_num)) (hbF 5 (by norm_num)) (hbF 8 (by norm_num)) hwF
  · exact zRound_neg_mul_zPack_of_le (K.scalarsOf_getD_eleven a (K.stageList a))
      (hst 11 (by norm_num)) hC (hbF 11 (by norm_num)) wF70
  · exact stageVec_zPack_of_le (K.scalarsOf_getD_twelve a (K.stageList a))
      (hst 14 (by norm_num)) (hbT 14 (by norm_num) (by norm_num)) wT1
  · exact stageVec_zPack_of_le (K.scalarsOf_getD_thirteen a (K.stageList a))
      (hst 15 (by norm_num)) (hbT 15 (by norm_num) (by norm_num)) wT1
  · exact stageVec_zPack_of_le (K.scalarsOf_getD_fourteen a (K.stageList a))
      (hst 16 (by norm_num)) (hbT 16 (by norm_num) (by norm_num)) wT1
  · exact weightedVec_zPack_of_le (K.scalarsOf_getD_fifteen a (K.stageList a))
      (hst 12 (by norm_num)) (hst 13 (by norm_num)) hS hQ (hbF 12 (by norm_num))
      (hbF 13 (by norm_num)) wF70
  · exact stageVec_zPack_of_le (K.scalarsOf_getD_sixteen a (K.stageList a))
      (hst 13 (by norm_num)) (hbF 13 (by norm_num)) wF1
  · exact stageVec_zPack_of_le (K.scalarsOf_getD_seventeen a (K.stageList a))
      (hst 17 (by norm_num)) (hbP 17 (by norm_num) (by norm_num)) wP1
  · exact stageVec_zPack_of_le (K.scalarsOf_getD_eighteen a (K.stageList a))
      (hst 18 (by norm_num)) (hbP 18 (by norm_num) (by norm_num)) wP1
  · exact stageVec_zPack_of_le (K.scalarsOf_getD_nineteen a (K.stageList a))
      (hst 19 (by norm_num)) (hbP 19 (by norm_num) (by norm_num)) wP1
  · exact weightedVec_zPack_of_le (K.scalarsOf_getD_twenty a (K.stageList a))
      (hst 20 (by norm_num)) (hst 17 (by norm_num)) hC hS (hbP 20 (by norm_num) (by norm_num))
      (hbP 17 (by norm_num) (by norm_num)) hwP
  · exact weightedVec_zPack_of_le (K.scalarsOf_getD_twentyOne a (K.stageList a))
      (hst 21 (by norm_num)) (hst 18 (by norm_num)) hC hS (hbP 21 (by norm_num) (by norm_num))
      (hbP 18 (by norm_num) (by norm_num)) hwP
  · exact weightedVec_zPack_of_le (K.scalarsOf_getD_twentyTwo a (K.stageList a))
      (hst 22 (by norm_num)) (hst 19 (by norm_num)) hC hS (hbP 22 (by norm_num) (by norm_num))
      (hbP 19 (by norm_num) (by norm_num)) hwP

/-! ### The two numbers of every vector -/

/-- **The vectors of a field against their exact values, summed over the columns.** At a node
with node words, for a field of scale `22` and columns `idx l`: if every first stage `s < 17`
has the record `ColsNear` with the exact stage `X s` and the numbers `E s`, `Ξ s`, then every
vector `v < 17` has the record with the exact vector `vecExact`, the summed distance `vecErr`
and the summed size `vecSize`. This is what a series of the vector needs of its scalars. Each
case is the rule of the kind of the vector at the stages it reads. -/
theorem vecRow_colsNear {a : ℕ} {β : ℝ}
    (hw : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β)) {L m : ℕ} {σ : ℝ}
    (hσ : σ = 22) {st : ℕ → ℕ → ℤ} {idx : Fin L → ℕ} {X : ℕ → Fin L → ℝ} {E Ξ : ℕ → ℝ}
    (h : ∀ s < 17, ColsNear m (fun l ↦ st s (idx l)) (X s) (E s) (Ξ s)) {v : ℕ} (hv : v < 17) :
    ColsNear m (fun l ↦ K.vecRow a st v (idx l))
      (vecExact σ (Real.sin β) (Real.cos β) X v) (vecErr m L E Ξ v) (vecSize Ξ v) := by
  subst hσ
  interval_cases v
  · exact h 0 (by norm_num)
  · exact h 1 (by norm_num)
  · exact h 2 (by norm_num)
  · exact ColsNear.weighted K hw (h 3 (by norm_num)) (h 0 (by norm_num))
  · exact ColsNear.weighted K hw (h 4 (by norm_num)) (h 1 (by norm_num))
  · exact ColsNear.weighted K hw (h 5 (by norm_num)) (h 2 (by norm_num))
  · exact ColsNear.driftQuot K hw (h 0 (by norm_num)) (h 3 (by norm_num)) (h 6 (by norm_num))
      (ColsNear.mulAdd (k := 4) (w := 4) (by norm_num) (by norm_num) (h 9 (by norm_num))
        (h 10 (by norm_num)))
  · exact ColsNear.cosMul K hw (h 9 (by norm_num))
  · exact ColsNear.drift K hw (h 1 (by norm_num)) (h 4 (by norm_num)) (h 7 (by norm_num))
  · exact ColsNear.cosMul K hw (ColsNear.addMul (k := 8) (w := 8) (by norm_num) (by norm_num)
      (h 9 (by norm_num)) (h 10 (by norm_num)))
  · exact ColsNear.drift K hw (h 2 (by norm_num)) (h 5 (by norm_num)) (h 8 (by norm_num))
  · exact ColsNear.negCosMul K hw (h 11 (by norm_num))
  · exact h 14 (by norm_num)
  · exact h 15 (by norm_num)
  · exact h 16 (by norm_num)
  · exact ColsNear.pressure K hw (h 12 (by norm_num)) (h 13 (by norm_num))
  · exact h 13 (by norm_num)

/-- **The vectors of the profile against their exact values, summed over the columns.** At a
node with node words and columns `idx l`: if every first stage `17 ≤ s < 23` has the record
`ColsNear` with the exact stage `X s` and the numbers `E s`, `Ξ s`, then every vector
`17 ≤ v < 23` has the record with the exact vector `profVecExact`, the summed distance `vecErr`
and the summed size `vecSize`. The vectors `17, 18, 19` are first stages; `20, 21, 22` are
weighted derivatives. -/
theorem vecRow_profColsNear {a : ℕ} {β : ℝ}
    (hw : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β)) {L m : ℕ}
    {st : ℕ → ℕ → ℤ} {idx : Fin L → ℕ} {X : ℕ → Fin L → ℝ} {E Ξ : ℕ → ℝ}
    (h : ∀ s, 17 ≤ s → s < 23 → ColsNear m (fun l ↦ st s (idx l)) (X s) (E s) (Ξ s)) {v : ℕ}
    (h17 : 17 ≤ v) (hv : v < 23) :
    ColsNear m (fun l ↦ K.vecRow a st v (idx l))
      (profVecExact (Real.sin β) (Real.cos β) X v) (vecErr m L E Ξ v) (vecSize Ξ v) := by
  interval_cases v
  · exact h 17 (by norm_num) (by norm_num)
  · exact h 18 (by norm_num) (by norm_num)
  · exact h 19 (by norm_num) (by norm_num)
  · exact ColsNear.weighted K hw (h 20 (by norm_num) (by norm_num))
      (h 17 (by norm_num) (by norm_num))
  · exact ColsNear.weighted K hw (h 21 (by norm_num) (by norm_num))
      (h 18 (by norm_num) (by norm_num))
  · exact ColsNear.weighted K hw (h 22 (by norm_num) (by norm_num))
      (h 19 (by norm_num) (by norm_num))

end OperatorKernel

end NavierStokes.Nonuniqueness.Exact.InverseResidual
