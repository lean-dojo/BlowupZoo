/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.StageSound
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientPrograms

/-!
# The rounded rows of the gradient programs stand for the exact rows

## Motivation

The kernel computes rounded first-stage rows `gradientStage` for the gradient form of the
stored odd fields (`Exact/OddFields/GradientPrograms.lean`), for the gradient bounds of Hou,
Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43). How far is a rounded slot, on the
grid `2^-(D-r)`, from the exact row, the sum over the terms of the data row times the number
of the mode?

## The idea

One slot `l` of the first stage is the exact integer `∑ₘ (Rₘ - α) Sₘ`, with the numbers `Rₘ`
of the program, their offset `α` and the numerators `Sₘ` of the column `l` of the data rows
(SymLean's `signedSlot_packedRowCombination`). The number `(Rₘ - α) / 2^62` is within
`wtₘ / 2^62` of the mode, so the exact slot `∑ₘ Sₘ · modeₘ / 2^D` is within
`∑ₘ |Sₘ| wtₘ / 2^(D+62)` of the first-stage slot over `2^(D+62)`, and the two roundings move
that by at most `(1/2 + 2⁻⁶³) / 2^(D-r)` (`FiniteRank.abs_massRounded_roundRow_sub_le`). Only
the column `l` enters: the bound of a slot has no factor for the 150 columns of the row. With
the bound `d` of the numerators the sum is at most `2M · d · Wt`.

## Main results

* `FiniteRank.abs_slot_sub_roundRow_le` (scope: all first stages of rows of 150 slots of width
  `w = r + 127`, `1 ≤ r ≤ D`, all numbers `R`, offsets, data rows, modes and weights `wt`, every
  slot that fits `r + 125` bits): the bound of one slot above.
* `abs_sub_gradientStage_slot_le_sum` (all fields with `FieldRows` and `M` radial modes, all
  `N`, nodes `a`, triples `t`, components `c`, all bounds `d` that meet the two fit conditions,
  all numbers `mode k` with the two facts on the numbers of the program, every column `l`): one
  exact slot is within `(∑ₖ |Sₖ|) Wt / 2^(D+62) + (1/2 + 2⁻⁶³) / 2^(D-r)` of the rounded slot
  over `2^(D-r)`, with the sum of the numerators of the column over the terms.
* `gradientSlotError` (definition), `abs_sub_gradientStage_slot_le` (the same scope): the bound
  with `2M · d` for the sum of the numerators.

## Relations

Uses `FiniteRank.abs_massRounded_roundRow_sub_le` (`Exact/Trial/MassRows.lean`), SymLean's
`signedSlot_packedRowCombination`, `fitsSlot_sum_mul_le`, `natAbs_signedSlot_firstStage_le`,
and `stageData_lt`, `natAbs_signedSlot_stageData_le`, `stageCount_eq` (`StageSlots.lean`).
`FiniteRank.abs_sepSum_sub_roundRow_le` (`Exact/Trial/MassRows.lean`) is the bound of a whole
row against numbers of the columns; its proof has the same two steps, and for one slot it
gives a bound 150 times larger in the first term. The twin for the mass rows is
`abs_massNodeValue_sub_roundedPartV_le` (`StageSound.lean`). The two hypotheses on the numbers
are the statements `abs_gradientCoef_sub_le` and `natAbs_gradientCoef_sub_le` of the coefficient
lemmas (`GradientCoefs.lean`) for `mode = gradientMode N M a t c`, and for the slope row
`abs_gradientCoef_sub_le_slope`, `natAbs_gradientCoef_sub_le_slope` (`GradientSlopeCoefs.lean`).
The exact rows are the numbers of `Exact/OddFields/GradientRows.lean`. `GradientModeRows.lean`
applies `abs_sub_gradientStage_slot_le` to them, for every row.

## What stays open

The two facts are hypotheses, so no statement here is for `gradientMode` itself. The sum of
the numerators of a column is bounded by `2M · d` only; a kernel bound of these sums for stored
fields would make the first term smaller (for the 25 odd inverse fields of the November data
the sums are below `2¹¹¹` in floating point, against `600 · 2¹¹⁰`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics Finset

/-- **One slot of a rounded first stage.** Let `H` be the first stage `∑ₘ (Rₘ - α) Dₘ` of `n₁`
data rows of 150 slots of width `w = r + 127`, `1 ≤ r ≤ D`, with numbers within `ρ m` of their
offset, numerators of absolute value at most `d` and `2 (∑ ρ) d < 2^w`. If the number
`(Rₘ - α) / 2^62` is within `wt m / 2^62` of `mode m` and the slot `l < 150` of `H` is below
`2^(r+125)` in absolute value, then the exact slot `∑ₘ Sₘ · mode m / 2^D`, with `Sₘ` the
numerator of the slot `l` of the row `m`, is within
`(∑ₘ |Sₘ| wt m) / 2^(D+62) + (1/2 + 2⁻⁶³) / 2^(D-r)` of the rounded slot
`massRounded (roundRow w r H) l` over `2^(D-r)`. Only the column `l` enters. -/
theorem abs_slot_sub_roundRow_le {n₁ D w r α d : ℕ} (R Drow ρ : ℕ → ℕ) (mode wt : ℕ → ℝ)
    (hcoef : ∀ m < n₁, |((R m : ℝ) - (α : ℝ)) / 2 ^ 62 - mode m| ≤ wt m * (1 / 2 ^ 62))
    (hD : ∀ m < n₁, Drow m < 2 ^ (w * 150))
    (hRb : ∀ m < n₁, ((R m : ℤ) - α).natAbs ≤ ρ m)
    (hDb : ∀ m < n₁, ∀ l < 150, (signedSlot w l (Drow m)).natAbs ≤ d)
    (hr : 1 ≤ r) (hrw : r + 127 = w) (hrD : r ≤ D)
    (h₁ : 2 * (∑ m ∈ range n₁, ρ m) * d < 2 ^ w) {l : ℕ} (hl : l < 150)
    (hfit : (signedSlot w l (packedRowCombination w 150 n₁ α R Drow)).natAbs <
      2 ^ (r + 125)) :
    |(∑ m ∈ range n₁, (signedSlot w l (Drow m) : ℝ) * mode m) / 2 ^ D -
        (massRounded (roundRow w r (packedRowCombination w 150 n₁ α R Drow)) l : ℝ) /
          2 ^ (D - r)| ≤
      (∑ m ∈ range n₁, |(signedSlot w l (Drow m) : ℝ)| * wt m) / 2 ^ (D + 62) +
        (1 / 2 + 1 / 2 ^ 63) / 2 ^ (D - r) := by
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = packedRowCombination w 150 n₁ α R Drow := ⟨_, rfl⟩
  rw [← hH] at hfit ⊢
  -- the slot of the first stage is the exact integer combination
  have hone : ((signedSlot w l H : ℤ) : ℝ) =
      ∑ m ∈ range n₁, ((R m : ℝ) - (α : ℝ)) * (signedSlot w l (Drow m) : ℝ) := by
    have h := signedSlot_packedRowCombination hD (fun k hk ↦ fitsSlot_sum_mul_le ρ
      (fun m hm ↦ hRb m hm) (fun m hm ↦ hDb m hm k hk) h₁) hl
    rw [hH, h]
    push_cast
    rfl
  have hbound : |((signedSlot w l H : ℤ) : ℝ)| < 2 ^ (r + 125) := by
    have h' : (((signedSlot w l H).natAbs : ℕ) : ℝ) < ((2 ^ (r + 125) : ℕ) : ℝ) := by
      exact_mod_cast hfit
    rw [Nat.cast_natAbs, Int.cast_abs] at h'
    exact_mod_cast h'
  have hround := abs_massRounded_roundRow_sub_le hr hrw hl hbound
  -- the error of the numbers of the program, term by term
  have hterm : |∑ m ∈ range n₁, (signedSlot w l (Drow m) : ℝ) *
      (mode m - ((R m : ℝ) - (α : ℝ)) / 2 ^ 62)| ≤
      (∑ m ∈ range n₁, |(signedSlot w l (Drow m) : ℝ)| * wt m) / 2 ^ 62 := by
    rw [sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm ↦ ?_)
    rw [abs_mul, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h := hcoef m (mem_range.mp hm)
    rw [abs_sub_comm] at h
    exact h.trans_eq (by ring)
  -- the split of the difference into the two errors
  have hsum : ∑ m ∈ range n₁, (signedSlot w l (Drow m) : ℝ) *
      (mode m - ((R m : ℝ) - (α : ℝ)) / 2 ^ 62) =
      ∑ m ∈ range n₁, (signedSlot w l (Drow m) : ℝ) * mode m -
        ((signedSlot w l H : ℤ) : ℝ) / 2 ^ 62 := by
    rw [hone, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun m _ ↦ by ring
  have hD' : (2 : ℝ) ^ D = 2 ^ (D - r) * 2 ^ r := by
    rw [← pow_add]
    congr 1
    omega
  have hsplit : (∑ m ∈ range n₁, (signedSlot w l (Drow m) : ℝ) * mode m) / 2 ^ D -
      (massRounded (roundRow w r H) l : ℝ) / 2 ^ (D - r) =
      (∑ m ∈ range n₁, (signedSlot w l (Drow m) : ℝ) *
        (mode m - ((R m : ℝ) - (α : ℝ)) / 2 ^ 62)) / 2 ^ D -
      ((massRounded (roundRow w r H) l : ℝ) - ((signedSlot w l H : ℤ) : ℝ) / 2 ^ (r + 62)) /
        2 ^ (D - r) := by
    rw [hsum, hD', pow_add 2 r 62]
    field_simp
    ring
  rw [hsplit]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ D), pow_add, mul_comm, ← div_div]
    exact div_le_div_of_nonneg_right hterm (by positivity : (0 : ℝ) ≤ 2 ^ D)
  · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (D - r))]
    exact div_le_div_of_nonneg_right hround (by positivity)

end NavierStokes.Nonuniqueness.FiniteRank

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics Finset
open NavierStokes.SpectralProfile.Eigenpair
open NavierStokes.Nonuniqueness.FiniteRank (massRounded abs_slot_sub_roundRow_le)

/-- **One exact slot of a gradient program from the rounded first stage, with the sum of the
numerators.** For a field with data rows `FieldRows` on the grid `2^-D` in slots of width
`w = r + 127`, `1 ≤ r ≤ D`, with a numerator bound `d` that meets the two fit conditions, every
rule `N`, node `a`, triple `t`, component `c`, any `Wt ≥ 0` and numbers `mode k` of the terms such
that the number `gradientCoef` of the program minus its offset, over `2^62`, is within
`Wt / 2^62` of `mode k`, and that difference of integers is at most `(4M+10) 2^52` in absolute
value (the forms of `abs_gradientCoef_sub_le` and `natAbs_gradientCoef_sub_le` of
`GradientCoefs.lean`): for every column `l` the exact slot `(∑ₖ Sₖ · mode k) / 2^D`, with `Sₖ`
the numerator of the slot `l` of the data row `k`, is within
`(∑ₖ |Sₖ|) Wt / 2^(D+62) + (1/2 + 2⁻⁶³) / 2^(D-r)` of the rounded slot `l` of `gradientStage`
over `2^(D-r)`. -/
theorem abs_sub_gradientStage_slot_le_sum {M : ℕ} {B : CandidateCoefficients M 150}
    {D w r d : ℕ} {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (hr : 1 ≤ r)
    (hrw : r + 127 = w) (hrD : r ≤ D)
    (h₁ : 2 * (2 * M) * ((4 * M + 10) * 2 ^ 52) * d < 2 ^ w)
    (h₂ : 2 * M * ((4 * M + 10) * 2 ^ 52) * d < 2 ^ (r + 125))
    (N lit a t c : ℕ) (mode : ℕ → ℝ) {Wt : ℝ}
    (hcoef : ∀ k < stageCount M c,
      |((gradientCoef N M lit a t c k : ℤ) - (gradientOffset M t c : ℤ) : ℝ) / 2 ^ 62 -
        mode k| ≤ Wt * (1 / 2 ^ 62))
    (hnat : ∀ k < stageCount M c,
      ((gradientCoef N M lit a t c k : ℤ) - (gradientOffset M t c : ℤ)).natAbs ≤
        (4 * M + 10) * 2 ^ 52)
    (l : Fin 150) :
    |(∑ k : Fin (stageCount M c),
          (signedSlot w l (stageData w M rad sw c k) : ℝ) * mode k) / 2 ^ D -
        (massRounded (gradientStage w r N M lit a rad sw t c) l : ℝ) / 2 ^ (D - r)| ≤
      (∑ k : Fin (stageCount M c), |(signedSlot w l (stageData w M rad sw c k) : ℝ)|) * Wt /
          2 ^ (D + 62) +
        (1 / 2 + 1 / 2 ^ 63) / 2 ^ (D - r) := by
  have hn2M : stageCount M c ≤ 2 * M := by
    rw [stageCount_eq]
    split_ifs <;> omega
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = (4 * M + 10) * 2 ^ 52 := ⟨_, rfl⟩
  rw [← hρ] at h₁ h₂
  have hD : ∀ m < stageCount M c, stageData w M rad sw c m < 2 ^ (w * 150) := fun m hm ↦
    stageData_lt hB.rad_lt hB.sw_lt hm
  have hRb : ∀ m < stageCount M c,
      ((gradientCoef N M lit a t c m : ℤ) - (gradientOffset M t c : ℤ)).natAbs ≤ ρ :=
    fun m hm ↦ by
      rw [hρ]
      exact hnat m hm
  have hDb : ∀ m < stageCount M c, ∀ l < 150,
      (signedSlot w l (stageData w M rad sw c m)).natAbs ≤ d := fun m hm l hl ↦
    natAbs_signedSlot_stageData_le hB.rad_le hB.sw_le hm hl
  have hnρ : stageCount M c * ρ * d ≤ 2 * M * ρ * d :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn2M)
  have h₁' : 2 * (∑ _m ∈ range (stageCount M c), ρ) * d < 2 ^ w := by
    rw [sum_const, card_range, smul_eq_mul]
    calc 2 * (stageCount M c * ρ) * d = 2 * (stageCount M c * ρ * d) := by ring
      _ ≤ 2 * (2 * M * ρ * d) := Nat.mul_le_mul_left _ hnρ
      _ = 2 * (2 * M) * ρ * d := by ring
      _ < 2 ^ w := h₁
  have h₁'' : 2 * stageCount M c * ρ * d < 2 ^ w := by
    calc 2 * stageCount M c * ρ * d = 2 * (stageCount M c * ρ * d) := by ring
      _ ≤ 2 * (2 * M * ρ * d) := Nat.mul_le_mul_left _ hnρ
      _ = 2 * (2 * M) * ρ * d := by ring
      _ < 2 ^ w := h₁
  have hfit : (signedSlot w l (packedRowCombination w 150 (stageCount M c)
      (gradientOffset M t c) (gradientCoef N M lit a t c) (stageData w M rad sw c))).natAbs <
      2 ^ (r + 125) :=
    lt_of_le_of_lt ((natAbs_signedSlot_firstStage_le hD hRb hDb h₁'' l.isLt).trans hnρ) h₂
  have hcoef' : ∀ m < stageCount M c,
      |((gradientCoef N M lit a t c m : ℝ) - (gradientOffset M t c : ℝ)) / 2 ^ 62 - mode m| ≤
        Wt * (1 / 2 ^ 62) := fun m hm ↦ by
    have h := hcoef m hm
    push_cast at h
    exact h
  have key := abs_slot_sub_roundRow_le (gradientCoef N M lit a t c) (stageData w M rad sw c)
    (fun _ ↦ ρ) mode (fun _ ↦ Wt) hcoef' hD hRb hDb hr hrw hrD h₁' l.isLt hfit
  rw [← Fin.sum_univ_eq_sum_range
      (fun k ↦ (signedSlot w l (stageData w M rad sw c k) : ℝ) * mode k) (stageCount M c),
    ← Fin.sum_univ_eq_sum_range
      (fun k ↦ |(signedSlot w l (stageData w M rad sw c k) : ℝ)| * Wt) (stageCount M c),
    ← sum_mul] at key
  exact key

/-- The bound of the distance of one exact slot of a row of the gradient program from its
rounded slot over `2^(D-r)`, for a field with `M` radial modes, data on the grid `2^-D` with
numerators of absolute value at most `d`, rounded by `2^r`, and numbers of the modes with the
bound `Wt`: the first term is the error of the numbers of the program on the at most `2M`
terms of one column, the second the two roundings. -/
def gradientSlotError (M D r d : ℕ) (Wt : ℝ) : ℝ :=
  2 * (M : ℝ) * ((d : ℝ) / 2 ^ D * Wt) * (1 / 2 ^ 62) + (1 / 2 + 1 / 2 ^ 63) / 2 ^ (D - r)

/-- **One exact slot of a gradient program from the rounded first stage.** Under the
hypotheses of `abs_sub_gradientStage_slot_le_sum` and `Wt ≥ 0`, for every column `l` the exact
slot `(∑ₖ slot_l(data k) · mode k) / 2^D` is within `gradientSlotError M D r d Wt` of the
rounded slot `l` of `gradientStage` over `2^(D-r)`: the at most `2M` numerators of the column
are at most `d` in absolute value. -/
theorem abs_sub_gradientStage_slot_le {M : ℕ} {B : CandidateCoefficients M 150} {D w r d : ℕ}
    {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (hr : 1 ≤ r) (hrw : r + 127 = w)
    (hrD : r ≤ D) (h₁ : 2 * (2 * M) * ((4 * M + 10) * 2 ^ 52) * d < 2 ^ w)
    (h₂ : 2 * M * ((4 * M + 10) * 2 ^ 52) * d < 2 ^ (r + 125))
    (N lit a t c : ℕ) (mode : ℕ → ℝ) {Wt : ℝ} (hWt : 0 ≤ Wt)
    (hcoef : ∀ k < stageCount M c,
      |((gradientCoef N M lit a t c k : ℤ) - (gradientOffset M t c : ℤ) : ℝ) / 2 ^ 62 -
        mode k| ≤ Wt * (1 / 2 ^ 62))
    (hnat : ∀ k < stageCount M c,
      ((gradientCoef N M lit a t c k : ℤ) - (gradientOffset M t c : ℤ)).natAbs ≤
        (4 * M + 10) * 2 ^ 52)
    (l : Fin 150) :
    |(∑ k : Fin (stageCount M c),
          (signedSlot w l (stageData w M rad sw c k) : ℝ) * mode k) / 2 ^ D -
        (massRounded (gradientStage w r N M lit a rad sw t c) l : ℝ) / 2 ^ (D - r)| ≤
      gradientSlotError M D r d Wt := by
  have hn2M : stageCount M c ≤ 2 * M := by
    rw [stageCount_eq]
    split_ifs <;> omega
  have hsum : ∑ k : Fin (stageCount M c),
      |(signedSlot w l (stageData w M rad sw c k) : ℝ)| ≤ 2 * (M : ℝ) * (d : ℝ) := by
    calc ∑ k : Fin (stageCount M c), |(signedSlot w l (stageData w M rad sw c k) : ℝ)|
        ≤ ∑ _k : Fin (stageCount M c), (d : ℝ) := sum_le_sum fun k _ ↦ by
          have h := natAbs_signedSlot_stageData_le hB.rad_le hB.sw_le k.isLt l.isLt (w := w)
          rw [← Int.cast_abs, Int.abs_eq_natAbs]
          exact_mod_cast h
      _ = (stageCount M c : ℝ) * (d : ℝ) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 2 * (M : ℝ) * (d : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hn2M) (Nat.cast_nonneg d)
  refine (abs_sub_gradientStage_slot_le_sum hB hr hrw hrD h₁ h₂ N lit a t c mode hcoef hnat
    l).trans ?_
  rw [gradientSlotError]
  refine add_le_add ?_ le_rfl
  have h62 : (0 : ℝ) < 2 ^ (D + 62) := by positivity
  rw [div_le_iff₀ h62, pow_add]
  have hD0 : (0 : ℝ) < 2 ^ D := by positivity
  have e : 2 * (M : ℝ) * ((d : ℝ) / 2 ^ D * Wt) * (1 / 2 ^ 62) * (2 ^ D * 2 ^ 62) =
      2 * (M : ℝ) * (d : ℝ) * Wt := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right hsum hWt

end NavierStokes.Nonuniqueness.Exact.OddFields
