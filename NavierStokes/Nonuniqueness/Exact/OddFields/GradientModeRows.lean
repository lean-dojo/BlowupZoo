/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientRows
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientSound
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientSlopeCoefs

/-!
# The rows of the gradient programs with the numbers `gradientMode`

## Motivation

The exact rows of the gradient programs are stated in `GradientRows.lean` with the numbers
`stageMode` and `slopeMode`, and the rounding bound of `GradientSound.lean` for any numbers,
for the gradient bounds of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43). The
coefficient lemmas (`GradientCoefs.lean`) have one definition `gradientMode` for the five
rows. What do the two modules say for `gradientMode`?

## The idea

`gradientMode` is a definition by cases on the row, and each case is one of the numbers of
`GradientRows.lean`: `stageMode` for the rows `A` and `C`, `4 stageMode 0 - stageMode 1` for
the flow rows (for the swirl, `stageMode 1` at a term `k < M` is the divergence of the even
sine), and `slopeMode` for the slope row, by definition.

## Main results

* `gradientMode_one`, `gradientMode_zero`, `gradientMode_zero_two`, `gradientMode_one_one`
  (all `N`, `M`, nodes, terms): the cases of `gradientMode`.
* `sum_stageData_mul_gradientMode_one_zero`, `_one_two`, `_zero`, `_zero_two`, `_one_one` (all
  fields with `FieldRows`, all `N`, `M`, nodes `a π/(2N)`, columns; the last three for a scale
  that is not zero): the five rows of `GradientRows.lean` with `gradientMode`.
* `gradientWeight_nonneg`, `abs_sub_gradientStage_slot_le_gradientMode` (all rows, sound
  literals, `N > 0`, `slopeWeightMax M ≤ (4M+10) 2^11`): one exact slot of a row with
  `gradientMode` is within `gradientSlotError M D r d (gradientWeight M)` of the rounded slot
  over `2^(D-r)`.
* `abs_sub_gradientRowStage_slot_le_gradientMode` (families of such fields, every rule `N > 0`
  with a sound literal of the rule `2N`, all rows `a`): the same for the rows
  `gradientRowStage` of the trapezoid rule, the node `2a` of the rule `2N`.

## Relations

Uses `gradientMode`, `gradientWeight`, `abs_gradientCoef_sub_le`, `natAbs_gradientCoef_sub_le`
(`GradientCoefs.lean`), `abs_gradientCoef_sub_le_slope`, `natAbs_gradientCoef_sub_le_slope`
(`GradientSlopeCoefs.lean`), the rows and the numbers `slopeMode` of `GradientRows.lean` and
`abs_sub_gradientStage_slot_le` (`GradientSound.lean`). The last statement is the hypothesis
`hslot` of `sum_sum_mul_mul_integral_sum_inner_fderiv_le_gradientRowGram`
(`GradientRowFinal.lean`).

## What stays open

Nothing for the rounding of the five rows. The bound uses the bound `d` of the numerators for
every term of a column, not the sum of the numerators of the column.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics Finset
open NavierStokes.SpectralProfile.Eigenpair
open NavierStokes.Nonuniqueness.FiniteRank (WordsSound massRounded)

/-! ### The cases of `gradientMode` -/

/-- In triple `1` the number of a row `c ≠ 1` is `stageMode` at `last = false`. -/
theorem gradientMode_one {N M a c k : ℕ} (hc : c ≠ 1) :
    gradientMode N M a 1 c k = stageMode N M a false c k := by
  rw [gradientMode, ite_eq_right (by decide : ¬(1 : ℕ) = 0), ite_eq_right hc]

/-- In triple `0` the number of a row `c ≠ 2` is `4 stageMode 0 - stageMode 1`. -/
theorem gradientMode_zero {N M a c k : ℕ} (hc : c ≠ 2) :
    gradientMode N M a 0 c k = 4 * stageMode N M a false 0 k - stageMode N M a false 1 k := by
  rw [gradientMode, ite_eq_left (rfl : (0 : ℕ) = 0), ite_eq_right hc]

/-- In triple `0` the number of a term `k < M` of the swirl row is
`4 stageMode 2 - stageMode 1`: for `k < M`, `stageMode 1` is the divergence of the even sine
over `2^11`. -/
theorem gradientMode_zero_two {N M a k : ℕ} (hk : k < M) :
    gradientMode N M a 0 2 k = 4 * stageMode N M a false 2 k - stageMode N M a false 1 k := by
  rw [gradientMode, ite_eq_left (rfl : (0 : ℕ) = 0), ite_eq_left (rfl : (2 : ℕ) = 2),
    stageMode_false_one_lt hk]

/-- The number of the slope row is `slopeMode` at the node `a π/(2N)`, by definition. -/
theorem gradientMode_one_one (N M a k : ℕ) :
    gradientMode N M a 1 1 k = slopeMode M k (a * Real.pi / (2 * N)) := by
  rw [gradientMode, ite_eq_right (by decide : ¬(1 : ℕ) = 0), ite_eq_left (rfl : (1 : ℕ) = 1)]

/-! ### The five rows -/

/-- **The row `A` of triple `1` with `gradientMode`**: `2^D` times the radial column sum over
`2^10`, for a field with `FieldRows`, every node `β = a π/(2N)` and every column. -/
theorem sum_stageData_mul_gradientMode_one_zero {M : ℕ} {B : CandidateCoefficients M 150}
    {D w d : ℕ} {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (N a : ℕ) (l : Fin 150) :
    ∑ k ∈ range (stageCount M 0), (signedSlot w l (stageData w M rad sw 0 k) : ℝ) *
        gradientMode N M a 1 0 k =
      2 ^ D * (B.columnValue 0 l (a * Real.pi / (2 * N)) / 2 ^ 10) := by
  simp only [gradientMode_one (by decide : (0 : ℕ) ≠ 1)]
  exact sum_stageData_mul_stageMode_zero hB N a l

/-- **The row `C` of triple `1` with `gradientMode`**: `2^D` times the swirl column sum over
`2^10`, for a field with `FieldRows`, every node `β = a π/(2N)` and every column. -/
theorem sum_stageData_mul_gradientMode_one_two {M : ℕ} {B : CandidateCoefficients M 150}
    {D w d : ℕ} {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (N a : ℕ) (l : Fin 150) :
    ∑ k ∈ range (stageCount M 2), (signedSlot w l (stageData w M rad sw 2 k) : ℝ) *
        gradientMode N M a 1 2 k =
      2 ^ D * (B.columnValue 2 l (a * Real.pi / (2 * N)) / 2 ^ 10) := by
  simp only [gradientMode_one (by decide : (2 : ℕ) ≠ 1)]
  exact sum_stageData_mul_stageMode_two hB N a l

/-- **The flow row of the radial rows with `gradientMode`** (triple `0`, `c ≠ 2`): `2^D` times
`-(4 s / 2^11) gradRadialRow 0 l β`, for a field with `FieldRows` and a scale `s ≠ 0`, every
node `β = a π/(2N)` and every column. -/
theorem sum_stageData_mul_gradientMode_zero {M : ℕ} {B : CandidateCoefficients M 150}
    {D w d : ℕ} {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (hs : B.scale ≠ 0) {c : ℕ}
    (hc : c ≠ 2) (N a : ℕ) (l : Fin 150) :
    ∑ k ∈ range (2 * M), (signedSlot w l (stageData w M rad sw c k) : ℝ) *
        gradientMode N M a 0 c k =
      2 ^ D * (-(4 * B.scale / 2 ^ 11) * B.gradRadialRow 0 l (a * Real.pi / (2 * N))) := by
  simp only [gradientMode_zero hc]
  exact sum_stageData_mul_flow hB hs hc N a l

/-- **The flow row of the swirl rows with `gradientMode`** (triple `0`, `c = 2`): `2^D` times
`-(4 s / 2^11) gradRadialRow 2 l β`, for a field with `FieldRows` and a scale `s ≠ 0`, every
node `β = a π/(2N)` and every column. -/
theorem sum_stageData_mul_gradientMode_zero_two {M : ℕ} {B : CandidateCoefficients M 150}
    {D w d : ℕ} {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (hs : B.scale ≠ 0)
    (N a : ℕ) (l : Fin 150) :
    ∑ k ∈ range M, (signedSlot w l (stageData w M rad sw 2 k) : ℝ) *
        gradientMode N M a 0 2 k =
      2 ^ D * (-(4 * B.scale / 2 ^ 11) * B.gradRadialRow 2 l (a * Real.pi / (2 * N))) := by
  rw [← sum_stageData_mul_swirlFlow hB hs N a l]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [gradientMode_zero_two (mem_range.mp hk)]

/-- **The slope row with `gradientMode`** (triple `1`, `c = 1`, on the radial data rows):
`2^D` times `-(μ_l s / 2^18) gradRadialRow 1 l β`, for a field with `FieldRows` and a scale
`s ≠ 0`, every node `β = a π/(2N)` and every column. -/
theorem sum_stageData_mul_gradientMode_one_one {M : ℕ} {B : CandidateCoefficients M 150}
    {D w d : ℕ} {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (hs : B.scale ≠ 0) {c : ℕ}
    (hc : c ≠ 2) (N a : ℕ) (l : Fin 150) :
    ∑ k ∈ range (2 * M), (signedSlot w l (stageData w M rad sw c k) : ℝ) *
        gradientMode N M a 1 1 k =
      2 ^ D * (-(angularEigenvalue l * B.scale / 2 ^ 18) *
        B.gradRadialRow 1 l (a * Real.pi / (2 * N))) := by
  simp only [gradientMode_one_one]
  exact sum_stageData_mul_slopeMode hB hs hc l _

/-! ### The rounded slots -/

/-- The bound `gradientWeight M` is not negative. -/
theorem gradientWeight_nonneg (M : ℕ) : 0 ≤ gradientWeight M := by
  unfold gradientWeight stageWeight
  positivity

/-- **One exact slot of a row with `gradientMode` from the rounded first stage.** For a field
with `FieldRows` on the grid `2^-D` in slots of width `w = r + 127`, `1 ≤ r ≤ D`, a numerator
bound `d` that meets the two fit conditions, `slopeWeightMax M ≤ (4M+10) 2^11`, a rule `N > 0`
with a sound literal, every node `a`, every row `(t, c)` and every column `l`, the exact slot
`(∑ₖ slot_l(data k) · gradientMode N M a t c k) / 2^D` is within
`gradientSlotError M D r d (gradientWeight M)` of the rounded slot `l` of `gradientStage` over
`2^(D-r)`. It is `abs_sub_gradientStage_slot_le` with the two facts of `GradientCoefs.lean`,
and with those of `GradientSlopeCoefs.lean` for the slope row `t ≠ 0`, `c = 1`. -/
theorem abs_sub_gradientStage_slot_le_gradientMode {M : ℕ} {B : CandidateCoefficients M 150}
    {D w r d : ℕ} {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (hr : 1 ≤ r)
    (hrw : r + 127 = w) (hrD : r ≤ D)
    (h₁ : 2 * (2 * M) * ((4 * M + 10) * 2 ^ 52) * d < 2 ^ w)
    (h₂ : 2 * M * ((4 * M + 10) * 2 ^ 52) * d < 2 ^ (r + 125))
    (hM : slopeWeightMax M ≤ (4 * M + 10) * 2 ^ 11) {N lit : ℕ} (hN : 0 < N)
    (hlit : WordsSound N lit) (a t c : ℕ) (l : Fin 150) :
    |(∑ k : Fin (stageCount M c),
          (signedSlot w l (stageData w M rad sw c k) : ℝ) * gradientMode N M a t c k) / 2 ^ D -
        (massRounded (gradientStage w r N M lit a rad sw t c) l : ℝ) / 2 ^ (D - r)| ≤
      gradientSlotError M D r d (gradientWeight M) := by
  by_cases hrow : t = 0 ∨ c ≠ 1
  · exact abs_sub_gradientStage_slot_le hB hr hrw hrD h₁ h₂ N lit a t c (gradientMode N M a t c)
      (gradientWeight_nonneg M) (fun _ hk ↦ abs_gradientCoef_sub_le hN hlit a hrow hk)
      (fun _ hk ↦ natAbs_gradientCoef_sub_le hN hlit a hrow hk) l
  · obtain ⟨ht, hc⟩ := not_or.mp hrow
    obtain rfl : c = 1 := not_not.mp hc
    exact abs_sub_gradientStage_slot_le hB hr hrw hrD h₁ h₂ N lit a t 1 (gradientMode N M a t 1)
      (gradientWeight_nonneg M) (fun _ hk ↦ abs_gradientCoef_sub_le_slope hN hlit a ht hk)
      (fun _ hk ↦ natAbs_gradientCoef_sub_le_slope a ht hM hk) l

/-- **One exact slot of a row of the trapezoid rule with `gradientMode`.** For a family of
fields with `M` radial modes and data rows `FieldRows`, under the hypotheses of
`abs_sub_gradientStage_slot_le_gradientMode` on the rounding and on `M`, every rule `N > 0`
with a sound literal of the rule `2N`, every row `a`, every row `(t, c)` of the programs, every
field `j` and every column `l`: the exact slot at the node `2a` of the rule `2N` is within
`gradientSlotError M D r d (gradientWeight M)` of the rounded slot of `gradientRowStage` over
`2^(D-r)`. `gradientRowStage` is `gradientStage` at that node, by definition. -/
theorem abs_sub_gradientRowStage_slot_le_gradientMode {M n : ℕ}
    {F : Fin n → CandidateCoefficients M 150} {D w r d : ℕ} {rad sw : ℕ → ℕ → ℕ}
    (hF : ∀ j, FieldRows (F j) D w d (rad j) (sw j)) (hr : 1 ≤ r) (hrw : r + 127 = w)
    (hrD : r ≤ D) (h₁ : 2 * (2 * M) * ((4 * M + 10) * 2 ^ 52) * d < 2 ^ w)
    (h₂ : 2 * M * ((4 * M + 10) * 2 ^ 52) * d < 2 ^ (r + 125))
    (hM : slopeWeightMax M ≤ (4 * M + 10) * 2 ^ 11) {N lit : ℕ} (hN : 0 < N)
    (hlit : WordsSound (2 * N) lit) (a t c : ℕ) (j : Fin n) (l : Fin 150) :
    |(∑ k : Fin (stageCount M c),
          (signedSlot w l (stageData w M (rad j) (sw j) c k) : ℝ) *
            gradientMode (2 * N) M (2 * a) t c k) / 2 ^ D -
        (massRounded (gradientRowStage w r N M lit rad sw t j c a) l : ℝ) / 2 ^ (D - r)| ≤
      gradientSlotError M D r d (gradientWeight M) :=
  abs_sub_gradientStage_slot_le_gradientMode (hF j) hr hrw hrD h₁ h₂ hM
    (Nat.mul_pos (by norm_num) hN) hlit (2 * a) t c l

end NavierStokes.Nonuniqueness.Exact.OddFields
