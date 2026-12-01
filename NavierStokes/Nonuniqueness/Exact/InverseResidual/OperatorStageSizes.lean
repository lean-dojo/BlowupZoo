/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorStageEntries
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The sizes of the exact first stages of the fields from the weighted sums of their data

## Motivation

The leaf lemmas of the row program of the operator family of (4.77) of arXiv:2509.25116v3
(p. 43) ask, next to the distance of a rounded first stage to the exact one, for the size of
the exact first stage: of one column, and summed over the columns. How large is an exact first
stage of a field whose coefficients are the slots of the data rows over their grid?

## The idea

An exact first stage is `∑_m c_m κ_m(β)` with `c_m = D_m / 2^g`. If the mode `κ_m` is at most
`ω_m` in absolute value, the stage is at most `∑_m |D_m / 2^g| ω_m`: the weighted sum of the
column that already bounds the distance of the rounded stage, without its factor `2⁻⁶²`. Summed
over the columns of a field this is `slotWeightSum` over `2^g`.

## Main results

* `abs_sum_fin_mul_le_of_slots` (all data rows, all families with a bound of their modes at
  `β`): the size of a first stage of exact data.
* `sum_fin_weighted_eq`, `sum_abs_le_of_weighted` (all data rows, all slot maps, all weights):
  the weighted sums of the columns add up to `slotWeightSum` over `2^g`, and so do bounds of the
  entries of a row by them.
* `OperatorKernel.DataNear.abs_radRow_le`, `abs_polRow_le`, `abs_swRow_le`, `abs_prRow_le`,
  `abs_tabRow_le` (scope: all records with their data, all fields `j < K.F`, all columns, all
  families with a bound of their modes): the sizes of `fieldRow (B j) 0`,
  `4 μ_l fieldRow (B j) 1`, `fieldRow (B j) 2`, of the sum of the stored pressure and of the sum
  of the table.

## Relations

`slotWeightSum`, `sum_fin_weighted_div_eq` and the sizes of the modes
(`Exact/InverseResidual/OperatorStageEntries.lean`); `OperatorKernel.DataNear`
(`Exact/InverseResidual/OperatorDataNear.lean`); `mul_sum_mul_eq_sum_mul_mul`
(`Exact/InverseResidual/FirstStages.lean`). The sizes are the hypotheses `hξ` of the entries
of the scalar vectors and `hHs` of the leaves (`Exact/InverseResidual/OperatorLeafNear.lean`,
`OperatorLeafSums.lean`).

## What stays open

Nothing here. The three stages of the profile are in `OperatorProfileSizes.lean`: its rows are
only near their grid, so their sizes have one more term, by the step that
`abs_stageEntry_div_sub_sum_fin_le_of_near` (`Exact/InverseResidual/StageSound.lean`) makes for
the distances.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics Finset
open NavierStokes.SpectralProfile (CandidateCoefficients evenAngularEigenvalue)
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients)
open NavierStokes.Nonuniqueness.EvenResidual (fieldRow)

/-! ### A first stage of exact data, and the sum over the columns -/

/-- **The size of a first stage of exact data.** If the real coefficients `c_m` are the signed
slots `k` of the data rows over `2^g` and `|κ_m(β)| ≤ ω_m` for the rows, then
`|∑_m c_m κ_m(β)| ≤ ∑_m |D_{m k} / 2^g| ω_m`. -/
theorem abs_sum_fin_mul_le_of_slots {w rows g : ℕ} {data : ℕ → ℕ} (k : ℕ) (c : Fin rows → ℝ)
    (hc : ∀ m : Fin rows, c m = (signedSlot w k (data m) : ℝ) / 2 ^ g) (κ : ℕ → ℝ → ℝ) (β : ℝ)
    {ω : ℕ → ℝ} (hb : ∀ m < rows, |κ m β| ≤ ω m) :
    |∑ m : Fin rows, c m * κ m β| ≤
      ∑ m ∈ range rows, |(signedSlot w k (data m) : ℝ) / 2 ^ g| * ω m := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun m ↦ |(signedSlot w k (data m) : ℝ) / 2 ^ g| * ω m) rows]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ ↦ ?_)
  rw [abs_mul, hc m]
  exact mul_le_mul_of_nonneg_left (hb m m.isLt) (abs_nonneg _)

/-- **The weighted sums of the columns add up to the weighted sum of the block**, without the
factor `2⁻⁶²` of `sum_fin_weighted_div_eq`: the sum over `l < L` of `∑_m |D_{m, idx l} / 2^g| ω_m`
is `slotWeightSum` over `2^g`. -/
theorem sum_fin_weighted_eq (w rows g L : ℕ) (idx : ℕ → ℕ) (data : ℕ → ℕ) (ω : ℕ → ℝ) :
    ∑ l : Fin L, ∑ m ∈ range rows, |(signedSlot w (idx l) (data m) : ℝ) / 2 ^ g| * ω m =
      slotWeightSum w rows L idx data ω / 2 ^ g := by
  have h := sum_fin_weighted_div_eq w rows g L idx data ω
  rw [← sum_div, pow_add (2 : ℝ) g 62, ← div_div,
    div_left_inj₀ (by positivity : (2 : ℝ) ^ 62 ≠ 0)] at h
  exact h

/-- **Bounds of the entries of a row by the weighted sums of the columns, summed.** If
`|H l| ≤ ∑_m |D_{m, idx l} / 2^g| ω_m` for every `l < L`, then `∑_l |H l|` is at most
`slotWeightSum` over `2^g`. -/
theorem sum_abs_le_of_weighted {w rows g L : ℕ} {idx : ℕ → ℕ} {data : ℕ → ℕ} {ω : ℕ → ℝ}
    {H : Fin L → ℝ}
    (h : ∀ l : Fin L, |H l| ≤
      ∑ m ∈ range rows, |(signedSlot w (idx l) (data m) : ℝ) / 2 ^ g| * ω m) :
    ∑ l : Fin L, |H l| ≤ slotWeightSum w rows L idx data ω / 2 ^ g := by
  rw [← sum_fin_weighted_eq w rows g L idx data ω]
  exact sum_le_sum fun l _ ↦ h l

namespace OperatorKernel.DataNear

variable {K : OperatorKernel} {D Dt G : ℕ} {δ : ℝ} {B : ℕ → DecayingCoefficients K.M K.L}
  {p : ℕ → ℕ → ℕ → ℝ} {c : ℕ → Fin 3 → Fin (K.M + 1) → Fin K.L → ℝ}
  {A : CandidateCoefficients K.N₁ K.K}

/-! ### The five exact stages of a field -/

/-- **The size of the radial first stage of a field**: at most the weighted sum of the radial
slots of the column, for a family with `|κ_m(β)| ≤ ω_m`. -/
theorem abs_radRow_le (h : K.DataNear D Dt G δ B p c A) {j : ℕ} (hj : j < K.F) (l : Fin K.L)
    (κ : ℕ → ℝ → ℝ) (β : ℝ) {ω : ℕ → ℝ} (hb : ∀ m < K.M, |κ m β| ≤ ω m) :
    |fieldRow (B j) 0 κ l β| ≤
      ∑ m ∈ range K.M, |(signedSlot K.w (K.L * j + l) (K.rad m) : ℝ) / 2 ^ D| * ω m := by
  change |∑ m : Fin K.M, (B j).radial m l * κ m β| ≤ _
  exact abs_sum_fin_mul_le_of_slots (w := K.w) (g := D) (data := K.rad) (K.L * j + l)
    (fun m ↦ (B j).radial m l) (fun m ↦ h.rad_eq j hj m l) κ β hb

/-- **The size of the polar first stage of a field** times `4 μ_l`: at most the weighted sum of
the slots of the polar numerators of the column. -/
theorem abs_polRow_le (h : K.DataNear D Dt G δ B p c A) {j : ℕ} (hj : j < K.F) (l : Fin K.L)
    (κ : ℕ → ℝ → ℝ) (β : ℝ) {ω : ℕ → ℝ} (hb : ∀ m < K.M + 1, |κ m β| ≤ ω m) :
    |4 * evenAngularEigenvalue l * fieldRow (B j) 1 κ l β| ≤
      ∑ m ∈ range (K.M + 1), |(signedSlot K.w (K.L * j + l) (K.pol m) : ℝ) / 2 ^ D| * ω m := by
  change |4 * evenAngularEigenvalue l *
    ∑ m : Fin (K.M + 1), (B j).overwrittenPolar m l * κ m β| ≤ _
  rw [mul_sum_mul_eq_sum_mul_mul (univ : Finset (Fin (K.M + 1))) (4 * evenAngularEigenvalue l)
    (fun m ↦ (B j).overwrittenPolar m l) fun m ↦ κ m β]
  exact abs_sum_fin_mul_le_of_slots (w := K.w) (g := D) (data := K.pol) (K.L * j + l)
    (fun m ↦ 4 * evenAngularEigenvalue l * (B j).overwrittenPolar m l)
    (fun m ↦ h.pol_eq j hj m l) κ β hb

/-- **The size of the swirl first stage of a field**: at most the weighted sum of the swirl
slots of the column. -/
theorem abs_swRow_le (h : K.DataNear D Dt G δ B p c A) {j : ℕ} (hj : j < K.F) (l : Fin K.L)
    (κ : ℕ → ℝ → ℝ) (β : ℝ) {ω : ℕ → ℝ} (hb : ∀ m < K.M, |κ m β| ≤ ω m) :
    |fieldRow (B j) 2 κ l β| ≤
      ∑ m ∈ range K.M, |(signedSlot K.w (K.L * j + l) (K.sw m) : ℝ) / 2 ^ D| * ω m := by
  change |∑ m : Fin K.M, (B j).swirl m l * κ m β| ≤ _
  exact abs_sum_fin_mul_le_of_slots (w := K.w) (g := D) (data := K.sw) (K.L * j + l)
    (fun m ↦ (B j).swirl m l) (fun m ↦ h.sw_eq j hj m l) κ β hb

/-- **The size of the first stage of the stored pressure of a field**: at most the weighted sum
of the pressure slots of the column. -/
theorem abs_prRow_le (h : K.DataNear D Dt G δ B p c A) {j : ℕ} (hj : j < K.F) (l : Fin K.L)
    (κ : ℕ → ℝ → ℝ) (β : ℝ) {ω : ℕ → ℝ} (hb : ∀ m < K.M, |κ m β| ≤ ω m) :
    |∑ m : Fin K.M, p j m l * κ m β| ≤
      ∑ m ∈ range K.M, |(signedSlot K.w (K.L * j + l) (K.pr m) : ℝ) / 2 ^ D| * ω m :=
  abs_sum_fin_mul_le_of_slots (w := K.w) (g := D) (data := K.pr) (K.L * j + l)
    (fun m : Fin K.M ↦ p j m l) (fun m ↦ by
      rw [h.pr_eq j hj m m.isLt l l.isLt, mul_div_cancel_left₀ _ (by positivity)]) κ β hb

/-- **The size of the first stage of a component of the table of a field**: at most the
weighted sum of the slots of the table of the column, for weights that bound `cos (2mβ)`
(the weight `1` by `Real.abs_cos_le_one`). -/
theorem abs_tabRow_le (h : K.DataNear D Dt G δ B p c A) {j : ℕ} (hj : j < K.F) (k : Fin 3)
    (l : Fin K.L) (β : ℝ) {ω : ℕ → ℝ}
    (hb : ∀ m < K.M + 1, |Real.cos (2 * (m : ℝ) * β)| ≤ ω m) :
    |∑ m : Fin (K.M + 1), c j k m l * Real.cos (2 * m * β)| ≤
      ∑ m ∈ range (K.M + 1),
        |(signedSlot K.wt (K.L * j + l) (K.tab k m) : ℝ) / 2 ^ Dt| * ω m :=
  abs_sum_fin_mul_le_of_slots (w := K.wt) (g := Dt) (data := K.tab k) (K.L * j + l)
    (fun m ↦ c j k m l) (fun m ↦ h.tab_eq j hj k m l) (fun m β ↦ Real.cos (2 * (m : ℝ) * β)) β
    hb

end OperatorKernel.DataNear

end NavierStokes.Nonuniqueness.Exact.InverseResidual
