/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowSpec
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.FirstStages
public import CAS.Numerics.TrigTable
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A rounded first stage of the row program: its entries and their distance to the exact sum

## Motivation

The row program of the operator family of (4.77) of arXiv:2509.25116v3 (p. 43) starts with the
first stages `opStage w n rows α r coef data`: the combination of the packed data rows with the
biased mode coefficients of a mesh node, rounded once. Which integers are the slots of a first
stage, and how far is a slot, on its grid, from the exact sum of the data against the modes?

## The idea

With data rows below `2^(w n)` and sums that fit their slots, SymLean's packed combination has
at the slot `k` the integer `S_k = ∑_m (coef_m - α) D_{m k}` (`stageSum`), with `D_{m k}` the
signed slot `k` of the row `m`; an integer factor `s` multiplies every slot, and the rounding
turns `s S_k` into `(s S_k + 2^(r-1)) / 2^r` (`stageEntry`), within half a unit of
`s S_k / 2^r`. If the data are on the grid `2^-g` and each mode value `φ_m` is within
`ω_m 2⁻⁶²` of `(coef_m - α) / 2^62`, then `S_k / 2^(g+62)` is within `(∑_m |D_{m k} / 2^g| ω_m)
2⁻⁶²` of `∑_m (D_{m k} / 2^g) φ_m` (`abs_sum_range_mul_sub_stage_le`). So on the grid
`2^-e`, `e = g + 62 - r`, the entry is within that bound times `|s|` plus `2^-(e+1)` of `s`
times the exact sum. Data that are only near the grid (within `δ` of `D / 2^g`) add
`|s| · rows · δ · B` for modes bounded by `B`.

## Main results

* `stageSum`, `stageEntry` (all widths, all rows): the integer sum and the rounded entry of a
  slot.
* `zRound_mul_zOfBiased_eq_zPack`, `opStage_eq_zPack` (all widths `w ≥ r + 1`, all data rows
  below `2^(w n)`, all coefficients, sums that fit): a first stage, with an integer factor or
  without, is the packed row of the entries.
* `abs_stageSum_le` (all weights): the size of a sum from a weighted sum of the data and a
  bound of the coefficients, the form of a kernel check of weighted sums.
* `cast_stageSum`, `abs_stageEntry_sub_le` (all `r ≥ 1`): the sum as a real number, and the
  rounding error `1/2`.
* `abs_div_sub_le_of_abs_sub_div_le` (all real numbers): a rounded quotient on a coarser grid.
* `abs_stageEntry_div_sub_le`, `abs_stageEntry_one_div_sub_le` (all slots, all factors, all
  grids with `r + e = g + 62`, `r ≥ 1`, all modes with the bound of a coefficient function):
  the distance of an entry over `2^e` to the exact sum over `range rows`.
* `abs_stageEntry_div_sub_sum_fin_le`, `abs_stageEntry_div_sub_sum_fin_le_of_near` (the same
  scope, coefficients over `Fin rows` that are the slots over `2^g`, or within `δ` of them):
  the distance to a sum over `Fin rows` of real coefficients times a family of functions at
  `β`.

## Relations

`opStage` (`Exact/InverseResidual/OperatorRowPrograms.lean`); `cast_slotBias`
(`Exact/InverseResidual/OperatorRowSpec.lean`); `zOfBiased_eq_zPack`
(`Exact/Transport/RowSpec.lean`); SymLean's `packedRowCombination_lt`,
`signedSlot_packedRowCombination`, `zRound_zPack`, `zPack_smul`, `zPack_congr`,
`abs_roundShift_sub_le`; `abs_sum_range_mul_sub_stage_le`
(`Exact/InverseResidual/FirstStages.lean`). Level 8 states the rounding error for `zShift`
(`Ball.abs_zShift_sub_le`, `Ball/QGram/QRowsSound.lean`); `abs_stageEntry_sub_le` is the same
bound for the quotient that `zRound_zPack` produces, from the same SymLean lemma. The first
stages of an `OperatorKernel` are in `Exact/InverseResidual/OperatorStageSound.lean`.

## What stays open

The fits are hypotheses: a kernel check of weighted sums of the data rows and the bounds of
the coefficient functions give them through `abs_stageSum_le`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (zOfBiased zOfBiased_eq_zPack)

/-! ### The entries of a first stage -/

/-- The sum of a first stage at the slot `k`, before the rounding: the `rows` data rows at the
slot `k` against the coefficients `coef` less the bias `α`. -/
def stageSum (w rows α : ℕ) (coef data : ℕ → ℕ) (k : ℕ) : ℤ :=
  ∑ m ∈ range rows, ((coef m : ℤ) - α) * signedSlot w k (data m)

/-- The entry `k` of a first stage with the integer factor `s`, rounded from `2^r` to `1`. -/
def stageEntry (s : ℤ) (w rows α r : ℕ) (coef data : ℕ → ℕ) (k : ℕ) : ℤ :=
  (s * stageSum w rows α coef data k + 2 ^ (r - 1)) / 2 ^ r

/-- **A rounded multiple of a packed combination is the packed row of its entries.** For data
rows below `2^(w n)`, sums that fit a slot of width `w` and multiples that fit it with the
rounding offset, and `r + 1 ≤ w`: `s` times the signed combination, rounded by `r`, is the
packed row of the entries `(s S_k + 2^(r-1)) / 2^r`. -/
theorem zRound_mul_zOfBiased_eq_zPack {w n rows α r : ℕ} {coef data : ℕ → ℕ} (s : ℤ)
    (hr : r + 1 ≤ w) (hdata : ∀ m < rows, data m < 2 ^ (w * n))
    (hfit : ∀ k < n, |stageSum w rows α coef data k| < 2 ^ (w - 1))
    (hfits : ∀ k < n, |s * stageSum w rows α coef data k| + 2 ^ (r - 1) < 2 ^ (w - 1)) :
    zRound w n r (s * zOfBiased w n (packedRowCombination w n rows α coef data)) =
      zPack w n (stageEntry s w rows α r coef data) := by
  have hw : 0 < w := by omega
  have hb : ((slotBias w : ℕ) : ℤ) = 2 ^ (w - 1) := cast_slotBias hw
  have h2 : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hF : ∀ k < n,
      FitsSlot w (∑ m ∈ range rows, ((coef m : ℤ) - α) * signedSlot w k (data m)) :=
    fun k hk ↦ by
      have h := abs_lt.mp (hfit k hk)
      unfold stageSum at h
      rw [FitsSlot, hb, h2]
      constructor <;> linarith [h.1, h.2]
  have hI : ∀ k < n, -2 ^ (w - 1) ≤ s * stageSum w rows α coef data k ∧
      s * stageSum w rows α coef data k + 2 ^ (r - 1) < 2 ^ (w - 1) := fun k hk ↦ by
    have h := hfits k hk
    have h1 := neg_abs_le (s * stageSum w rows α coef data k)
    have h3 := le_abs_self (s * stageSum w rows α coef data k)
    have h4 : (0 : ℤ) ≤ 2 ^ (r - 1) := by positivity
    constructor <;> linarith
  have e1 : zOfBiased w n (packedRowCombination w n rows α coef data) =
      zPack w n (stageSum w rows α coef data) := by
    rw [zOfBiased_eq_zPack hw (packedRowCombination_lt hdata hF)]
    exact zPack_congr fun k hk ↦ signedSlot_packedRowCombination hdata hF hk
  rw [e1, zPack_smul]
  exact zRound_zPack hr hI

/-- **A first stage is the packed row of its entries.** For data rows below `2^(w n)`, sums
that fit a slot of width `w` with the rounding offset, and `r + 1 ≤ w`. -/
theorem opStage_eq_zPack {w n rows α r : ℕ} {coef data : ℕ → ℕ} (hr : r + 1 ≤ w)
    (hdata : ∀ m < rows, data m < 2 ^ (w * n))
    (hfit : ∀ k < n, |stageSum w rows α coef data k| + 2 ^ (r - 1) < 2 ^ (w - 1)) :
    opStage w n rows α r coef data = zPack w n (stageEntry 1 w rows α r coef data) := by
  have h := zRound_mul_zOfBiased_eq_zPack (α := α) (coef := coef) 1 hr hdata
    (fun k hk ↦ by
      have h0 := hfit k hk
      have h4 : (0 : ℤ) ≤ 2 ^ (r - 1) := by positivity
      linarith)
    (fun k hk ↦ by
      rw [one_mul]
      exact hfit k hk)
  rw [one_mul] at h
  exact h

/-- **The size of the sum of a first stage from a weighted sum of the data.** If
`|coef m - α| ≤ ω_m X` for the rows `m` and the weighted sum `∑_m ω_m |D_{m k}|` of the data at
the slot `k` is at most `C`, then `|S_k| ≤ X C`. -/
theorem abs_stageSum_le {w rows α : ℕ} {coef data : ℕ → ℕ} {k : ℕ} {ω : ℕ → ℕ} {X C : ℕ}
    (hcoef : ∀ m < rows, |(coef m : ℤ) - α| ≤ (ω m : ℤ) * X)
    (hsum : ∑ m ∈ range rows, (ω m : ℤ) * |signedSlot w k (data m)| ≤ C) :
    |stageSum w rows α coef data k| ≤ (X : ℤ) * C := by
  unfold stageSum
  calc |∑ m ∈ range rows, ((coef m : ℤ) - α) * signedSlot w k (data m)|
      ≤ ∑ m ∈ range rows, |((coef m : ℤ) - α) * signedSlot w k (data m)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ range rows, (X : ℤ) * ((ω m : ℤ) * |signedSlot w k (data m)|) :=
        sum_le_sum fun m hm ↦ by
          rw [abs_mul, ← mul_assoc, mul_comm (X : ℤ)]
          exact mul_le_mul_of_nonneg_right (hcoef m (mem_range.mp hm)) (abs_nonneg _)
    _ = (X : ℤ) * ∑ m ∈ range rows, (ω m : ℤ) * |signedSlot w k (data m)| := by rw [mul_sum]
    _ ≤ (X : ℤ) * C := mul_le_mul_of_nonneg_left hsum (Int.natCast_nonneg X)

/-! ### The rounding -/

/-- The sum of a first stage as a real number. -/
theorem cast_stageSum (w rows α : ℕ) (coef data : ℕ → ℕ) (k : ℕ) :
    (stageSum w rows α coef data k : ℝ) =
      ∑ m ∈ range rows, (signedSlot w k (data m) : ℝ) * ((coef m : ℝ) - α) := by
  unfold stageSum
  push_cast
  exact sum_congr rfl fun m _ ↦ mul_comm _ _

/-- **An entry of a first stage is within half a unit of the quotient**, for every shift
`r ≥ 1`, every factor and every slot. -/
theorem abs_stageEntry_sub_le {r : ℕ} (hr : 1 ≤ r) (s : ℤ) (w rows α : ℕ) (coef data : ℕ → ℕ)
    (k : ℕ) :
    |(stageEntry s w rows α r coef data k : ℝ) -
        ((s * stageSum w rows α coef data k : ℤ) : ℝ) / 2 ^ r| ≤ 1 / 2 := by
  have e : stageEntry s w rows α r coef data k =
      roundShift r (s * stageSum w rows α coef data k) := by
    unfold stageEntry roundShift
    push_cast
    rfl
  rw [e]
  exact abs_roundShift_sub_le r hr _

/-- **A rounded quotient on a coarser grid.** If `X` is within `b` of `S / (P Q)` and `E` is
within `1/2` of `S / P`, then `E / Q` is within `b + 1 / (2 Q)` of `X`, for `Q > 0`. -/
theorem abs_div_sub_le_of_abs_sub_div_le {E S X P Q b : ℝ} (hQ : 0 < Q)
    (h1 : |X - S / (P * Q)| ≤ b) (h2 : |E - S / P| ≤ 1 / 2) :
    |E / Q - X| ≤ b + 1 / (2 * Q) := by
  have e : E / Q - X = (E - S / P) / Q - (X - S / (P * Q)) := by
    rw [sub_div, div_div]
    ring
  have h3 : |(E - S / P) / Q| ≤ 1 / (2 * Q) := by
    rw [abs_div, abs_of_pos hQ]
    calc |E - S / P| / Q ≤ 1 / 2 / Q := div_le_div_of_nonneg_right h2 hQ.le
      _ = 1 / (2 * Q) := by rw [div_div]
  have a1 := abs_le.mp h1
  have a3 := abs_le.mp h3
  rw [e, abs_le]
  constructor <;> linarith [a1.1, a1.2, a3.1, a3.2]

/-! ### The distance of an entry to the exact sum -/

/-- **An entry of a first stage against the exact sum.** For data on the grid `2^-g`, modes
`φ_m` within `ω_m 2⁻⁶²` of `(coef_m - α) / 2^62`, a shift `r ≥ 1` and the grid `2^-e` with
`r + e = g + 62`: the entry `k` over `2^e` is within
`|s| (∑_m |D_{m k} / 2^g| ω_m) 2⁻⁶² + 2^-(e+1)` of `s ∑_m (D_{m k} / 2^g) φ_m`, with `D_{m k}`
the signed slot `k` of the data row `m`. -/
theorem abs_stageEntry_div_sub_le {w rows α r g e : ℕ} {coef data : ℕ → ℕ} (s : ℤ) (k : ℕ)
    (hr : 1 ≤ r) (he : r + e = g + 62) {φ ω : ℕ → ℝ}
    (hφ : ∀ m < rows, |φ m - ((coef m : ℝ) - α) / 2 ^ 62| ≤ ω m / 2 ^ 62) :
    |(stageEntry s w rows α r coef data k : ℝ) / 2 ^ e -
        s * ∑ m ∈ range rows, (signedSlot w k (data m) : ℝ) / 2 ^ g * φ m| ≤
      |(s : ℝ)| *
          ((∑ m ∈ range rows, |(signedSlot w k (data m) : ℝ) / 2 ^ g| * ω m) / 2 ^ 62) +
        1 / 2 ^ (e + 1) := by
  have h0 := abs_sum_range_mul_sub_stage_le rows g (fun m ↦ signedSlot w k (data m)) hφ
  rw [← cast_stageSum w rows α coef data k, ← he, pow_add (2 : ℝ) r e] at h0
  have h1 : |(s : ℝ) * ∑ m ∈ range rows, (signedSlot w k (data m) : ℝ) / 2 ^ g * φ m -
      ((s * stageSum w rows α coef data k : ℤ) : ℝ) / (2 ^ r * 2 ^ e)| ≤
      |(s : ℝ)| *
        ((∑ m ∈ range rows, |(signedSlot w k (data m) : ℝ) / 2 ^ g| * ω m) / 2 ^ 62) := by
    rw [Int.cast_mul, mul_div_assoc, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
  have h2 := abs_stageEntry_sub_le hr s w rows α coef data k
  have h := abs_div_sub_le_of_abs_sub_div_le (by positivity) h1 h2
  rw [pow_succ' (2 : ℝ) e]
  exact h

/-- **An entry of a first stage without a factor against the exact sum**: the statement of
`abs_stageEntry_div_sub_le` for `s = 1`. -/
theorem abs_stageEntry_one_div_sub_le {w rows α r g e : ℕ} {coef data : ℕ → ℕ} (k : ℕ)
    (hr : 1 ≤ r) (he : r + e = g + 62) {φ ω : ℕ → ℝ}
    (hφ : ∀ m < rows, |φ m - ((coef m : ℝ) - α) / 2 ^ 62| ≤ ω m / 2 ^ 62) :
    |(stageEntry 1 w rows α r coef data k : ℝ) / 2 ^ e -
        ∑ m ∈ range rows, (signedSlot w k (data m) : ℝ) / 2 ^ g * φ m| ≤
      (∑ m ∈ range rows, |(signedSlot w k (data m) : ℝ) / 2 ^ g| * ω m) / 2 ^ 62 +
        1 / 2 ^ (e + 1) := by
  have h := abs_stageEntry_div_sub_le (w := w) (data := data) 1 k hr he hφ
  rw [Int.cast_one, one_mul, abs_one, one_mul] at h
  exact h

/-- **An entry of a first stage against a sum over `Fin rows`, for exact data.** If the real
coefficients `c_m` are the signed slots `k` of the data rows over `2^g` and `κ_m(β)` is within
`ω_m 2⁻⁶²` of `(coef_m - α) / 2^62`, then the entry `k` over `2^e`, `r + e = g + 62`, is within
`|s| (∑_m |D_{m k} / 2^g| ω_m) 2⁻⁶² + 2^-(e+1)` of `s ∑_m c_m κ_m(β)`. -/
theorem abs_stageEntry_div_sub_sum_fin_le {w rows α r g e : ℕ} {coef data : ℕ → ℕ} (s : ℤ)
    (k : ℕ) (hr : 1 ≤ r) (he : r + e = g + 62) (c : Fin rows → ℝ)
    (hc : ∀ m : Fin rows, c m = (signedSlot w k (data m) : ℝ) / 2 ^ g) (κ : ℕ → ℝ → ℝ) (β : ℝ)
    {ω : ℕ → ℝ} (hκ : ∀ m < rows, |κ m β - ((coef m : ℝ) - α) / 2 ^ 62| ≤ ω m / 2 ^ 62) :
    |(stageEntry s w rows α r coef data k : ℝ) / 2 ^ e - s * ∑ m : Fin rows, c m * κ m β| ≤
      |(s : ℝ)| *
          ((∑ m ∈ range rows, |(signedSlot w k (data m) : ℝ) / 2 ^ g| * ω m) / 2 ^ 62) +
        1 / 2 ^ (e + 1) := by
  have e' : ∑ m : Fin rows, c m * κ m β =
      ∑ m ∈ range rows, (signedSlot w k (data m) : ℝ) / 2 ^ g * κ m β := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun m ↦ (signedSlot w k (data m) : ℝ) / 2 ^ g * κ m β) rows]
    exact sum_congr rfl fun m _ ↦ by rw [hc m]
  rw [e']
  exact abs_stageEntry_div_sub_le s k hr he (φ := fun m ↦ κ m β) hκ

/-- **An entry of a first stage against a sum over `Fin rows`, for data near the grid.** If
the real coefficients `c_m` are within `δ` of the signed slots `k` of the data rows over `2^g`,
`κ_m(β)` is within `ω_m 2⁻⁶²` of `(coef_m - α) / 2^62` and `|κ_m(β)| ≤ B`, then the entry `k`
over `2^e`, `r + e = g + 62`, is within
`|s| (∑_m |D_{m k} / 2^g| ω_m) 2⁻⁶² + 2^-(e+1) + |s| · rows · δ B` of `s ∑_m c_m κ_m(β)`. -/
theorem abs_stageEntry_div_sub_sum_fin_le_of_near {w rows α r g e : ℕ} {coef data : ℕ → ℕ}
    (s : ℤ) (k : ℕ) (hr : 1 ≤ r) (he : r + e = g + 62) (c : Fin rows → ℝ) {δ : ℝ}
    (hc : ∀ m : Fin rows, |c m - (signedSlot w k (data m) : ℝ) / 2 ^ g| ≤ δ) (κ : ℕ → ℝ → ℝ)
    (β : ℝ) {ω : ℕ → ℝ}
    (hκ : ∀ m < rows, |κ m β - ((coef m : ℝ) - α) / 2 ^ 62| ≤ ω m / 2 ^ 62) {B : ℝ}
    (hB : ∀ m < rows, |κ m β| ≤ B) :
    |(stageEntry s w rows α r coef data k : ℝ) / 2 ^ e - s * ∑ m : Fin rows, c m * κ m β| ≤
      |(s : ℝ)| *
          ((∑ m ∈ range rows, |(signedSlot w k (data m) : ℝ) / 2 ^ g| * ω m) / 2 ^ 62) +
        1 / 2 ^ (e + 1) + |(s : ℝ)| * (rows * (δ * B)) := by
  have h : |(stageEntry s w rows α r coef data k : ℝ) / 2 ^ e -
      s * ∑ m : Fin rows, (signedSlot w k (data m) : ℝ) / 2 ^ g * κ m β| ≤
      |(s : ℝ)| *
          ((∑ m ∈ range rows, |(signedSlot w k (data m) : ℝ) / 2 ^ g| * ω m) / 2 ^ 62) +
        1 / 2 ^ (e + 1) :=
    abs_stageEntry_div_sub_sum_fin_le s k hr he
      (fun m : Fin rows ↦ (signedSlot w k (data m) : ℝ) / 2 ^ g) (fun _ ↦ rfl) κ β hκ
  have hd : |∑ m : Fin rows, c m * κ m β -
      ∑ m : Fin rows, (signedSlot w k (data m) : ℝ) / 2 ^ g * κ m β| ≤ rows * (δ * B) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m : Fin rows, |c m * κ m β - (signedSlot w k (data m) : ℝ) / 2 ^ g * κ m β|
        ≤ ∑ _m : Fin rows, δ * B := sum_le_sum fun m _ ↦ by
          rw [← sub_mul, abs_mul]
          exact mul_le_mul (hc m) (hB m m.isLt) (abs_nonneg _) ((abs_nonneg _).trans (hc m))
      _ = rows * (δ * B) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs : |(s : ℝ) * ∑ m : Fin rows, c m * κ m β -
      s * ∑ m : Fin rows, (signedSlot w k (data m) : ℝ) / 2 ^ g * κ m β| ≤
      |(s : ℝ)| * (rows * (δ * B)) := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  have a1 := abs_le.mp h
  have a2 := abs_le.mp hs
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end NavierStokes.Nonuniqueness.Exact.InverseResidual
