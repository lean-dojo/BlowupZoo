/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PolarRowChecks

/-!
# The rounded polar rows of the columns `l ≥ 1` against the stencil of the radial rows

## Motivation

The polar rows of the columns `l ≥ 1` of the stored odd layout are `oddPolarRoundRowOf` of the
radial rows. In slot `l` they hold the stencil `(2m+3) x_(m+1) - 6 x_m - (2m+1) x_(m-1)` of the
radial integers, divided by `4 μ_l` with `μ_l = (2l+1)(2l+2)` and rounded. How far is the number
of a polar slot from the stencil of the numbers of the radial slots?

## The idea

Rounding to the nearest integer moves a quotient by at most one half. A packed row is read slot
by slot only if every slot fits, and a rounded quotient fits its slot when the stencil is below
`2^224` in absolute value. Then the signed value of slot `l` is the rounded quotient itself, and
slot `0` holds the bias. On the grid `2^-120` one half is `2^-121`. For rows whose signed values
are at most `D` the stencil is at most `(4m + 10) D`, so the stencils of packed data rows, whose
values are at most `2^125`, are far below `2^224`.

## Main results

* `laterSigned`, `laterSignedBelow`, `laterPolarStencil`, `laterPolarEntry`,
  `oddPolarRoundRowOf_eq` (scope: all rows): the integer stencil that `oddPolarRoundRowOf`
  rounds and the slot that it stores.
* `natAbs_laterPolarStencil_le` (all rows whose signed slot `l` is at most `D`): the stencil is
  at most `(4m + 10) D`. `natAbs_laterPolarStencil_lt_of_packedData` (all packed data rows with
  `(4M + 10) 2^125 < 2^224`): it is below `2^224`.
* `oddPolarRoundRowOf_lt`, `slot_oddPolarRoundRowOf`, `signedSlot_zero_oddPolarRoundRowOf` (all
  rows whose stencils at the row `m` are below `2^224` in all `L` slots): the rounded row fits
  its `L` slots, its slot `l` is `laterPolarEntry`, and its signed slot `0` is zero.
* `abs_mul_signedSlot_oddPolarRound_sub_le` (the same rows, `1 ≤ l < L`): `4 μ_l` times the
  signed slot `l` is within `2 μ_l` of the stencil.
* `abs_signedSlot_oddPolarRound_div_sub_le` (the same rows, `1 ≤ l < L`): the number of slot
  `l` is within `2^-121` of the stencil over `4 μ_l · 2^120`.
* `abs_signedSlot_eigenPol_div_sub_le` (one example, the November eigenfunction, from the
  hypothesis that the stored radial rows are packed data): the same bound for the 301 stored
  rows `eigenPol` against the stored rows `eigenRad`.

## Relations

`oddPolarRoundRowOf` is that of `EigenResidual.EigenDataRows`, and `PackedData` that of
`Residual.DataRows`. The slots of a packed row are read with SymLean's
`CAS.Numerics.slot_packed_eq` and `packSlots_lt`. The example uses the kernel equation
`eigenPol_eq_oddPolarRound` (`EigenResidual.PolarRowChecks`). This module is the twin of
`EigenResidual.FirstPolarRound`, which treats column 0. `EigenResidual.LaterPolarData` puts
the bound together with the polar overwrite of `Eigenpair.CandidateCoefficients`.

## What stays open

That the stored radial rows `eigenRad` are packed data is a hypothesis of the last theorem. It
is a kernel check of the rows, `packedData_eigenRad` in `EigenResidual.EigenArrays`. That the
exact stencil of the radial coefficients over `4 μ_l` is the overwritten polar coefficient is
proved in `EigenResidual.LaterPolarData`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.Residual

/-! ### The integer stencil -/

/-- The signed value of slot `l` of the row `i` of `M` rows as `oddPolarRoundRowOf` reads it:
the slot without the bias for `i < M`, and `0` for `i ≥ M`. -/
def laterSigned (M : ℕ) (row : ℕ → ℕ) (i l : ℕ) : ℤ :=
  ((cond (Nat.blt i M) (slot 224 l (row i)) (slotBias 224) : ℕ) : ℤ) - slotBias 224

/-- The signed value of slot `l` of the row before the row `m`, as `oddPolarRoundRowOf` reads
it: `laterSigned M row (m - 1) l` for `m ≥ 1`, and `0` for `m = 0`, where there is no such
row. -/
def laterSignedBelow (M : ℕ) (row : ℕ → ℕ) (m l : ℕ) : ℤ :=
  cond (Nat.beq m 0) (0 : ℤ) (laterSigned M row (m - 1) l)

/-- The integer stencil of the polar slot `l` of the row `m`:
`(2m+3) x_(m+1) - 6 x_m - (2m+1) x_(m-1)` with `x_i = laterSigned M row i l`, and without the
last term for `m = 0`. -/
def laterPolarStencil (M : ℕ) (row : ℕ → ℕ) (m l : ℕ) : ℤ :=
  (2 * m + 3) * laterSigned M row (m + 1) l - 6 * laterSigned M row m l -
    (2 * m + 1) * laterSignedBelow M row m l

/-- The biased slot `l` of the rounded polar row `m`: the bias for `l = 0`, and for `l ≥ 1` the
stencil plus `2 μ_l`, divided by `4 μ_l`, plus the bias, where `μ_l = (2l+1)(2l+2)`. -/
def laterPolarEntry (M : ℕ) (row : ℕ → ℕ) (m l : ℕ) : ℕ :=
  cond (Nat.beq l 0) (slotBias 224)
    (Int.toNat ((laterPolarStencil M row m l + 2 * ((2 * (l : ℤ) + 1) * (2 * (l : ℤ) + 2))) /
      (4 * ((2 * (l : ℤ) + 1) * (2 * (l : ℤ) + 2))) + slotBias 224))

/-- `oddPolarRoundRowOf` packs the `L` slots `laterPolarEntry`, for all rows. -/
theorem oddPolarRoundRowOf_eq (L M : ℕ) (row : ℕ → ℕ) (m : ℕ) :
    oddPolarRoundRowOf L M row m = packSlots 224 L (laterPolarEntry M row m) :=
  rfl

/-- For `i < M`, `laterSigned` is the signed value of the slot, for all rows. -/
theorem laterSigned_of_lt {M : ℕ} (row : ℕ → ℕ) {i : ℕ} (hi : i < M) (l : ℕ) :
    laterSigned M row i l = signedSlot 224 l (row i) := by
  rw [laterSigned, signedSlot, Nat.blt_eq.mpr hi, Bool.cond_true]

/-- For `i ≥ M`, `laterSigned` is zero, for all rows. -/
theorem laterSigned_of_ge {M : ℕ} (row : ℕ → ℕ) {i : ℕ} (hi : M ≤ i) (l : ℕ) :
    laterSigned M row i l = 0 := by
  have hb : Nat.blt i M = false :=
    Bool.eq_false_iff.mpr fun h ↦ by have := Nat.blt_eq.mp h; omega
  rw [laterSigned, hb, Bool.cond_false, sub_self]

/-- `laterSignedBelow` is zero for `m = 0` and the signed value of the row `m - 1` for
`m ≥ 1`, for all rows. -/
theorem laterSignedBelow_eq (M : ℕ) (row : ℕ → ℕ) (m l : ℕ) :
    laterSignedBelow M row m l = if m = 0 then 0 else laterSigned M row (m - 1) l := by
  rw [laterSignedBelow]
  cases h : Nat.beq m 0
  · rw [Bool.cond_false, ite_eq_right (Nat.ne_of_beq_eq_false h)]
  · rw [Bool.cond_true, ite_eq_left (Nat.eq_of_beq_eq_true h)]

/-! ### The size of the stencil -/

/-- **The size of the stencil.** For `M` rows whose signed slot `l` is at most `D` in absolute
value, the stencil at `(m, l)` is at most `(4m + 10) D` in absolute value. -/
theorem natAbs_laterPolarStencil_le {M D : ℕ} {row : ℕ → ℕ} {l : ℕ}
    (hrow : ∀ i < M, (signedSlot 224 l (row i)).natAbs ≤ D) (m : ℕ) :
    (laterPolarStencil M row m l).natAbs ≤ (4 * m + 10) * D := by
  have hx : ∀ i, (laterSigned M row i l).natAbs ≤ D := fun i ↦ by
    by_cases hi : i < M
    · rw [laterSigned_of_lt row hi]
      exact hrow i hi
    · rw [laterSigned_of_ge row (not_lt.mp hi)]
      exact Nat.zero_le D
  have h₃ : (laterSignedBelow M row m l).natAbs ≤ D := by
    rw [laterSignedBelow_eq]
    by_cases hm0 : m = 0
    · rw [ite_eq_left hm0]
      exact Nat.zero_le D
    · rw [ite_eq_right hm0]
      exact hx (m - 1)
  have h₁ := hx (m + 1)
  have h₂ := hx m
  rw [laterPolarStencil]
  generalize laterSigned M row (m + 1) l = a at h₁ ⊢
  generalize laterSigned M row m l = b at h₂ ⊢
  generalize laterSignedBelow M row m l = c at h₃ ⊢
  have ha : -(D : ℤ) ≤ a ∧ a ≤ D := by omega
  have hb : -(D : ℤ) ≤ b ∧ b ≤ D := by omega
  have hc : -(D : ℤ) ≤ c ∧ c ≤ D := by omega
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have e₁ := mul_le_mul_of_nonneg_left ha.2 (by linarith : (0 : ℤ) ≤ 2 * (m : ℤ) + 3)
  have e₂ := mul_le_mul_of_nonneg_left ha.1 (by linarith : (0 : ℤ) ≤ 2 * (m : ℤ) + 3)
  have e₃ := mul_le_mul_of_nonneg_left hc.2 (by linarith : (0 : ℤ) ≤ 2 * (m : ℤ) + 1)
  have e₄ := mul_le_mul_of_nonneg_left hc.1 (by linarith : (0 : ℤ) ≤ 2 * (m : ℤ) + 1)
  have key : -(((4 * m + 10) * D : ℕ) : ℤ) ≤
        (2 * (m : ℤ) + 3) * a - 6 * b - (2 * (m : ℤ) + 1) * c ∧
      (2 * (m : ℤ) + 3) * a - 6 * b - (2 * (m : ℤ) + 1) * c ≤
        (((4 * m + 10) * D : ℕ) : ℤ) := by
    push_cast
    constructor <;> linarith [hb.1, hb.2]
  generalize (2 * (m : ℤ) + 3) * a - 6 * b - (2 * (m : ℤ) + 1) * c = z at key ⊢
  generalize (4 * m + 10) * D = K at key ⊢
  omega

/-- **The stencils of packed data rows are below `2^224`.** For packed radial rows
(`PackedData`: signed slots at most `2^125`) with `(4M + 10) 2^125 < 2^224`, the stencil at
every row `m ≤ M` and every slot `k < L` is below `2^224` in absolute value. -/
theorem natAbs_laterPolarStencil_lt_of_packedData {L M : ℕ} {row : ℕ → ℕ}
    (hrow : PackedData L M row) (hM : (4 * M + 10) * 2 ^ 125 < 2 ^ 224) {m : ℕ}
    (hm : m < M + 1) {k : ℕ} (hk : k < L) :
    (laterPolarStencil M row m k).natAbs < 2 ^ 224 :=
  (natAbs_laterPolarStencil_le (fun i hi ↦ hrow.2 i hi k hk) m).trans_lt
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hM)

/-! ### Rounding a quotient -/

/-- Rounding to the nearest multiple: for `μ > 0`, `4 μ` times the quotient of `N + 2 μ` by
`4 μ` is within `2 μ` of `N`. -/
private theorem abs_mul_ediv_sub_le {N μ : ℤ} (hμ : 0 < μ) :
    |4 * μ * ((N + 2 * μ) / (4 * μ)) - N| ≤ 2 * μ := by
  have h₁ := Int.mul_ediv_self_le (x := N + 2 * μ) (k := 4 * μ) (by omega)
  have h₂ := Int.lt_mul_ediv_self_add (x := N + 2 * μ) (k := 4 * μ) (by omega)
  rw [abs_le]
  constructor <;> linarith

/-- For `μ > 0` and `|N| < 2^224`, the quotient of `N + 2 μ` by `4 μ` lies in
`[-2^223, 2^223)`, so with the bias `2^223` it fits a slot of 224 bits. -/
private theorem ediv_mem_of_natAbs_lt {N μ : ℤ} (hμ : 0 < μ) (hN : N.natAbs < 2 ^ 224) :
    -(2 ^ 223 : ℤ) ≤ (N + 2 * μ) / (4 * μ) ∧ (N + 2 * μ) / (4 * μ) < 2 ^ 223 :=
  ⟨Int.le_ediv_of_mul_le (by omega) (by omega), Int.ediv_lt_of_lt_mul (by omega) (by omega)⟩

/-- From `|4 μ s - N| ≤ 2 μ` with `μ > 0`: the number `s / 2^120` is within `2^-121` of
`N / (4 μ) / 2^120`. -/
private theorem abs_div_sub_quot_div_le {μ s N : ℝ} (hμ : 0 < μ)
    (h : |4 * μ * s - N| ≤ 2 * μ) :
    |s / 2 ^ 120 - N / (4 * μ) / 2 ^ 120| ≤ 1 / 2 ^ 121 := by
  have hy : N / (4 * μ) * (4 * μ) = N := div_mul_cancel₀ N (by positivity)
  generalize N / (4 * μ) = y at hy ⊢
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  have e₁ : μ * (4 * (s - y)) ≤ μ * 2 := by linarith
  have e₂ : μ * (-2) ≤ μ * (4 * (s - y)) := by linarith
  have e₃ : |s - y| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [le_of_mul_le_mul_left e₂ hμ],
      by linarith [le_of_mul_le_mul_left e₁ hμ]⟩
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120)]
  calc |s - y| / 2 ^ 120 ≤ 1 / 2 / 2 ^ 120 := div_le_div_of_nonneg_right e₃ (by positivity)
    _ = 1 / 2 ^ 121 := by norm_num

/-! ### The slots of a rounded row -/

/-- A slot of the rounded polar row is below `2^224` when its stencil is below `2^224` in
absolute value, for all rows. -/
theorem laterPolarEntry_lt {M : ℕ} {row : ℕ → ℕ} {m l : ℕ}
    (h : (laterPolarStencil M row m l).natAbs < 2 ^ 224) :
    laterPolarEntry M row m l < 2 ^ 224 := by
  have hb : slotBias 224 = 2 ^ 223 := slotBias_succ 223
  rw [laterPolarEntry]
  cases Nat.beq l 0
  · have hq := ediv_mem_of_natAbs_lt
      (by positivity : (0 : ℤ) < (2 * (l : ℤ) + 1) * (2 * (l : ℤ) + 2)) h
    rw [Bool.cond_false]
    generalize (laterPolarStencil M row m l + 2 * ((2 * (l : ℤ) + 1) * (2 * (l : ℤ) + 2))) /
      (4 * ((2 * (l : ℤ) + 1) * (2 * (l : ℤ) + 2))) = q at hq ⊢
    omega
  · rw [Bool.cond_true]
    exact slotBias_lt 224

/-- **The rounded polar row fits its slots.** For all rows whose stencils at the row `m` are
below `2^224` in absolute value in all `L` slots: `oddPolarRoundRowOf L M row m < 2^(224 L)`. -/
theorem oddPolarRoundRowOf_lt {L M : ℕ} {row : ℕ → ℕ} {m : ℕ}
    (h : ∀ k < L, (laterPolarStencil M row m k).natAbs < 2 ^ 224) :
    oddPolarRoundRowOf L M row m < 2 ^ (224 * L) := by
  rw [oddPolarRoundRowOf_eq]
  exact packSlots_lt fun k hk ↦ laterPolarEntry_lt (h k hk)

/-- **The slots of the rounded polar row.** For all rows whose stencils at the row `m` are
below `2^224` in absolute value in all `L` slots, slot `l < L` of
`oddPolarRoundRowOf L M row m` is `laterPolarEntry M row m l`. -/
theorem slot_oddPolarRoundRowOf {L M : ℕ} {row : ℕ → ℕ} {m : ℕ}
    (h : ∀ k < L, (laterPolarStencil M row m k).natAbs < 2 ^ 224) {l : ℕ} (hl : l < L) :
    slot 224 l (oddPolarRoundRowOf L M row m) = laterPolarEntry M row m l := by
  have hf : ∀ k < L, laterPolarEntry M row m k < 2 ^ 224 := fun k hk ↦
    laterPolarEntry_lt (h k hk)
  rw [oddPolarRoundRowOf_eq, slot_packed_eq hf, ite_eq_left hl]

/-- **Slot `0` of the rounded polar row is the biased zero.** For all rows whose stencils at
the row `m` are below `2^224` in absolute value in all `L` slots, and `L > 0`, the signed slot
`0` of `oddPolarRoundRowOf L M row m` is `0`. -/
theorem signedSlot_zero_oddPolarRoundRowOf {L M : ℕ} {row : ℕ → ℕ} {m : ℕ}
    (h : ∀ k < L, (laterPolarStencil M row m k).natAbs < 2 ^ 224) (hL : 0 < L) :
    signedSlot 224 0 (oddPolarRoundRowOf L M row m) = 0 := by
  rw [signedSlot, slot_oddPolarRoundRowOf h hL, laterPolarEntry, Nat.beq_refl, Bool.cond_true,
    sub_self]

/-- **`4 μ_l` times the rounded polar number is within `2 μ_l` of the stencil.** For all rows
whose stencils at the row `m` are below `2^224` in absolute value in all `L` slots, and
`1 ≤ l < L`: the signed value `s` of slot `l` of `oddPolarRoundRowOf L M row m` satisfies
`|4 μ_l s - N| ≤ 2 μ_l`, with `N` the stencil at `(m, l)` and `μ_l = (2l+1)(2l+2)`. -/
theorem abs_mul_signedSlot_oddPolarRound_sub_le {L M : ℕ} {row : ℕ → ℕ} {m : ℕ}
    (h : ∀ k < L, (laterPolarStencil M row m k).natAbs < 2 ^ 224) {l : ℕ} (hl : l < L)
    (hl0 : l ≠ 0) :
    |4 * ((2 * (l : ℤ) + 1) * (2 * (l : ℤ) + 2)) *
        signedSlot 224 l (oddPolarRoundRowOf L M row m) - laterPolarStencil M row m l| ≤
      2 * ((2 * (l : ℤ) + 1) * (2 * (l : ℤ) + 2)) := by
  have hb : slotBias 224 = 2 ^ 223 := slotBias_succ 223
  have hμ : (0 : ℤ) < (2 * (l : ℤ) + 1) * (2 * (l : ℤ) + 2) := by positivity
  have hq := ediv_mem_of_natAbs_lt hμ (h l hl)
  have hr := abs_mul_ediv_sub_le (N := laterPolarStencil M row m l) hμ
  have hbeq : Nat.beq l 0 = false :=
    Bool.eq_false_iff.mpr fun e ↦ hl0 (Nat.eq_of_beq_eq_true e)
  have hs : signedSlot 224 l (oddPolarRoundRowOf L M row m) =
      (laterPolarStencil M row m l + 2 * ((2 * (l : ℤ) + 1) * (2 * (l : ℤ) + 2))) /
        (4 * ((2 * (l : ℤ) + 1) * (2 * (l : ℤ) + 2))) := by
    rw [signedSlot, slot_oddPolarRoundRowOf h hl, laterPolarEntry, hbeq, Bool.cond_false]
    generalize (laterPolarStencil M row m l + 2 * ((2 * (l : ℤ) + 1) * (2 * (l : ℤ) + 2))) /
      (4 * ((2 * (l : ℤ) + 1) * (2 * (l : ℤ) + 2))) = q at hq ⊢
    omega
  rw [hs]
  exact hr

/-- **The number of a rounded polar slot is within `2^-121` of the stencil over
`4 μ_l · 2^120`.** For all rows whose stencils at the row `m` are below `2^224` in absolute
value in all `L` slots, and `1 ≤ l < L`, with `μ_l = (2l+1)(2l+2)`. -/
theorem abs_signedSlot_oddPolarRound_div_sub_le {L M : ℕ} {row : ℕ → ℕ} {m : ℕ}
    (h : ∀ k < L, (laterPolarStencil M row m k).natAbs < 2 ^ 224) {l : ℕ} (hl : l < L)
    (hl0 : l ≠ 0) :
    |(signedSlot 224 l (oddPolarRoundRowOf L M row m) : ℝ) / 2 ^ 120 -
        (laterPolarStencil M row m l : ℝ) / (4 * ((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 2))) /
          2 ^ 120| ≤ 1 / 2 ^ 121 := by
  have h₁ := abs_mul_signedSlot_oddPolarRound_sub_le h hl hl0
  generalize signedSlot 224 l (oddPolarRoundRowOf L M row m) = s at h₁ ⊢
  generalize laterPolarStencil M row m l = N at h₁ ⊢
  have h₂ : |4 * ((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 2)) * (s : ℝ) - (N : ℝ)| ≤
      2 * ((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 2)) := by
    exact_mod_cast h₁
  exact abs_div_sub_quot_div_le (by positivity) h₂

/-! ### The stored rows of the November eigenfunction -/

/-- **The stored polar rows of the columns `l ≥ 1` of the November eigenfunction against the
stencil of the stored radial rows.** If the 300 stored radial rows `eigenRad` are packed data,
then for `m < 301` and `1 ≤ l < 150` the number of slot `l` of the row `eigenPol m` is within
`2^-121` of the stencil of the rows `eigenRad` at `(m, l)` over `4 μ_l · 2^120`. -/
theorem abs_signedSlot_eigenPol_div_sub_le (hrad : PackedData 150 300 eigenRad) {m : ℕ}
    (hm : m < 301) {l : ℕ} (hl : l < 150) (hl0 : l ≠ 0) :
    |(signedSlot 224 l (eigenPol m) : ℝ) / 2 ^ 120 -
        (laterPolarStencil 300 eigenRad m l : ℝ) /
          (4 * ((2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 2))) / 2 ^ 120| ≤ 1 / 2 ^ 121 := by
  have e : eigenPol m = oddPolarRoundRowOf 150 300 eigenRad m :=
    eigenPol_eq_oddPolarRound ⟨m, hm⟩
  rw [e]
  exact abs_signedSlot_oddPolarRound_div_sub_le
    (fun k hk ↦ natAbs_laterPolarStencil_lt_of_packedData hrad (by norm_num) hm hk) hl hl0

end NavierStokes.Nonuniqueness.Exact.EigenResidual
