/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.FirstRowsCheck
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PolarRowChecks

/-!
# The rounded polar numbers of column 0 against the stencil of the radial numbers

## Motivation

The polar rows of column 0 of the stored odd layout are `firstPolarRoundRowOf` of the radial
rows: the stencil `(m+1) x_(m+1) - 3 x_m - m x_(m-1)` of the radial integers, divided by four
and rounded. How far is the number of a polar row from the stencil of the numbers of the
radial rows?

## The idea

Rounding to the nearest integer moves a quarter of an integer by at most one half. The result
fits its slot when the stencil is below `2^224` in absolute value, so the signed value of the
stored row is the rounded quotient itself. On the grid `2^-120` one half is `2^-121`. For rows
whose signed values are at most `D` the stencil is at most `(2m + 4) D`.

## Main results

* `firstSigned`, `firstPolarStencil`, `firstPolarRoundRowOf_eq` (scope: all rows): the integer
  stencil that `firstPolarRoundRowOf` rounds.
* `natAbs_four_mul_signedSlot_firstPolarRound_sub_le` (all rows with a stencil below `2^224`):
  four times the signed value of the rounded row is within `2` of the stencil.
* `abs_firstData_firstPolarRound_sub_le` (the same rows): the number of the rounded row is
  within `2^-121` of the stencil over `4 · 2^120`.
* `natAbs_firstPolarStencil_le` (all rows that fit, `FirstRows`): the stencil is at most
  `(2m + 4) D`.
* `abs_firstData_eigenB0_sub_le` (one example, the November eigenfunction): each of the 301
  stored polar numbers of column 0 is within `2^-121` of the stencil of the stored radial
  numbers.

## Relations

`firstPolarRoundRowOf` is that of `EigenResidual.EigenDataRows`, `firstData` and `FirstRows`
those of `EigenResidual.FirstScalars`. The example uses the kernel equations
`eigenB0_eq_firstPolarRound` (`EigenResidual.PolarRowChecks`) and `eigenA0_firstRows`
(`EigenResidual.FirstRowsCheck`). The result is the rounding half of the hypothesis `hdata` of
`abs_eigenExactVars_firstPolar_sub_le`.

## What stays open

That the stencil of the radial coefficients of column 0 of `Eigenpair.CandidateCoefficients`
over four is its overwritten polar coefficient is proved in `EigenResidual.FirstPolarData`,
which puts it together with the bound of this module. The distance of the radial coefficients
of the stored eigenpair from the radial rows is
`abs_rawEigenfunction_radial_zero_sub_firstData_le` (`EigenResidual.EigenArrays`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics

/-- The signed value of the row `i` of `M` rows of one slot as `firstPolarRoundRowOf` reads it:
the row without the bias for `i < M`, and `0` for `i ≥ M`. -/
def firstSigned (M : ℕ) (row : ℕ → ℕ) (i : ℕ) : ℤ :=
  ((cond (Nat.blt i M) (row i) (slotBias 224) : ℕ) : ℤ) - slotBias 224

/-- The integer stencil of the polar number `m` of column 0:
`(m+1) x_(m+1) - 3 x_m - m x_(m-1)` with `x = firstSigned M row`. -/
def firstPolarStencil (M : ℕ) (row : ℕ → ℕ) (m : ℕ) : ℤ :=
  (m + 1) * firstSigned M row (m + 1) - 3 * firstSigned M row m -
    m * firstSigned M row (m - 1)

/-- `firstPolarRoundRowOf` is the stencil plus two, divided by four, with the bias, for all
rows. -/
theorem firstPolarRoundRowOf_eq (M : ℕ) (row : ℕ → ℕ) (m : ℕ) :
    firstPolarRoundRowOf M row m =
      Int.toNat ((firstPolarStencil M row m + 2) / 4 + slotBias 224) :=
  rfl

/-- For `i < M` and a row below `2^224`, `firstSigned` is the signed value of the slot. -/
theorem firstSigned_of_lt {M : ℕ} {row : ℕ → ℕ} {i : ℕ} (hi : i < M)
    (hrow : row i < 2 ^ 224) : firstSigned M row i = signedSlot 224 0 (row i) := by
  rw [firstSigned, signedSlot, slot_of_lt hrow, ite_eq_left rfl, Nat.blt_eq.mpr hi,
    Bool.cond_true]

/-- For `i ≥ M`, `firstSigned` is zero. -/
theorem firstSigned_of_ge {M : ℕ} (row : ℕ → ℕ) {i : ℕ} (hi : M ≤ i) :
    firstSigned M row i = 0 := by
  have hb : Nat.blt i M = false :=
    Bool.eq_false_iff.mpr fun h ↦ by have := Nat.blt_eq.mp h; omega
  rw [firstSigned, hb, Bool.cond_false, sub_self]

/-- The bias of a slot of width 224 is half of `2^224`, and it is at least `8`. -/
private theorem slotBias_224 : 2 ^ 224 = 2 * slotBias 224 ∧ 8 ≤ slotBias 224 := by
  rw [slotBias_eq]
  norm_num

/-- **Four times the rounded polar number is within `2` of the stencil.** For all rows whose
stencil at `m` is below `2^224` in absolute value, the signed value `s` of the row
`firstPolarRoundRowOf M row m` satisfies `|4 s - N| ≤ 2`, with `N` the stencil. -/
theorem natAbs_four_mul_signedSlot_firstPolarRound_sub_le {M : ℕ} {row : ℕ → ℕ} {m : ℕ}
    (h : (firstPolarStencil M row m).natAbs < 2 ^ 224) :
    (4 * signedSlot 224 0 (firstPolarRoundRowOf M row m) -
      firstPolarStencil M row m).natAbs ≤ 2 := by
  obtain ⟨hP, h8⟩ := slotBias_224
  rw [firstPolarRoundRowOf_eq]
  generalize firstPolarStencil M row m = N at h ⊢
  have hlt : Int.toNat ((N + 2) / 4 + slotBias 224) < 2 ^ 224 := by omega
  rw [signedSlot, slot_of_lt hlt, ite_eq_left rfl]
  omega

/-- **The number of a rounded polar row is within `2^-121` of the stencil over `4 · 2^120`**,
for all rows whose stencil at `m` is below `2^224` in absolute value. -/
theorem abs_firstData_firstPolarRound_sub_le {M : ℕ} {row : ℕ → ℕ} {m : ℕ}
    (h : (firstPolarStencil M row m).natAbs < 2 ^ 224) :
    |firstData (firstPolarRoundRowOf M row) m -
        (firstPolarStencil M row m : ℝ) / 4 / 2 ^ 120| ≤ 1 / 2 ^ 121 := by
  have h₁ := natAbs_four_mul_signedSlot_firstPolarRound_sub_le h
  have h₂ : |(4 * (signedSlot 224 0 (firstPolarRoundRowOf M row m) : ℝ) -
      (firstPolarStencil M row m : ℝ))| ≤ 2 := by
    have h₃ : |4 * signedSlot 224 0 (firstPolarRoundRowOf M row m) -
        firstPolarStencil M row m| ≤ 2 := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h₁
    exact_mod_cast h₃
  have e : firstData (firstPolarRoundRowOf M row) m -
      (firstPolarStencil M row m : ℝ) / 4 / 2 ^ 120 =
        (4 * (signedSlot 224 0 (firstPolarRoundRowOf M row m) : ℝ) -
          (firstPolarStencil M row m : ℝ)) / (4 * 2 ^ 120) := by
    rw [firstData]
    ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * 2 ^ 120)]
  calc |4 * (signedSlot 224 0 (firstPolarRoundRowOf M row m) : ℝ) -
        (firstPolarStencil M row m : ℝ)| / (4 * 2 ^ 120) ≤ 2 / (4 * 2 ^ 120) :=
        div_le_div_of_nonneg_right h₂ (by positivity)
    _ = 1 / 2 ^ 121 := by norm_num

/-- **The size of the stencil.** For `M` rows that fit (`FirstRows`), the stencil at `m` is at
most `(2m + 4) D` in absolute value. -/
theorem natAbs_firstPolarStencil_le {M M' D : ℕ} {row : ℕ → ℕ} (hrows : FirstRows M M' row D)
    (m : ℕ) : (firstPolarStencil M row m).natAbs ≤ (2 * m + 4) * D := by
  have hx : ∀ i, (firstSigned M row i).natAbs ≤ D := fun i ↦ by
    by_cases hi : i < M
    · rw [firstSigned_of_lt hi (hrows.lt i hi)]
      exact hrows.natAbs_le i hi
    · rw [firstSigned_of_ge row (not_lt.mp hi)]
      exact Nat.zero_le D
  have h₁ := hx (m + 1)
  have h₂ := hx m
  have h₃ := hx (m - 1)
  rw [firstPolarStencil]
  generalize firstSigned M row (m + 1) = a at h₁ ⊢
  generalize firstSigned M row m = b at h₂ ⊢
  generalize firstSigned M row (m - 1) = c at h₃ ⊢
  have ha : -(D : ℤ) ≤ a ∧ a ≤ D := by omega
  have hb : -(D : ℤ) ≤ b ∧ b ≤ D := by omega
  have hc : -(D : ℤ) ≤ c ∧ c ≤ D := by omega
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have e₁ := mul_le_mul_of_nonneg_left ha.2 (by linarith : (0 : ℤ) ≤ (m : ℤ) + 1)
  have e₂ := mul_le_mul_of_nonneg_left ha.1 (by linarith : (0 : ℤ) ≤ (m : ℤ) + 1)
  have e₃ := mul_le_mul_of_nonneg_left hc.2 hm
  have e₄ := mul_le_mul_of_nonneg_left hc.1 hm
  have key : -(((2 * m + 4) * D : ℕ) : ℤ) ≤ (↑m + 1) * a - 3 * b - ↑m * c ∧
      (↑m + 1) * a - 3 * b - ↑m * c ≤ (((2 * m + 4) * D : ℕ) : ℤ) := by
    push_cast
    constructor <;> linarith [hb.1, hb.2]
  generalize (↑m + 1) * a - 3 * b - ↑m * c = z at key ⊢
  generalize (2 * m + 4) * D = K at key ⊢
  omega

/-- **The stored polar numbers of column 0 of the November eigenfunction against the stencil
of the stored radial numbers**: for `m < 301`, the number of the row `eigenB0 m` is within
`2^-121` of the stencil of the rows `eigenA0` over `4 · 2^120`. -/
theorem abs_firstData_eigenB0_sub_le {m : ℕ} (hm : m < 301) :
    |firstData eigenB0 m - (firstPolarStencil 300 eigenA0 m : ℝ) / 4 / 2 ^ 120| ≤
      1 / 2 ^ 121 := by
  have hN : (firstPolarStencil 300 eigenA0 m).natAbs < 2 ^ 224 :=
    (natAbs_firstPolarStencil_le eigenA0_firstRows m).trans_lt (by
      calc (2 * m + 4) * 2 ^ 128 ≤ (2 * 300 + 4) * 2 ^ 128 :=
            Nat.mul_le_mul_right _ (by omega)
        _ < 2 ^ 224 := by norm_num)
  have e : firstData eigenB0 m = firstData (firstPolarRoundRowOf 300 eigenA0) m := by
    rw [firstData, firstData, eigenB0_eq_firstPolarRound ⟨m, hm⟩]
  rw [e]
  exact abs_firstData_firstPolarRound_sub_le hN

end NavierStokes.Nonuniqueness.Exact.EigenResidual
