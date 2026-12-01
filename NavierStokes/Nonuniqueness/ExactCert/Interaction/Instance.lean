/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Interaction.KernelChecks
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Fields
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Instance

/-!
# The interaction program of the November fields is a valid program on their coefficients

## Motivation

Level 8's theorem about a `LaurentKernel` asks that the program is valid (its numbers fit their
slots) and that its data are the coefficients of the fields. Does `kernel` meet these
hypotheses for the 18 even inverse fields of the November data?

## The idea

Validity has three parts. The conditions on the Gram and pairing stages and on the Laurent
coefficient rows mention only widths and literals that `kernel` shares with level 8's
`evenKernel`, so they are level 8's theorems, field by field. The conditions on the data are
new: the data rows are `cat`, their slots are the wide rows of the fields, bounded by
`dataBound = 2^103`, and the first stage fits its slots of 186 bits because
`2 · 301 · 602 · 2^63 · 2^103 < 2^186`. After the first shift by 113 bits the second stage
sees numbers below `2^72`, which fit level 8's width of 160 bits.

## Main results

All for the November data (one example).

* `kernel_valid`, `kernel_validG`, `kernel_validP`: the program is valid, with the data bound
  `dataBound` and the coefficient bound `2^64`.
* `kernel_lamRows`: its coefficient rows are the rounded Laurent coefficients.
* `kernel_fieldData`: the data of the field `j` are the coefficients of
  `November.rawInverseEven j` on the grid `2^103`.

## Relations

`kernel_validG`, `kernel_validP`, `kernel_lamRows` and the coefficient rows are
`FiniteRank.EvenInteraction.evenKernel_validG`, `evenKernel_validP`, `evenKernel_lamRows` and
`evenKernel_lam_check` of level 8. The data are `fieldRows` of `Fields.lean` with
`signedSlot_cat`.

## What stays open

Nothing here. The rows of the program are checked in `Rows00.lean` to `Rows50.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Interaction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.Laurent
open NavierStokes.Nonuniqueness.FiniteRank.Laurent.LaurentKernel

/-- The data rows of the program are the rows `cat`. -/
theorem kernel_data {A m : ℕ} (hA : A < 3) (hm : m < kernel.nrows A) :
    kernel.data A m = cat A m := by
  interval_cases A
  · exact catLit0_check m hm
  · exact catLit1_check m hm
  · exact catLit2_check m hm

/-- The wide rows of the arrays fit their slots. -/
theorem wideRow_lt {A m : ℕ} (hA : A < 3) (hm : m < kernel.nrows A) {j : ℕ} (hj : j < 18) :
    wideRow j A m < 2 ^ (186 * 150) := by
  have hF := fieldRows ⟨j, hj⟩
  interval_cases A
  · exact hF.rad_lt m hm
  · exact hF.pol_lt m hm
  · exact hF.sw_lt m hm

/-- Every coefficient slot of a field has magnitude at most `dataBound`. -/
theorem natAbs_wideRow_le {A m : ℕ} (hA : A < 3) (hm : m < kernel.nrows A) {j : ℕ}
    (hj : j < 18) {l : ℕ} (hl : l < 150) :
    (signedSlot 186 l (wideRow j A m)).natAbs ≤ dataBound := by
  have hF := fieldRows ⟨j, hj⟩
  interval_cases A
  · exact hF.rad_le m hm l hl
  · exact hF.pol_le m hm l hl
  · exact hF.sw_le m hm l hl

/-- Slot `150 j + l` of a data row of the program is slot `l` of the wide row of the field
`j`. -/
theorem kernel_dataVal {A m : ℕ} (hA : A < 3) (hm : m < kernel.nrows A) {j l : ℕ}
    (hj : j < 18) (hl : l < 150) :
    kernel.dataVal A m (150 * j + l) = signedSlot 186 l (wideRow j A m) := by
  unfold dataVal
  rw [kernel_data hA hm]
  exact signedSlot_cat (fun j' hj' ↦ wideRow_lt hA hm hj') hj hl

-- The conditions of validity have powers of two with exponents above 256, the default limit up
-- to which a power is evaluated. All of them are below 1024.
set_option exponentiation.threshold 1024 in
/-- **The program is valid**, with the data bound `dataBound = 2^103` and the coefficient bound
`2^64`. The conditions on the coefficient rows are level 8's. -/
theorem kernel_valid : kernel.Valid dataBound (2 ^ 64) where
  hw₁ := by decide
  hW := by decide
  hr₁ := by decide
  hr₂ := by decide
  data_lt := fun A hA m hm ↦ by
    rw [kernel_data hA hm,
      show kernel.w₁ * (kernel.F * kernel.L) = 186 * (18 * 150) from rfl]
    exact cat_lt (fun j hj ↦ wideRow_lt hA hm hj)
  data_bound := fun A hA m hm k hk ↦ by
    have hk' : k = 150 * (k / 150) + k % 150 := (Nat.div_add_mod k 150).symm
    rw [hk', kernel_dataVal hA hm (by change k < 18 * 150 at hk; omega)
      (Nat.mod_lt k (by norm_num))]
    exact natAbs_wideRow_le hA hm (by change k < 18 * 150 at hk; omega)
      (Nat.mod_lt k (by norm_num))
  stage_fit := by
    change 2 * (300 + 1) * betaOffset true 300 * 2 ^ 103 < 2 ^ 186
    rw [betaOffset_true]
    norm_num
  lam_lt := EvenInteraction.evenKernel_valid.lam_lt
  lam_bound := EvenInteraction.evenKernel_valid.lam_bound
  row_fit := by
    change 2 * 150 * (2 ^ (186 - 1 - 113) + 1) * 2 ^ 64 < 2 ^ 160
    norm_num

/-- The program satisfies the conditions of its packed Gram products; they are level 8's,
because the widths of these stages are those of `evenKernel`. -/
theorem kernel_validG : kernel.ValidG :=
  let h := EvenInteraction.evenKernel_validG
  ⟨h.hW, h.hWp, h.hqG, h.hcG, h.hcGp⟩

-- The moment row has `344 · 2417` bits, and comparing the two statements of `moment_lt`
-- evaluates that power of two once.
set_option exponentiation.threshold 1000000 in
/-- The program satisfies the conditions of its moment pairings with the moment bound `2^100`;
they are level 8's, because the moment row and the widths are those of `evenKernel`. -/
theorem kernel_validP : kernel.ValidP (2 ^ 100) :=
  let h := EvenInteraction.evenKernel_validP
  ⟨h.hWp, h.hcG, h.moment_lt, h.moment_bound, h.window_fit, h.applied_offset, h.gram_fit, h.hcd⟩

/-- The coefficient rows of the program are the rounded Laurent coefficients, as for level 8's
program. -/
theorem kernel_lamRows : kernel.LamRows 56 :=
  EvenInteraction.evenKernel_lamRows

/-- **The data of the field `j` are the coefficients of the November field `Φ_j`**, on the grid
`2^103`. -/
theorem kernel_fieldData (j : Fin 18) :
    kernel.FieldData (November.rawInverseEven j) j 103 := by
  have hF := fieldRows j
  refine ⟨fun ⟨m, hm⟩ ⟨l, hl⟩ ↦ ?_, fun ⟨m, hm⟩ ⟨l, hl⟩ ↦ ?_, fun ⟨m, hm⟩ ⟨l, hl⟩ ↦ ?_⟩
  · refine (hF.rad_eq ⟨m, hm⟩ ⟨l, hl⟩).trans ?_
    congr 2
    exact (kernel_dataVal (A := 0) (by norm_num) hm j.isLt hl).symm
  · refine (hF.pol_eq ⟨m, hm⟩ ⟨l, hl⟩).trans ?_
    congr 2
    exact (kernel_dataVal (A := 1) (by norm_num) hm j.isLt hl).symm
  · refine (hF.sw_eq ⟨m, hm⟩ ⟨l, hl⟩).trans ?_
    congr 2
    exact (kernel_dataVal (A := 2) (by norm_num) hm j.isLt hl).symm

end NavierStokes.Nonuniqueness.Exact.Interaction
