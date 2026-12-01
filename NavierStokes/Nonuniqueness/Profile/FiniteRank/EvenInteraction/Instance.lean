/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.KernelChecks
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.KernelLam00
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.KernelLam01
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.KernelLam10
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.KernelLam11
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.KernelLam20
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.KernelLam21
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.KernelLam30
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.KernelLam40
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.KernelLam50
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Fields
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.Assembly

/-!
# The bounds of the even interaction program

The checks of the literals make `evenKernel` a valid program (`evenKernel_valid`,
`evenKernel_validG`, `evenKernel_validP`) whose coefficient rows are the rounded Laurent
coefficients (`evenKernel_lamRows`), whose moment row is the packed moment row
(`evenMomentLit_check`) and whose data are the coefficients of the stored even fields
(`evenKernel_fieldData`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank.Laurent
open NavierStokes.Nonuniqueness.FiniteRank.Laurent.LaurentKernel

/-- The coefficient rows of the program are checked. -/
theorem evenKernel_lam_check {g l : ℕ} (hg : g < 6) (hl : l < 150) :
    evenKernel.lam g l = lamRowSpec g l ∧ lamBoundOk g l = true := by
  interval_cases g
  · rcases (show l < 75 ∨ (75 ≤ l ∧ l < 150) by omega) with h | h
    · exact evenLamLit0_check0 l (by omega) (by omega)
    · exact evenLamLit0_check1 l (by omega) (by omega)
  · rcases (show l < 75 ∨ (75 ≤ l ∧ l < 150) by omega) with h | h
    · exact evenLamLit1_check0 l (by omega) (by omega)
    · exact evenLamLit1_check1 l (by omega) (by omega)
  · rcases (show l < 75 ∨ (75 ≤ l ∧ l < 150) by omega) with h | h
    · exact evenLamLit2_check0 l (by omega) (by omega)
    · exact evenLamLit2_check1 l (by omega) (by omega)
  · exact evenLamLit3_check0 l (by omega) (by omega)
  · exact evenLamLit4_check0 l (by omega) (by omega)
  · exact evenLamLit5_check0 l (by omega) (by omega)

/-- The data rows of the program are the rows `evenCat`. -/
theorem evenKernel_data {A m : ℕ} (hA : A < 3) (hm : m < evenKernel.nrows A) :
    evenKernel.data A m = evenCat A m := by
  interval_cases A
  · exact evenCatLit0_check m hm
  · exact evenCatLit1_check m hm
  · exact evenCatLit2_check m hm

/-- The wide rows of the arrays fit their slots. -/
theorem wideRow_lt {A m : ℕ} (hA : A < 3) (hm : m < evenKernel.nrows A) {j : ℕ} (hj : j < 19) :
    wideRow j A m < 2 ^ (127 * 150) := by
  have hF := fieldRows ⟨j, hj⟩
  interval_cases A
  · exact hF.rad_lt m hm
  · exact hF.pol_lt m hm
  · exact hF.sw_lt m hm

/-- Every active 127-bit coefficient slot of a stored even field has magnitude at most `2^44`. -/
theorem natAbs_wideRow_le {A m : ℕ} (hA : A < 3) (hm : m < evenKernel.nrows A) {j : ℕ}
    (hj : j < 19) {l : ℕ} (hl : l < 150) : (signedSlot 127 l (wideRow j A m)).natAbs ≤ 2 ^ 44 := by
  have hF := fieldRows ⟨j, hj⟩
  interval_cases A
  · exact hF.rad_le m hm l hl
  · exact hF.pol_le m hm l hl
  · exact hF.sw_le m hm l hl

/-- Decoding the concatenated program at index `150 * j + l` gives slot `l` of field `j` in the
corresponding wide row. -/
theorem evenKernel_dataVal {A m : ℕ} (hA : A < 3) (hm : m < evenKernel.nrows A) {j l : ℕ}
    (hj : j < 19) (hl : l < 150) :
    evenKernel.dataVal A m (150 * j + l) = signedSlot 127 l (wideRow j A m) := by
  unfold dataVal
  rw [evenKernel_data hA hm]
  exact signedSlot_evenCat (fun j' hj' ↦ wideRow_lt hA hm hj') hj hl

set_option exponentiation.threshold 1024 in
/-- **The program is valid.** -/
theorem evenKernel_valid : evenKernel.Valid (2 ^ 44) (2 ^ 64) where
  hw₁ := by decide
  hW := by decide
  hr₁ := by decide
  hr₂ := by decide
  data_lt := fun A hA m hm ↦ by
    rw [evenKernel_data hA hm,
      show evenKernel.w₁ * (evenKernel.F * evenKernel.L) = 127 * (19 * 150) from rfl]
    exact evenCat_lt (fun j hj ↦ wideRow_lt hA hm hj)
  data_bound := fun A hA m hm k hk ↦ by
    have hk' : k = 150 * (k / 150) + k % 150 := (Nat.div_add_mod k 150).symm
    rw [hk', evenKernel_dataVal hA hm (by change k < 19 * 150 at hk; omega)
      (Nat.mod_lt k (by norm_num))]
    exact natAbs_wideRow_le hA hm (by change k < 19 * 150 at hk; omega) (Nat.mod_lt k (by norm_num))
  stage_fit := by
    change 2 * (300 + 1) * betaOffset true 300 * 2 ^ 44 < 2 ^ 127
    rw [betaOffset_true]
    norm_num
  lam_lt := fun g hg l hl ↦ by
    rw [(evenKernel_lam_check hg hl).1,
      show evenKernel.W * (evenKernel.q * groupSize g) = 160 * (601 * groupSize g) from rfl]
    exact lamRowSpec_lt (evenKernel_lam_check hg hl).2
  lam_bound := fun g hg l hl i hi ↦
    natAbs_lamVal_le rfl hl (evenKernel_lam_check hg hl).1 (evenKernel_lam_check hg hl).2 hi
  row_fit := by
    change 2 * 150 * (2 ^ (127 - 1 - 46) + 1) * 2 ^ 64 < 2 ^ 160
    norm_num

set_option exponentiation.threshold 1024 in
/-- The even interaction program satisfies the width, convolution-length and coefficient-fit
conditions for its packed Gram products. -/
theorem evenKernel_validG : evenKernel.ValidG where
  hW := by decide
  hWp := by decide
  hqG := by decide
  hcG := by
    change 2 ^ 106 ≤ slotBias 160
    rw [slotBias_succ 159]
    exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  hcGp := by
    change 2 * 2 ^ 106 < 2 ^ 160
    norm_num

set_option exponentiation.threshold 1024 in
/-- The even interaction program satisfies the moment-window, applied-offset and pairing-fit
conditions with moment bound `2^100`. -/
theorem evenKernel_validP : evenKernel.ValidP (2 ^ 100) where
  hWp := by decide
  hcG := by decide
  moment_lt := by
    rw [evenMomentLit_check, show evenKernel.Wp = 344 from rfl]
    exact packSlots_lt fun k _ ↦ (laurentMoment_le 100 _ k).trans_lt
      (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  moment_bound := fun r hr ↦ by
    rw [momentVal_eq evenMomentLit_check (show 100 < evenKernel.Wp by decide) hr]
    exact laurentMoment_le 100 _ r
  window_fit := by
    change (2 * 1209 - 1) * 2 ^ 100 * (2 * 2 ^ 106) < 2 ^ 344
    norm_num
  applied_offset := by
    change (2 ^ 100 + 1209 * 2 ^ 100) * 2 ^ 106 ≤ 2 ^ 218
    norm_num
  gram_fit := by
    change 1209 * (2 * 2 ^ 106) * (2 * 2 ^ 218) < 2 ^ 344
    norm_num
  hcd := by
    change 2 ^ 106 ≤ 2 ^ 218
    exact Nat.pow_le_pow_right (by norm_num) (by norm_num)

/-- The coefficient rows are the rounded Laurent coefficients. -/
theorem evenKernel_lamRows : evenKernel.LamRows 56 := by
  intro g hg t ht l hl i hi
  exact lamVal_of_lamRowSpec rfl hl (evenKernel_lam_check hg hl).1 (evenKernel_lam_check hg hl).2
    ht hi

/-- The data of the field `j` are the coefficients of the stored even field `j`. -/
theorem evenKernel_fieldData (j : Fin 19) : evenKernel.FieldData (storedEvenField j) j 36 := by
  have hF := fieldRows j
  refine ⟨fun ⟨m, hm⟩ ⟨l, hl⟩ ↦ ?_, fun ⟨m, hm⟩ ⟨l, hl⟩ ↦ ?_, fun ⟨m, hm⟩ ⟨l, hl⟩ ↦ ?_⟩
  · refine (hF.rad_eq ⟨m, hm⟩ ⟨l, hl⟩).trans ?_
    congr 2
    exact (evenKernel_dataVal (A := 0) (by norm_num) hm j.isLt hl).symm
  · refine (hF.pol_eq ⟨m, hm⟩ ⟨l, hl⟩).trans ?_
    congr 2
    exact (evenKernel_dataVal (A := 1) (by norm_num) hm j.isLt hl).symm
  · refine (hF.sw_eq ⟨m, hm⟩ ⟨l, hl⟩).trans ?_
    congr 2
    exact (evenKernel_dataVal (A := 2) (by norm_num) hm j.isLt hl).symm

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
