/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.DressedAssembly
public import BoussinesqBlowup.Original.Num.Cert.SubBox5.DPreReal
public import BoussinesqBlowup.Original.Num.Cert.SubBox5.DB3_Chunks
public import BoussinesqBlowup.Original.Num.Cert.SubBox5.DS3_Chunks

/-!
# Dressed cell 5, the dressed cell certificate

Collects `dsb5`, the dressed certificate of cell 5, `ψ₀ c₀ ∈ [5/800, 6/800]`: the Big, Small and
realized crossing data proved from their tubes (`holdsB6`, `holdsS6`, `holdsR`), the branch and
arithmetic checks of the landing brackets, and the chunk checks, and proves `DSubBoxCert.Valid` for it.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox5

/-- Left end `0.00625` of dressed cell 5. -/
@[expose] def cellA : ℚ := 1 / 160
/-- Right end `0.0075` of dressed cell 5. -/
@[expose] def cellBq : ℚ := 3 / 400
/-- The range `[sbClo, sbChi]` of the crossing data contains the cell `[cellA, cellBq]`. -/
theorem cellB_ok : (sbClo : ℚ) / 2 ^ 60 ≤ cellA ∧ cellBq ≤ (sbChi : ℚ) / 2 ^ 60 := by
  unfold cellA cellBq sbClo sbChi; norm_num
/-- `rbBranchOK`: the Big bracket constants are the branch of `rbZlo`, `rbZhi` on cell 5. -/
theorem brB : rbBranchOK cellA cellBq zloBq zhiBq = true := by decide +kernel
/-- `rsBranchOK`: the Small bracket constants are the branch of `rsZlo`, `rsZhi` on cell 5. -/
theorem brS : rsBranchOK cellA cellBq SubBox4.zloSq SubBox4.zhiSq = true := by decide +kernel

/-- The Big crossing data of cell 5 hold, by `DPreBox6.holds_of_cert` from its tubes. -/
theorem holdsB6 : cB6.Holds ((0.0015 : ℚ) : ℝ) ((0.002 : ℚ) : ℝ) :=
  DPreBox6.holds_of_cert hTab hTab_sound 0.0015 0.002 (by norm_num) dpreB_A dpreB_B SubBox0.preP
    SubBox0.dpreB_OmA SubBox0.dpreB_OmB _ dpreB_initB sbClo sbChi dpreB_sLo dpreB_sHi
    SubBox0.preP_eq rfl SubBox0.dpreB_OmA_ok SubBox0.dpreB_OmB_ok dpreB_A_chain dpreB_A_all dpreB_B_chain
      dpreB_B_all dpreB_initB_ok dpreB_rows
    _ _ _ _ _ _ _ dpreB_lΦ_eq dpreB_hΦ_eq dpreB_lr_eq dpreB_hr_eq dpreB_hr6_eq
        dpreB_hΦ1_eq dpreB_lC1_eq

/-- The Small crossing data of cell 5 hold, by `DPreBox6.holds_of_cert` from its tubes. -/
theorem holdsS6 : cS6.Holds ((0.0008 : ℚ) : ℝ) ((0.0002 : ℚ) : ℝ) :=
  DPreBox6.holds_of_cert hTab hTab_sound 0.0008 0.0002 (by norm_num) dpreS_A dpreS_B SubBox0.preP
    SubBox0.dpreS_OmA SubBox0.dpreS_OmB _ dpreS_initB sbClo sbChi dpreS_sLo dpreS_sHi
    SubBox0.preP_eq rfl SubBox0.dpreS_OmA_ok SubBox0.dpreS_OmB_ok dpreS_A_chain dpreS_A_all dpreS_B_chain
      dpreS_B_all dpreS_initB_ok dpreS_rows
    _ _ _ _ _ _ _ dpreS_lΦ_eq dpreS_hΦ_eq dpreS_lr_eq dpreS_hr_eq dpreS_hr6_eq
        dpreS_hΦ1_eq dpreS_lC1_eq

/-- The realized crossing data of cell 5 hold, by `holdsR_of_cert` from its tubes. -/
theorem holdsR : cR.Holds :=
  holdsR_of_cert hTab hTab_sound dpreR_A dpreR_B SubBox0.preP SubBox0.dpreR_OmA SubBox0.dpreR_OmB _ dpreR_initB
    sbClo sbChi dpreR_sLo dpreR_sHi
    SubBox0.preP_eq rfl SubBox0.dpreR_OmA_ok SubBox0.dpreR_OmB_ok dpreR_A_chain dpreR_A_all dpreR_B_chain
      dpreR_B_all dpreR_initB_ok dpreR_rows
    _ _ _ _ _ _ _ dpreR_lΦ_eq dpreR_hΦ_eq dpreR_lr_eq dpreR_hr_eq dpreR_hr6_eq
        dpreR_hΦ1_eq dpreR_lC1_eq

/-- `dW6OK`: the Big crossing data of cell 5 give `r ≤ 0.32` on `[1/2, s_v]`. -/
theorem cB_w6 : dW6OK cB6 = true := by decide +kernel
/-- `dsCrossOK`: the Small crossing data of cell 5 meet the Small crossing clause. -/
theorem cS_cross : dsCrossOK cS6 0.0002 = true := by decide +kernel
/-- `rrCrossOK`: the realized crossing data of cell 5 meet the realized crossing clause. -/
theorem cR_cross : rrCrossOK cR = true := by decide +kernel
/-- `dArithOK`: the arithmetic of the Big landing bracket on cell 5. -/
theorem arithB : dArithOK cB 0.002 zloBq zhiBq = true := by decide +kernel
/-- `dsArithOK`: the arithmetic of the Small landing bracket on cell 5. -/
theorem arithS : dsArithOK cS SubBox4.zloSq SubBox4.zhiSq = true := by decide +kernel

/-- The dressed cell certificate of cell 5, `ψ₀ c₀ ∈ [5/800, 6/800]`. -/
@[expose] def dsb5 : DSubBoxCert :=
  { a := cellA, b := cellBq, cB := cB6, zloB := zloBq, zhiB := zhiBq, thB := thB, posB := posB,
     landB := landB, negB := negB,
    cS := cS6, zloS := SubBox4.zloSq, zhiS := SubBox4.zhiSq, thS := SubBox4.thS, posS := SubBox4.posS, negS :=
      SubBox4.negS, landS := SubBox4.landS,
    cR := cR }

/-- Dressed cell 5 passes every check of `DSubBoxCert.Valid`. -/
theorem dsb5_ok : dsb5.Valid hTab where
  cellB := cellB_ok
  cellS := cellB_ok
  cellR := cellB_ok
  brB := brB
  brS := brS
  holdsB := holdsB6
  θcovB := thB_cov
  pcovB := posB_cov
  lcovB := landB_cov
  nzB := negB_z
  okB := okB_all
  posB' := posB_all
  negB' := dchB_neg_ok
  landB' := landB_all
  arithB := arithB
  w6B := cB_w6
  holdsS := holdsS6
  θcovS := SubBox4.thS_cov
  pcovS := SubBox4.posS_cov
  ncovS := SubBox4.negS_cov
  lcovS := SubBox4.landS_cov
  okS := okS_all
  posS' := SubBox4.posS_all
  negS' := SubBox4.negS_all
  landS' := SubBox4.landS_all
  arithS := arithS
  crossS := cS_cross
  w5S := SubBox4.w5S_all
  holdsR := holdsR
  crossR := cR_cross
  w5R := w5B_all

end BoussinesqBlowup.Num.Cert.SubBox5
