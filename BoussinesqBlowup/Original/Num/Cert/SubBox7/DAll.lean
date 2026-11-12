/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.DressedAssembly
public import BoussinesqBlowup.Original.Num.Cert.SubBox7.DPreReal
public import BoussinesqBlowup.Original.Num.Cert.SubBox7.DB3_Chunks
public import BoussinesqBlowup.Original.Num.Cert.SubBox7.DS3_Chunks

/-!
# Dressed cell 7, the dressed cell certificate

Collects `dsb7`, the dressed certificate of cell 7, `ψ₀ c₀ ∈ [7/800, 8/800]`: the Big, Small and
realized crossing data proved from their tubes (`holdsB6`, `holdsS6`, `holdsR`), the branch and
arithmetic checks of the landing brackets, and the chunk checks, and proves `DSubBoxCert.Valid` for it.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox7

/-- Left end `0.00875` of dressed cell 7. -/
@[expose] def cellA : ℚ := 7 / 800
/-- Right end `0.01` of dressed cell 7. -/
@[expose] def cellBq : ℚ := 1 / 100
/-- The range `[sbClo, sbChi]` of the crossing data contains the cell `[cellA, cellBq]`. -/
theorem cellB_ok : (sbClo : ℚ) / 2 ^ 60 ≤ cellA ∧ cellBq ≤ (sbChi : ℚ) / 2 ^ 60 := by
  unfold cellA cellBq sbClo sbChi; norm_num
/-- `rbBranchOK`: the Big bracket constants are the branch of `rbZlo`, `rbZhi` on cell 7. -/
theorem brB : rbBranchOK cellA cellBq SubBox5.zloBq SubBox5.zhiBq = true := by decide +kernel
/-- `rsBranchOK`: the Small bracket constants are the branch of `rsZlo`, `rsZhi` on cell 7. -/
theorem brS : rsBranchOK cellA cellBq SubBox6.zloSq SubBox6.zhiSq = true := by decide +kernel

/-- The Big crossing data of cell 7 hold, by `DPreBox6.holds_of_cert` from its tubes. -/
theorem holdsB6 : cB6.Holds ((0.0015 : ℚ) : ℝ) ((0.002 : ℚ) : ℝ) :=
  DPreBox6.holds_of_cert hTab hTab_sound 0.0015 0.002 (by norm_num) dpreB_A dpreB_B SubBox0.preP
    SubBox0.dpreB_OmA SubBox0.dpreB_OmB _ dpreB_initB sbClo sbChi dpreB_sLo dpreB_sHi
    SubBox0.preP_eq rfl SubBox0.dpreB_OmA_ok SubBox0.dpreB_OmB_ok dpreB_A_chain dpreB_A_all dpreB_B_chain
      dpreB_B_all dpreB_initB_ok dpreB_rows
    _ _ _ _ _ _ _ dpreB_lΦ_eq dpreB_hΦ_eq dpreB_lr_eq dpreB_hr_eq dpreB_hr6_eq
        dpreB_hΦ1_eq dpreB_lC1_eq

/-- The Small crossing data of cell 7 hold, by `DPreBox6.holds_of_cert` from its tubes. -/
theorem holdsS6 : cS6.Holds ((0.0008 : ℚ) : ℝ) ((0.0002 : ℚ) : ℝ) :=
  DPreBox6.holds_of_cert hTab hTab_sound 0.0008 0.0002 (by norm_num) dpreS_A dpreS_B SubBox0.preP
    SubBox0.dpreS_OmA SubBox0.dpreS_OmB _ dpreS_initB sbClo sbChi dpreS_sLo dpreS_sHi
    SubBox0.preP_eq rfl SubBox0.dpreS_OmA_ok SubBox0.dpreS_OmB_ok dpreS_A_chain dpreS_A_all dpreS_B_chain
      dpreS_B_all dpreS_initB_ok dpreS_rows
    _ _ _ _ _ _ _ dpreS_lΦ_eq dpreS_hΦ_eq dpreS_lr_eq dpreS_hr_eq dpreS_hr6_eq
        dpreS_hΦ1_eq dpreS_lC1_eq

/-- The realized crossing data of cell 7 hold, by `holdsR_of_cert` from its tubes. -/
theorem holdsR : cR.Holds :=
  holdsR_of_cert hTab hTab_sound dpreR_A dpreR_B SubBox0.preP SubBox0.dpreR_OmA SubBox0.dpreR_OmB _ dpreR_initB
    sbClo sbChi dpreR_sLo dpreR_sHi
    SubBox0.preP_eq rfl SubBox0.dpreR_OmA_ok SubBox0.dpreR_OmB_ok dpreR_A_chain dpreR_A_all dpreR_B_chain
      dpreR_B_all dpreR_initB_ok dpreR_rows
    _ _ _ _ _ _ _ dpreR_lΦ_eq dpreR_hΦ_eq dpreR_lr_eq dpreR_hr_eq dpreR_hr6_eq
        dpreR_hΦ1_eq dpreR_lC1_eq

/-- `dW6OK`: the Big crossing data of cell 7 give `r ≤ 0.32` on `[1/2, s_v]`. -/
theorem cB_w6 : dW6OK cB6 = true := by decide +kernel
/-- `dsCrossOK`: the Small crossing data of cell 7 meet the Small crossing clause. -/
theorem cS_cross : dsCrossOK cS6 0.0002 = true := by decide +kernel
/-- `rrCrossOK`: the realized crossing data of cell 7 meet the realized crossing clause. -/
theorem cR_cross : rrCrossOK cR = true := by decide +kernel
/-- `dArithOK`: the arithmetic of the Big landing bracket on cell 7. -/
theorem arithB : dArithOK cB 0.002 SubBox5.zloBq SubBox5.zhiBq = true := by decide +kernel
/-- `dsArithOK`: the arithmetic of the Small landing bracket on cell 7. -/
theorem arithS : dsArithOK cS SubBox6.zloSq SubBox6.zhiSq = true := by decide +kernel

/-- The dressed cell certificate of cell 7, `ψ₀ c₀ ∈ [7/800, 8/800]`. -/
@[expose] def dsb7 : DSubBoxCert :=
  { a := cellA, b := cellBq, cB := cB6, zloB := SubBox5.zloBq, zhiB := SubBox5.zhiBq, thB := SubBox5.thB,
     posB := SubBox5.posB, landB := SubBox5.landB, negB := SubBox5.negB,
    cS := cS6, zloS := SubBox6.zloSq, zhiS := SubBox6.zhiSq, thS := SubBox6.thS, posS := SubBox6.posS, negS :=
      SubBox6.negS, landS := SubBox6.landS,
    cR := cR }

/-- Dressed cell 7 passes every check of `DSubBoxCert.Valid`. -/
theorem dsb7_ok : dsb7.Valid hTab where
  cellB := cellB_ok
  cellS := cellB_ok
  cellR := cellB_ok
  brB := brB
  brS := brS
  holdsB := holdsB6
  θcovB := SubBox5.thB_cov
  pcovB := SubBox5.posB_cov
  lcovB := SubBox5.landB_cov
  nzB := SubBox5.negB_z
  okB := okB_all
  posB' := SubBox5.posB_all
  negB' := SubBox5.dchB_neg_ok
  landB' := SubBox5.landB_all
  arithB := arithB
  w6B := cB_w6
  holdsS := holdsS6
  θcovS := SubBox6.thS_cov
  pcovS := SubBox6.posS_cov
  ncovS := SubBox6.negS_cov
  lcovS := SubBox6.landS_cov
  okS := okS_all
  posS' := SubBox6.posS_all
  negS' := SubBox6.negS_all
  landS' := SubBox6.landS_all
  arithS := arithS
  crossS := cS_cross
  w5S := SubBox6.w5S_all
  holdsR := holdsR
  crossR := cR_cross
  w5R := SubBox5.w5B_all

end BoussinesqBlowup.Num.Cert.SubBox7
