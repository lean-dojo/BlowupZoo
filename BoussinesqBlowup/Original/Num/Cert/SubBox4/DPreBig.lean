/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.DressedCrossingRows
public import BoussinesqBlowup.Original.Num.Cert.SubBox4.DPreBig_A_p0
public import BoussinesqBlowup.Original.Num.Cert.SubBox4.DPreBig_A_p1
public import BoussinesqBlowup.Original.Num.Cert.SubBox4.DPreBig_A_p2
public import BoussinesqBlowup.Original.Num.Cert.SubBox4.DPreBig_B_p0
public import BoussinesqBlowup.Original.Num.Cert.SubBox4.DPreBig_B_p1
public import BoussinesqBlowup.Original.Num.Cert.SubBox4.DPreBig_B_p2
public import BoussinesqBlowup.Original.Num.Cert.SubBox4.DPreBig_B_p3
public import BoussinesqBlowup.Original.Num.Cert.SubBox4.DPreBig_B_p4
public import BoussinesqBlowup.Original.Num.Cert.SubBox4.DPreBig_B_p5
public import BoussinesqBlowup.Original.Num.Cert.SubBox4.DPreParams

/-!
# Dressed cell 4, Big pre-crossing certificate

Assembles the Big dressed pre-crossing tubes of cell 4, `ψ₀ c₀ ∈ [4/800, 5/800]`, for perturbations
in the Big box `|εᵢ| ≤ 0.0015`, `|η| ≤ 0.002`. The kernel checks both chains, the start box of phase
B (`initBPOK`), the crossing bracket (`preRowsPOK`) and the readings of `Φ`, `r`, `C` off phase B,
which make up the crossing data `cB6`, `cB`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox4

/-- The Big dressed phase A chain of cell 4: 6 pieces on `u ∈ [0, 0.5]`. -/
def dpreB_A : List PieceCert := dpreB_A_p0 ++ dpreB_A_p1 ++ dpreB_A_p2
/-- The Big dressed phase B chain of cell 4: 16 pieces on `u ∈ [0.5, 1.92]`. -/
def dpreB_B : List PieceCert := dpreB_B_p0 ++ dpreB_B_p1 ++ dpreB_B_p2 ++ dpreB_B_p3 ++ dpreB_B_p4 ++ dpreB_B_p5
/-- Start box of the Big dressed phase B of cell 4 at `u = 1/2`. -/
def dpreB_initB : Array FixedInterval := #[⟨10109111270102681, 13885618553164083⟩, ⟨65461448934328703, 65668641703255773⟩, ⟨0, 86469112845513524⟩]
/-- Lower end of the Big dressed crossing bracket of cell 4, so `s_v ≥ 1.89917`. -/
def dpreB_sLo : ℤ := 2189594943343820800
/-- Upper end of the Big dressed crossing bracket of cell 4, so `s_v ≤ 1.907695`. -/
@[expose] def dpreB_sHi : ℤ := 2199422378272882688
/-- Lower bound for `Φ` on `[sLo, sHi]`, read off Big dressed phase B of cell 4: `Φ ≥ 1.39703`. -/
@[expose] def dpreB_lΦ : ℤ := 1610670212520274595
/-- Upper bound for `Φ` on `[sLo, sHi]`, read off Big dressed phase B of cell 4: `Φ ≤ 1.40983`. -/
@[expose] def dpreB_hΦ : ℤ := 1625415863401385780
/-- Lower bound for `r` on `[sLo, sHi]`, read off Big dressed phase B of cell 4: `r ≥ 0.288933`. -/
@[expose] def dpreB_lr : ℤ := 333117991987436025
/-- Upper bound for `r` on `[sLo, sHi]`, read off Big dressed phase B of cell 4: `r ≤ 0.300073`. -/
@[expose] def dpreB_hr : ℤ := 345959899426558925
/-- Upper bound for `r` on `[1/2, sHi]`, read off Big dressed phase B of cell 4: `r ≤ 0.302921`. -/
@[expose] def dpreB_hr6 : ℤ := 349243094927908840
/-- Upper bound for `Φ` at `u = 1`, read off Big dressed phase B of cell 4: `Φ ≤ 0.50076`. -/
def dpreB_hΦ1 : ℤ := 577335819916837120
/-- Lower bound for `C` at `u = 1`, read off Big dressed phase B of cell 4: `C ≥ 0.137345`. -/
def dpreB_lC1 : ℤ := 158348555932716640

/-- The kernel confirms the reading `dpreB_lΦ` with `infLo` off Big phase B of cell 4. -/
theorem dpreB_lΦ_eq : infLo dpreB_B 1 dpreB_sLo dpreB_sHi = some dpreB_lΦ := by decide +kernel
/-- The kernel confirms the reading `dpreB_hΦ` with `supHi` off Big phase B of cell 4. -/
theorem dpreB_hΦ_eq : supHi dpreB_B 1 dpreB_sLo dpreB_sHi = some dpreB_hΦ := by decide +kernel
/-- The kernel confirms the reading `dpreB_lr` with `infLo` off Big phase B of cell 4. -/
theorem dpreB_lr_eq : infLo dpreB_B 2 dpreB_sLo dpreB_sHi = some dpreB_lr := by decide +kernel
/-- The kernel confirms the reading `dpreB_hr` with `supHi` off Big phase B of cell 4. -/
theorem dpreB_hr_eq : supHi dpreB_B 2 dpreB_sLo dpreB_sHi = some dpreB_hr := by decide +kernel
/-- The kernel confirms the reading `dpreB_hr6` with `supHi` off Big phase B of cell 4. -/
theorem dpreB_hr6_eq : supHi dpreB_B 2 (ONE / 2) dpreB_sHi = some dpreB_hr6 := by decide +kernel
/-- The kernel confirms the reading `dpreB_hΦ1` with `supHi` off Big phase B of cell 4. -/
theorem dpreB_hΦ1_eq : supHi dpreB_B 1 ONE ONE = some dpreB_hΦ1 := by decide +kernel
/-- The kernel confirms the reading `dpreB_lC1` with `infLo` off Big phase B of cell 4. -/
theorem dpreB_lC1_eq : infLo dpreB_B 0 ONE ONE = some dpreB_lC1 := by decide +kernel

/-- `chainOK`: the Big dressed phase A of cell 4 chains from `[sbClo, sbChi] × {0}`. -/
theorem dpreB_A_chain : chainOK (preFieldAP hTab).toFieldData #[⟨sbClo, sbChi⟩, ⟨0, 0⟩] dpreB_A = true := by
  decide +kernel

/-- `chainOK`: the Big dressed phase B of cell 4 chains from `dpreB_initB`. -/
theorem dpreB_B_chain : chainOK (preFieldBP hTab).toFieldData dpreB_initB dpreB_B = true := by
  decide +kernel

/-- `initBPOK`: Big phase B of cell 4 starts in a box with phase A's end and `r ≤ 0.075`. -/
theorem dpreB_initB_ok : initBPOK dpreB_A dpreB_initB = true := by
  decide +kernel

/-- `preRowsPOK`: the Big dressed crossing of cell 4 lies in `[sLo, sHi]`. -/
theorem dpreB_rows : preRowsPOK dpreB_A dpreB_B dpreB_sLo dpreB_sHi ThiM = true := by
  decide +kernel

/-- Every Big dressed phase A piece of cell 4 passes `pCheckPiece`. -/
theorem dpreB_A_all : ∀ pc ∈ dpreB_A, pCheckPiece (preFieldAP hTab) SubBox0.dpreB_OmA SubBox0.preP pc = true :=
  List.all_eq_true.1 (by simp only [dpreB_A, List.all_append, dpreB_A_p0_ok, dpreB_A_p1_ok, dpreB_A_p2_ok, Bool.and_self])

/-- Every Big dressed phase B piece of cell 4 passes `pCheckPiece`. -/
theorem dpreB_B_all : ∀ pc ∈ dpreB_B, pCheckPiece (preFieldBP hTab) SubBox0.dpreB_OmB SubBox0.preP pc = true :=
  List.all_eq_true.1 (by simp only [dpreB_B, List.all_append, dpreB_B_p0_ok, dpreB_B_p1_ok, dpreB_B_p2_ok, dpreB_B_p3_ok, dpreB_B_p4_ok, dpreB_B_p5_ok, Bool.and_self])

/-- The Big dressed crossing data of cell 4, with `hr6`, as a `DPreBox6`. -/
@[expose]
def cB6 : DPreBox6 := ⟨⟨sbClo, sbChi, dpreB_sLo, dpreB_sHi, dpreB_lΦ, dpreB_hΦ, dpreB_lr, dpreB_hr⟩, dpreB_hr6⟩
/-- The Big dressed crossing data of cell 4 as a `DPreBox`. -/
@[expose] def cB : DPreBox := cB6.toDPreBox

end BoussinesqBlowup.Num.Cert.SubBox4
