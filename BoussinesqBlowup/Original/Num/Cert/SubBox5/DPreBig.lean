/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.DressedCrossingRows
public import BoussinesqBlowup.Original.Num.Cert.SubBox5.DPreBig_A_p0
public import BoussinesqBlowup.Original.Num.Cert.SubBox5.DPreBig_A_p1
public import BoussinesqBlowup.Original.Num.Cert.SubBox5.DPreBig_A_p2
public import BoussinesqBlowup.Original.Num.Cert.SubBox5.DPreBig_B_p0
public import BoussinesqBlowup.Original.Num.Cert.SubBox5.DPreBig_B_p1
public import BoussinesqBlowup.Original.Num.Cert.SubBox5.DPreBig_B_p2
public import BoussinesqBlowup.Original.Num.Cert.SubBox5.DPreBig_B_p3
public import BoussinesqBlowup.Original.Num.Cert.SubBox5.DPreBig_B_p4
public import BoussinesqBlowup.Original.Num.Cert.SubBox5.DPreBig_B_p5
public import BoussinesqBlowup.Original.Num.Cert.SubBox5.DPreParams

/-!
# Dressed cell 5, Big pre-crossing certificate

Assembles the Big dressed pre-crossing tubes of cell 5, `ψ₀ c₀ ∈ [5/800, 6/800]`, for perturbations
in the Big box `|εᵢ| ≤ 0.0015`, `|η| ≤ 0.002`. The kernel checks both chains, the start box of phase
B (`initBPOK`), the crossing bracket (`preRowsPOK`) and the readings of `Φ`, `r`, `C` off phase B,
which make up the crossing data `cB6`, `cB`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox5

/-- The Big dressed phase A chain of cell 5: 6 pieces on `u ∈ [0, 0.5]`. -/
def dpreB_A : List PieceCert := dpreB_A_p0 ++ dpreB_A_p1 ++ dpreB_A_p2
/-- The Big dressed phase B chain of cell 5: 14 pieces on `u ∈ [0.5, 1.92]`. -/
def dpreB_B : List PieceCert := dpreB_B_p0 ++ dpreB_B_p1 ++ dpreB_B_p2 ++ dpreB_B_p3 ++ dpreB_B_p4 ++ dpreB_B_p5
/-- Start box of the Big dressed phase B of cell 5 at `u = 1/2`. -/
def dpreB_initB : Array FixedInterval := #[⟨11550263150861252, 15326770433922651⟩, ⟨65461448934328703, 65668641703255773⟩, ⟨0, 86469112845513524⟩]
/-- Lower end of the Big dressed crossing bracket of cell 5, so `s_v ≥ 1.89828`. -/
def dpreB_sLo : ℤ := 2188567999483478016
/-- Upper end of the Big dressed crossing bracket of cell 5, so `s_v ≤ 1.906805`. -/
@[expose] def dpreB_sHi : ℤ := 2198395434412539904
/-- Lower bound for `Φ` on `[sLo, sHi]`, read off Big dressed phase B of cell 5: `Φ ≥ 1.39614`. -/
@[expose] def dpreB_lΦ : ℤ := 1609644835408274580
/-- Upper bound for `Φ` on `[sLo, sHi]`, read off Big dressed phase B of cell 5: `Φ ≤ 1.40894`. -/
@[expose] def dpreB_hΦ : ℤ := 1624387369882757838
/-- Lower bound for `r` on `[sLo, sHi]`, read off Big dressed phase B of cell 5: `r ≥ 0.289066`. -/
@[expose] def dpreB_lr : ℤ := 333270811881835219
/-- Upper bound for `r` on `[sLo, sHi]`, read off Big dressed phase B of cell 5: `r ≤ 0.300205`. -/
@[expose] def dpreB_hr : ℤ := 346111908458866406
/-- Upper bound for `r` on `[1/2, sHi]`, read off Big dressed phase B of cell 5: `r ≤ 0.303062`. -/
@[expose] def dpreB_hr6 : ℤ := 349405734295856735
/-- Upper bound for `Φ` at `u = 1`, read off Big dressed phase B of cell 5: `Φ ≤ 0.50076`. -/
def dpreB_hΦ1 : ℤ := 577335819916837120
/-- Lower bound for `C` at `u = 1`, read off Big dressed phase B of cell 5: `C ≥ 0.138595`. -/
def dpreB_lC1 : ℤ := 159789707813475200

/-- The kernel confirms the reading `dpreB_lΦ` with `infLo` off Big phase B of cell 5. -/
theorem dpreB_lΦ_eq : infLo dpreB_B 1 dpreB_sLo dpreB_sHi = some dpreB_lΦ := by decide +kernel
/-- The kernel confirms the reading `dpreB_hΦ` with `supHi` off Big phase B of cell 5. -/
theorem dpreB_hΦ_eq : supHi dpreB_B 1 dpreB_sLo dpreB_sHi = some dpreB_hΦ := by decide +kernel
/-- The kernel confirms the reading `dpreB_lr` with `infLo` off Big phase B of cell 5. -/
theorem dpreB_lr_eq : infLo dpreB_B 2 dpreB_sLo dpreB_sHi = some dpreB_lr := by decide +kernel
/-- The kernel confirms the reading `dpreB_hr` with `supHi` off Big phase B of cell 5. -/
theorem dpreB_hr_eq : supHi dpreB_B 2 dpreB_sLo dpreB_sHi = some dpreB_hr := by decide +kernel
/-- The kernel confirms the reading `dpreB_hr6` with `supHi` off Big phase B of cell 5. -/
theorem dpreB_hr6_eq : supHi dpreB_B 2 (ONE / 2) dpreB_sHi = some dpreB_hr6 := by decide +kernel
/-- The kernel confirms the reading `dpreB_hΦ1` with `supHi` off Big phase B of cell 5. -/
theorem dpreB_hΦ1_eq : supHi dpreB_B 1 ONE ONE = some dpreB_hΦ1 := by decide +kernel
/-- The kernel confirms the reading `dpreB_lC1` with `infLo` off Big phase B of cell 5. -/
theorem dpreB_lC1_eq : infLo dpreB_B 0 ONE ONE = some dpreB_lC1 := by decide +kernel

/-- `chainOK`: the Big dressed phase A of cell 5 chains from `[sbClo, sbChi] × {0}`. -/
theorem dpreB_A_chain : chainOK (preFieldAP hTab).toFieldData #[⟨sbClo, sbChi⟩, ⟨0, 0⟩] dpreB_A = true := by
  decide +kernel

/-- `chainOK`: the Big dressed phase B of cell 5 chains from `dpreB_initB`. -/
theorem dpreB_B_chain : chainOK (preFieldBP hTab).toFieldData dpreB_initB dpreB_B = true := by
  decide +kernel

/-- `initBPOK`: Big phase B of cell 5 starts in a box with phase A's end and `r ≤ 0.075`. -/
theorem dpreB_initB_ok : initBPOK dpreB_A dpreB_initB = true := by
  decide +kernel

/-- `preRowsPOK`: the Big dressed crossing of cell 5 lies in `[sLo, sHi]`. -/
theorem dpreB_rows : preRowsPOK dpreB_A dpreB_B dpreB_sLo dpreB_sHi ThiM = true := by
  decide +kernel

/-- Every Big dressed phase A piece of cell 5 passes `pCheckPiece`. -/
theorem dpreB_A_all : ∀ pc ∈ dpreB_A, pCheckPiece (preFieldAP hTab) SubBox0.dpreB_OmA SubBox0.preP pc = true :=
  List.all_eq_true.1 (by simp only [dpreB_A, List.all_append, dpreB_A_p0_ok, dpreB_A_p1_ok, dpreB_A_p2_ok, Bool.and_self])

/-- Every Big dressed phase B piece of cell 5 passes `pCheckPiece`. -/
theorem dpreB_B_all : ∀ pc ∈ dpreB_B, pCheckPiece (preFieldBP hTab) SubBox0.dpreB_OmB SubBox0.preP pc = true :=
  List.all_eq_true.1 (by simp only [dpreB_B, List.all_append, dpreB_B_p0_ok, dpreB_B_p1_ok, dpreB_B_p2_ok, dpreB_B_p3_ok, dpreB_B_p4_ok, dpreB_B_p5_ok, Bool.and_self])

/-- The Big dressed crossing data of cell 5, with `hr6`, as a `DPreBox6`. -/
@[expose]
def cB6 : DPreBox6 := ⟨⟨sbClo, sbChi, dpreB_sLo, dpreB_sHi, dpreB_lΦ, dpreB_hΦ, dpreB_lr, dpreB_hr⟩, dpreB_hr6⟩
/-- The Big dressed crossing data of cell 5 as a `DPreBox`. -/
@[expose] def cB : DPreBox := cB6.toDPreBox

end BoussinesqBlowup.Num.Cert.SubBox5
