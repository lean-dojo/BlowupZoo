/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.RealizedRows
public import BoussinesqBlowup.Original.Num.Cert.SubBox3.DPreReal_A_p0
public import BoussinesqBlowup.Original.Num.Cert.SubBox3.DPreReal_A_p1
public import BoussinesqBlowup.Original.Num.Cert.SubBox3.DPreReal_A_p2
public import BoussinesqBlowup.Original.Num.Cert.SubBox3.DPreReal_B_p0
public import BoussinesqBlowup.Original.Num.Cert.SubBox3.DPreReal_B_p1
public import BoussinesqBlowup.Original.Num.Cert.SubBox3.DPreReal_B_p2
public import BoussinesqBlowup.Original.Num.Cert.SubBox3.DPreReal_B_p3
public import BoussinesqBlowup.Original.Num.Cert.SubBox3.DPreReal_B_p4
public import BoussinesqBlowup.Original.Num.Cert.SubBox3.DPreParams

/-!
# Dressed cell 3, realized pre-crossing certificate

Assembles the realized dressed pre-crossing tubes of cell 3, `ψ₀ c₀ ∈ [3/800, 4/800]`, for
perturbations in the realized box `|εᵢ| ≤ 0.0015`, `|Λ| ≤ 0.00032`, `|η| ≤ 10⁻¹⁰`. The kernel checks
both chains, the start box of phase B (`initBPOK`), the crossing bracket (`preRowsPOK`) and the
readings of `Φ`, `r`, `C` off phase B, which make up the crossing data `cR : RPreBox`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox3

/-- The realized dressed phase A chain of cell 3: 6 pieces on `u ∈ [0, 0.5]`. -/
def dpreR_A : List PieceCert := dpreR_A_p0 ++ dpreR_A_p1 ++ dpreR_A_p2
/-- The realized dressed phase B chain of cell 3: 14 pieces on `u ∈ [0.5, 1.92]`. -/
def dpreR_B : List PieceCert := dpreR_B_p0 ++ dpreR_B_p1 ++ dpreR_B_p2 ++ dpreR_B_p3 ++ dpreR_B_p4
/-- Start box of the realized dressed phase B of cell 3 at `u = 1/2`. -/
def dpreR_initB : Array FixedInterval := #[⟨9819838346495288, 11292587715254375⟩, ⟨65461448934328703, 65668641703255773⟩, ⟨0, 86469112845513524⟩]
/-- Lower end of the realized dressed crossing bracket of cell 3, so `s_v ≥ 1.902658`. -/
@[expose] def dpreR_sLo : ℤ := 2193615857366597632
/-- Upper end of the realized dressed crossing bracket of cell 3, so `s_v ≤ 1.90598`. -/
@[expose] def dpreR_sHi : ℤ := 2197444356854513664
/-- Lower bound for `Φ` on `[sLo, sHi]`, realized phase B of cell 3: `Φ ≥ 1.40051`. -/
@[expose] def dpreR_lΦ : ℤ := 1614684992069079697
/-- Upper bound for `Φ` on `[sLo, sHi]`, realized phase B of cell 3: `Φ ≤ 1.40811`. -/
@[expose] def dpreR_hΦ : ℤ := 1623434857148696530
/-- Lower bound for `r` on `[sLo, sHi]`, realized phase B of cell 3: `r ≥ 0.292031`. -/
@[expose] def dpreR_lr : ℤ := 336689895800396091
/-- Upper bound for `r` on `[sLo, sHi]`, realized phase B of cell 3: `r ≤ 0.296741`. -/
@[expose] def dpreR_hr : ℤ := 342119009556416934
/-- Upper bound for `r` on `[1/2, sHi]`, realized phase B of cell 3: `r ≤ 0.299969`. -/
@[expose] def dpreR_hr6 : ℤ := 345840161068649199
/-- Upper bound for `Φ` at `u = 1`, read off realized dressed phase B of cell 3: `Φ ≤ 0.50076`. -/
def dpreR_hΦ1 : ℤ := 577335822537396984
/-- Lower bound for `C` at `u = 1`, read off realized dressed phase B of cell 3: `C ≥ 0.138085`. -/
def dpreR_lC1 : ℤ := 159201935067182820

/-- The kernel confirms the reading `dpreR_lΦ` with `infLo` off realized phase B of cell 3. -/
theorem dpreR_lΦ_eq : infLo dpreR_B 1 dpreR_sLo dpreR_sHi = some dpreR_lΦ := by decide +kernel
/-- The kernel confirms the reading `dpreR_hΦ` with `supHi` off realized phase B of cell 3. -/
theorem dpreR_hΦ_eq : supHi dpreR_B 1 dpreR_sLo dpreR_sHi = some dpreR_hΦ := by decide +kernel
/-- The kernel confirms the reading `dpreR_lr` with `infLo` off realized phase B of cell 3. -/
theorem dpreR_lr_eq : infLo dpreR_B 2 dpreR_sLo dpreR_sHi = some dpreR_lr := by decide +kernel
/-- The kernel confirms the reading `dpreR_hr` with `supHi` off realized phase B of cell 3. -/
theorem dpreR_hr_eq : supHi dpreR_B 2 dpreR_sLo dpreR_sHi = some dpreR_hr := by decide +kernel
/-- The kernel confirms the reading `dpreR_hr6` with `supHi` off realized phase B of cell 3. -/
theorem dpreR_hr6_eq : supHi dpreR_B 2 (ONE / 2) dpreR_sHi = some dpreR_hr6 := by decide +kernel
/-- The kernel confirms the reading `dpreR_hΦ1` with `supHi` off realized phase B of cell 3. -/
theorem dpreR_hΦ1_eq : supHi dpreR_B 1 ONE ONE = some dpreR_hΦ1 := by decide +kernel
/-- The kernel confirms the reading `dpreR_lC1` with `infLo` off realized phase B of cell 3. -/
theorem dpreR_lC1_eq : infLo dpreR_B 0 ONE ONE = some dpreR_lC1 := by decide +kernel

/-- `chainOK`: the realized dressed phase A of cell 3 chains from `[sbClo, sbChi] × {0}`. -/
theorem dpreR_A_chain : chainOK (preFieldAP hTab).toFieldData #[⟨sbClo, sbChi⟩, ⟨0, 0⟩] dpreR_A = true := by
  decide +kernel

/-- `chainOK`: the realized dressed phase B of cell 3 chains from `dpreR_initB`. -/
theorem dpreR_B_chain : chainOK (preFieldBP hTab).toFieldData dpreR_initB dpreR_B = true := by
  decide +kernel

/-- `initBPOK`: realized phase B of cell 3 starts in a box with phase A's end and `r ≤ 0.075`. -/
theorem dpreR_initB_ok : initBPOK dpreR_A dpreR_initB = true := by
  decide +kernel

/-- `preRowsPOK`: the realized dressed crossing of cell 3 lies in `[sLo, sHi]`. -/
theorem dpreR_rows : preRowsPOK dpreR_A dpreR_B dpreR_sLo dpreR_sHi ThiM = true := by
  decide +kernel

/-- Every realized dressed phase A piece of cell 3 passes `pCheckPiece`. -/
theorem dpreR_A_all : ∀ pc ∈ dpreR_A, pCheckPiece (preFieldAP hTab) SubBox0.dpreR_OmA SubBox0.preP pc = true :=
  List.all_eq_true.1 (by simp only [dpreR_A, List.all_append, dpreR_A_p0_ok, dpreR_A_p1_ok, dpreR_A_p2_ok, Bool.and_self])

/-- Every realized dressed phase B piece of cell 3 passes `pCheckPiece`. -/
theorem dpreR_B_all : ∀ pc ∈ dpreR_B, pCheckPiece (preFieldBP hTab) SubBox0.dpreR_OmB SubBox0.preP pc = true :=
  List.all_eq_true.1 (by simp only [dpreR_B, List.all_append, dpreR_B_p0_ok, dpreR_B_p1_ok, dpreR_B_p2_ok, dpreR_B_p3_ok, dpreR_B_p4_ok, Bool.and_self])

/-- The realized crossing data of cell 3 as an `RPreBox`. -/
@[expose]
def cR : RPreBox := ⟨sbClo, sbChi, dpreR_sLo, dpreR_sHi, dpreR_lΦ, dpreR_hΦ, dpreR_lr, dpreR_hr, dpreR_hr6⟩

end BoussinesqBlowup.Num.Cert.SubBox3
