/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.DressedCrossingRows
public import BoussinesqBlowup.Original.Num.Cert.SubBox2.DPreSmall_A_p0
public import BoussinesqBlowup.Original.Num.Cert.SubBox2.DPreSmall_A_p1
public import BoussinesqBlowup.Original.Num.Cert.SubBox2.DPreSmall_A_p2
public import BoussinesqBlowup.Original.Num.Cert.SubBox2.DPreSmall_B_p0
public import BoussinesqBlowup.Original.Num.Cert.SubBox2.DPreSmall_B_p1
public import BoussinesqBlowup.Original.Num.Cert.SubBox2.DPreSmall_B_p2
public import BoussinesqBlowup.Original.Num.Cert.SubBox2.DPreSmall_B_p3
public import BoussinesqBlowup.Original.Num.Cert.SubBox2.DPreSmall_B_p4
public import BoussinesqBlowup.Original.Num.Cert.SubBox2.DPreParams

/-!
# Dressed cell 2, Small pre-crossing certificate

Assembles the Small dressed pre-crossing tubes of cell 2, `ψ₀ c₀ ∈ [2/800, 3/800]`, for
perturbations in the Small box `|εᵢ| ≤ 0.0008`, `|η| ≤ 0.0002`. The kernel checks both chains, the
start box of phase B (`initBPOK`), the crossing bracket (`preRowsPOK`) and the readings of `Φ`, `r`,
`C` off phase B, which make up the crossing data `cS6`, `cS`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox2

/-- The Small dressed phase A chain of cell 2: 7 pieces on `u ∈ [0, 0.5]`. -/
def dpreS_A : List PieceCert := dpreS_A_p0 ++ dpreS_A_p1 ++ dpreS_A_p2
/-- The Small dressed phase B chain of cell 2: 11 pieces on `u ∈ [0.5, 1.92]`. -/
def dpreS_B : List PieceCert := dpreS_B_p0 ++ dpreS_B_p1 ++ dpreS_B_p2 ++ dpreS_B_p3 ++ dpreS_B_p4
/-- Start box of the Small dressed phase B of cell 2 at `u = 1/2`. -/
def dpreS_initB : Array FixedInterval := #[⟨8268295387945263, 9961826908692231⟩, ⟨65507344423600045, 65622746129207995⟩, ⟨0, 86469112845513524⟩]
/-- Lower end of the Small dressed crossing bracket of cell 2, so `s_v ≥ 1.903882`. -/
@[expose] def dpreS_sLo : ℤ := 2195026530785034240
/-- Upper end of the Small dressed crossing bracket of cell 2, so `s_v ≤ 1.906533`. -/
@[expose] def dpreS_sHi : ℤ := 2198082073598623744
/-- Lower bound for `Φ` on `[sLo, sHi]`, read off Small dressed phase B of cell 2: `Φ ≥ 1.40272`. -/
@[expose] def dpreS_lΦ : ℤ := 1617226492061627439
/-- Upper bound for `Φ` on `[sLo, sHi]`, read off Small dressed phase B of cell 2: `Φ ≤ 1.40768`. -/
@[expose] def dpreS_hΦ : ℤ := 1622938401282565355
/-- Lower bound for `r` on `[sLo, sHi]`, Small phase B of cell 2: `r ≥ 0.292266`. -/
@[expose] def dpreS_lr : ℤ := 336960454292559914
/-- Upper bound for `r` on `[sLo, sHi]`, Small phase B of cell 2: `r ≤ 0.296246`. -/
@[expose] def dpreS_hr : ℤ := 341547902293726041
/-- Upper bound for `r` on `[1/2, sHi]`, Small phase B of cell 2: `r ≤ 0.299549`. -/
@[expose] def dpreS_hr6 : ℤ := 345355753808430812
/-- Upper bound for `Φ` at `u = 1`, read off Small dressed phase B of cell 2: `Φ ≤ 0.50041`. -/
def dpreS_hΦ1 : ℤ := 576932297390174720
/-- Lower bound for `C` at `u = 1`, read off Small dressed phase B of cell 2: `C ≥ 0.136739`. -/
def dpreS_lC1 : ℤ := 157650107523723328

/-- The kernel confirms the reading `dpreS_lΦ` with `infLo` off Small phase B of cell 2. -/
theorem dpreS_lΦ_eq : infLo dpreS_B 1 dpreS_sLo dpreS_sHi = some dpreS_lΦ := by decide +kernel
/-- The kernel confirms the reading `dpreS_hΦ` with `supHi` off Small phase B of cell 2. -/
theorem dpreS_hΦ_eq : supHi dpreS_B 1 dpreS_sLo dpreS_sHi = some dpreS_hΦ := by decide +kernel
/-- The kernel confirms the reading `dpreS_lr` with `infLo` off Small phase B of cell 2. -/
theorem dpreS_lr_eq : infLo dpreS_B 2 dpreS_sLo dpreS_sHi = some dpreS_lr := by decide +kernel
/-- The kernel confirms the reading `dpreS_hr` with `supHi` off Small phase B of cell 2. -/
theorem dpreS_hr_eq : supHi dpreS_B 2 dpreS_sLo dpreS_sHi = some dpreS_hr := by decide +kernel
/-- The kernel confirms the reading `dpreS_hr6` with `supHi` off Small phase B of cell 2. -/
theorem dpreS_hr6_eq : supHi dpreS_B 2 (ONE / 2) dpreS_sHi = some dpreS_hr6 := by decide +kernel
/-- The kernel confirms the reading `dpreS_hΦ1` with `supHi` off Small phase B of cell 2. -/
theorem dpreS_hΦ1_eq : supHi dpreS_B 1 ONE ONE = some dpreS_hΦ1 := by decide +kernel
/-- The kernel confirms the reading `dpreS_lC1` with `infLo` off Small phase B of cell 2. -/
theorem dpreS_lC1_eq : infLo dpreS_B 0 ONE ONE = some dpreS_lC1 := by decide +kernel

/-- `chainOK`: the Small dressed phase A of cell 2 chains from `[sbClo, sbChi] × {0}`. -/
theorem dpreS_A_chain : chainOK (preFieldAP hTab).toFieldData #[⟨sbClo, sbChi⟩, ⟨0, 0⟩] dpreS_A = true := by
  decide +kernel

/-- `chainOK`: the Small dressed phase B of cell 2 chains from `dpreS_initB`. -/
theorem dpreS_B_chain : chainOK (preFieldBP hTab).toFieldData dpreS_initB dpreS_B = true := by
  decide +kernel

/-- `initBPOK`: Small phase B of cell 2 starts in a box with phase A's end and `r ≤ 0.075`. -/
theorem dpreS_initB_ok : initBPOK dpreS_A dpreS_initB = true := by
  decide +kernel

/-- `preRowsPOK`: the Small dressed crossing of cell 2 lies in `[sLo, sHi]`. -/
theorem dpreS_rows : preRowsPOK dpreS_A dpreS_B dpreS_sLo dpreS_sHi ThiM = true := by
  decide +kernel

/-- Every Small dressed phase A piece of cell 2 passes `pCheckPiece`. -/
theorem dpreS_A_all : ∀ pc ∈ dpreS_A, pCheckPiece (preFieldAP hTab) SubBox0.dpreS_OmA SubBox0.preP pc = true :=
  List.all_eq_true.1 (by simp only [dpreS_A, List.all_append, dpreS_A_p0_ok, dpreS_A_p1_ok, dpreS_A_p2_ok, Bool.and_self])

/-- Every Small dressed phase B piece of cell 2 passes `pCheckPiece`. -/
theorem dpreS_B_all : ∀ pc ∈ dpreS_B, pCheckPiece (preFieldBP hTab) SubBox0.dpreS_OmB SubBox0.preP pc = true :=
  List.all_eq_true.1 (by simp only [dpreS_B, List.all_append, dpreS_B_p0_ok, dpreS_B_p1_ok, dpreS_B_p2_ok, dpreS_B_p3_ok, dpreS_B_p4_ok, Bool.and_self])

/-- The Small dressed crossing data of cell 2, with `hr6`, as a `DPreBox6`. -/
@[expose]
def cS6 : DPreBox6 := ⟨⟨sbClo, sbChi, dpreS_sLo, dpreS_sHi, dpreS_lΦ, dpreS_hΦ, dpreS_lr, dpreS_hr⟩, dpreS_hr6⟩
/-- The Small dressed crossing data of cell 2 as a `DPreBox`. -/
@[expose] def cS : DPreBox := cS6.toDPreBox

end BoussinesqBlowup.Num.Cert.SubBox2
