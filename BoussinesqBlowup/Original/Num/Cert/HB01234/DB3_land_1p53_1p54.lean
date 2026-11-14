/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HB01234.DB3_land_1p53_1p54_p0
public import BoussinesqBlowup.Original.Num.Cert.HB01234.DB3_land_1p53_1p54_p1
public import BoussinesqBlowup.Original.Num.Cert.HB01234.DB3_land_1p53_1p54_p2
public import BoussinesqBlowup.Original.Num.RealizedRows

/-!
# HB01234 (cells 0 to 4): Big landing chunk, `D ∈ [1.53, 1.54]`

The dressed Big over-tilt chunk `dchB_land_1p53_1p54`, `D ∈ [1.53, 1.54]`: its chain of pieces, the
statement that every piece passes `pCheckPiece`, and its `landOK` check and the W5 reading.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HB01234

/-- The chain of the Big landing chunk `D ∈ [1.53, 1.54]`: 13 pieces on `u ∈ [0, 1.54]`. -/
@[expose]
def db3_land_1p53_1p54 : List PieceCert := db3_land_1p53_1p54_p0 ++ db3_land_1p53_1p54_p1 ++ db3_land_1p53_1p54_p2

/-- Every piece of the Big landing chunk `D ∈ [1.53, 1.54]` passes `pCheckPiece`. -/
theorem db3_land_1p53_1p54_all : ∀ pc ∈ db3_land_1p53_1p54, pCheckPiece (otField3P hTab) dOmBig db3_land_1p53_1p54_P pc = true :=
  List.all_eq_true.1 (by simp only [db3_land_1p53_1p54, List.all_append, db3_land_1p53_1p54_p0_ok, db3_land_1p53_1p54_p1_ok, db3_land_1p53_1p54_p2_ok, Bool.and_self])

/-- The Big dressed over-tilt chunk `D ∈ [1.53, 1.54]` of HB01234 (cells 0 to 4). -/
@[expose]
def dchB_land_1p53_1p54 : ODChunk := ⟨(153 : ℚ) / 100, (77 : ℚ) / 50, db3_land_1p53_1p54_P, db3_init, dOmBig, db3_land_1p53_1p54, 1775499117094544384, ONE, 1152815690664598620⟩
/-- `landOK`: the landing ranges hold for `D ∈ [1.53, 1.54]`. -/
theorem dchB_land_1p53_1p54_land : dchB_land_1p53_1p54.landOK hTab = true := by decide +kernel
/-- The W5 reading holds for `D ∈ [1.53, 1.54]`. -/
theorem dchB_land_1p53_1p54_w5 : w5PReadOK hTab 0.0015 0.00175 0.0015 dchB_land_1p53_1p54.P dchB_land_1p53_1p54.pcs dchB_land_1p53_1p54.whi = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.HB01234
