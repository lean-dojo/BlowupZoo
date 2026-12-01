/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_land_1p54_1p55_p0
public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_land_1p54_1p55_p1
public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_land_1p54_1p55_p2
public import BoussinesqBlowup.Original.Num.RealizedRows

/-!
# HB567 (cells 5 to 7): Big landing chunk, `D ∈ [1.54, 1.55]`

The dressed Big over-tilt chunk `dchB_land_1p54_1p55`, `D ∈ [1.54, 1.55]`: its chain of pieces, the
statement that every piece passes `pCheckPiece`, and its `landOK` check and the W5 reading.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HB567

/-- The chain of the Big landing chunk `D ∈ [1.54, 1.55]`: 16 pieces on `u ∈ [0, 1.55]`. -/
@[expose]
def db3_land_1p54_1p55 : List PieceCert := db3_land_1p54_1p55_p0 ++ db3_land_1p54_1p55_p1 ++ db3_land_1p54_1p55_p2

/-- Every piece of the Big landing chunk `D ∈ [1.54, 1.55]` passes `pCheckPiece`. -/
theorem db3_land_1p54_1p55_all : ∀ pc ∈ db3_land_1p54_1p55, pCheckPiece (otField3P hTab) dOmBig db3_land_1p54_1p55_P pc = true :=
  List.all_eq_true.1 (by simp only [db3_land_1p54_1p55, List.all_append, db3_land_1p54_1p55_p0_ok, db3_land_1p54_1p55_p1_ok, db3_land_1p54_1p55_p2_ok, Bool.and_self])

/-- The Big dressed over-tilt chunk `D ∈ [1.54, 1.55]` of HB567 (cells 5 to 7). -/
@[expose]
def dchB_land_1p54_1p55 : ODChunk := ⟨(77 : ℚ) / 50, (31 : ℚ) / 20, db3_land_1p54_1p55_P, db3_init, dOmBig, db3_land_1p54_1p55, 1787028332140612864, ONE, 1152815690664676623⟩
/-- `landOK`: the landing ranges hold for `D ∈ [1.54, 1.55]`. -/
theorem dchB_land_1p54_1p55_land : dchB_land_1p54_1p55.landOK hTab = true := by decide +kernel
/-- The W5 reading holds for `D ∈ [1.54, 1.55]`. -/
theorem dchB_land_1p54_1p55_w5 : w5PReadOK hTab 0.0015 0.00175 0.0015 dchB_land_1p54_1p55.P dchB_land_1p54_1p55.pcs dchB_land_1p54_1p55.whi = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.HB567
