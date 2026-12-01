/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_land_1p55_1p5579742_p0
public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_land_1p55_1p5579742_p1
public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_land_1p55_1p5579742_p2
public import BoussinesqBlowup.Original.Num.RealizedRows

/-!
# HB567 (cells 5 to 7): Big landing chunk, about `D ∈ [1.55, 1.557974]`

The dressed Big over-tilt chunk `dchB_land_1p55_1p5579742`, about `D ∈ [1.55, 1.557974]`: its chain
of pieces, the statement that every piece passes `pCheckPiece`, and its `landOK` check and the W5
reading.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HB567

/-- The chain of the Big landing chunk about `D ∈ [1.55, 1.557974]`: 11 pieces. -/
@[expose]
def db3_land_1p55_1p5579742 : List PieceCert := db3_land_1p55_1p5579742_p0 ++ db3_land_1p55_1p5579742_p1 ++ db3_land_1p55_1p5579742_p2

/-- Every piece of the Big landing chunk about `D ∈ [1.55, 1.557974]` passes `pCheckPiece`. -/
theorem db3_land_1p55_1p5579742_all : ∀ pc ∈ db3_land_1p55_1p5579742, pCheckPiece (otField3P hTab) dOmBig db3_land_1p55_1p5579742_P pc = true :=
  List.all_eq_true.1 (by simp only [db3_land_1p55_1p5579742, List.all_append, db3_land_1p55_1p5579742_p0_ok, db3_land_1p55_1p5579742_p1_ok, db3_land_1p55_1p5579742_p2_ok, Bool.and_self])

/-- The Big dressed over-tilt chunk about `D ∈ [1.55, 1.557974]` of HB567 (cells 5 to 7). -/
@[expose]
def dchB_land_1p55_1p5579742 : ODChunk := ⟨(31 : ℚ) / 20, (836431027 : ℚ) / 536870912, db3_land_1p55_1p5579742_P, db3_init, dOmBig, db3_land_1p55_1p5579742, 1796221953162346496, ONE, 1152820975451059945⟩
/-- `landOK`: the landing ranges hold for about `D ∈ [1.55, 1.557974]`. -/
theorem dchB_land_1p55_1p5579742_land : dchB_land_1p55_1p5579742.landOK hTab = true := by decide +kernel
/-- The W5 reading holds for about `D ∈ [1.55, 1.557974]`. -/
theorem dchB_land_1p55_1p5579742_w5 : w5PReadOK hTab 0.0015 0.00175 0.0015 dchB_land_1p55_1p5579742.P dchB_land_1p55_1p5579742.pcs dchB_land_1p55_1p5579742.whi = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.HB567
