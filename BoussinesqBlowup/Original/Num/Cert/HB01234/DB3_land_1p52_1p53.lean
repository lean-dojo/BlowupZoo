/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HB01234.DB3_land_1p52_1p53_p0
public import BoussinesqBlowup.Original.Num.Cert.HB01234.DB3_land_1p52_1p53_p1
public import BoussinesqBlowup.Original.Num.Cert.HB01234.DB3_land_1p52_1p53_p2
public import BoussinesqBlowup.Original.Num.RealizedRows

/-!
# HB01234 (cells 0 to 4): Big landing chunk, `D ∈ [1.52, 1.53]`

The dressed Big over-tilt chunk `dchB_land_1p52_1p53`, `D ∈ [1.52, 1.53]`: its chain of pieces, the
statement that every piece passes `pCheckPiece`, and its `landOK` check and the W5 reading.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HB01234

/-- The chain of the Big landing chunk `D ∈ [1.52, 1.53]`: 14 pieces on `u ∈ [0, 1.53]`. -/
@[expose]
def db3_land_1p52_1p53 : List PieceCert := db3_land_1p52_1p53_p0 ++ db3_land_1p52_1p53_p1 ++ db3_land_1p52_1p53_p2

/-- Every piece of the Big landing chunk `D ∈ [1.52, 1.53]` passes `pCheckPiece`. -/
theorem db3_land_1p52_1p53_all : ∀ pc ∈ db3_land_1p52_1p53, pCheckPiece (otField3P hTab) dOmBig db3_land_1p52_1p53_P pc = true :=
  List.all_eq_true.1 (by simp only [db3_land_1p52_1p53, List.all_append, db3_land_1p52_1p53_p0_ok, db3_land_1p52_1p53_p1_ok, db3_land_1p52_1p53_p2_ok, Bool.and_self])

/-- The Big dressed over-tilt chunk `D ∈ [1.52, 1.53]` of HB01234 (cells 0 to 4). -/
@[expose]
def dchB_land_1p52_1p53 : ODChunk := ⟨(38 : ℚ) / 25, (153 : ℚ) / 100, db3_land_1p52_1p53_P, db3_init, dOmBig, db3_land_1p52_1p53, 1763969902048475904, ONE, 1152815690664590584⟩
/-- `landOK`: the landing ranges hold for `D ∈ [1.52, 1.53]`. -/
theorem dchB_land_1p52_1p53_land : dchB_land_1p52_1p53.landOK hTab = true := by decide +kernel
/-- The W5 reading holds for `D ∈ [1.52, 1.53]`. -/
theorem dchB_land_1p52_1p53_w5 : w5PReadOK hTab 0.0015 0.00175 0.0015 dchB_land_1p52_1p53.P dchB_land_1p52_1p53.pcs dchB_land_1p52_1p53.whi = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.HB01234
