/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HB01234.DB3_land_1p5059742_1p51_p0
public import BoussinesqBlowup.Original.Num.Cert.HB01234.DB3_land_1p5059742_1p51_p1
public import BoussinesqBlowup.Original.Num.Cert.HB01234.DB3_land_1p5059742_1p51_p2
public import BoussinesqBlowup.Original.Num.RealizedRows

/-!
# HB01234 (cells 0 to 4): Big landing chunk, about `D ∈ [1.505974, 1.51]`

The dressed Big over-tilt chunk `dchB_land_1p5059742_1p51`, about `D ∈ [1.505974, 1.51]`: its chain
of pieces, the statement that every piece passes `pCheckPiece`, and its `landOK` check and the W5
reading.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HB01234

/-- The chain of the Big landing chunk about `D ∈ [1.505974, 1.51]`: 11 pieces. -/
@[expose]
def db3_land_1p5059742_1p51 : List PieceCert := db3_land_1p5059742_1p51_p0 ++ db3_land_1p5059742_1p51_p1 ++ db3_land_1p5059742_1p51_p2

/-- Every piece of the Big landing chunk about `D ∈ [1.505974, 1.51]` passes `pCheckPiece`. -/
theorem db3_land_1p5059742_1p51_all : ∀ pc ∈ db3_land_1p5059742_1p51, pCheckPiece (otField3P hTab) dOmBig db3_land_1p5059742_1p51_P pc = true :=
  List.all_eq_true.1 (by simp only [db3_land_1p5059742_1p51, List.all_append, db3_land_1p5059742_1p51_p0_ok, db3_land_1p5059742_1p51_p1_ok, db3_land_1p5059742_1p51_p2_ok, Bool.and_self])

/-- The Big dressed over-tilt chunk about `D ∈ [1.505974, 1.51]` of HB01234 (cells 0 to 4). -/
@[expose]
def dchB_land_1p5059742_1p51 : ODChunk := ⟨(6468109919 : ℚ) / 4294967296, (151 : ℚ) / 100, db3_land_1p5059742_1p51_P, db3_init, dOmBig, db3_land_1p5059742_1p51, 1740911471956338944, ONE, 1152820973393947294⟩
/-- `landOK`: the landing ranges hold for about `D ∈ [1.505974, 1.51]`. -/
theorem dchB_land_1p5059742_1p51_land : dchB_land_1p5059742_1p51.landOK hTab = true := by decide +kernel
/-- The W5 reading holds for about `D ∈ [1.505974, 1.51]`. -/
theorem dchB_land_1p5059742_1p51_w5 : w5PReadOK hTab 0.0015 0.00175 0.0015 dchB_land_1p5059742_1p51.P dchB_land_1p5059742_1p51.pcs dchB_land_1p5059742_1p51.whi = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.HB01234
