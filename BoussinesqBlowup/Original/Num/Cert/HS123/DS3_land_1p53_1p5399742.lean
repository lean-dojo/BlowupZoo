/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HS123.DS3_land_1p53_1p5399742_p0
public import BoussinesqBlowup.Original.Num.Cert.HS123.DS3_land_1p53_1p5399742_p1
public import BoussinesqBlowup.Original.Num.Cert.HS123.DS3_land_1p53_1p5399742_p2
public import BoussinesqBlowup.Original.Num.RsW5Row

/-!
# HS123 (cells 1 to 3): Small landing chunk, about `D ∈ [1.53, 1.539974]`

The dressed Small over-tilt chunk `dchS_land_1p53_1p5399742`, about `D ∈ [1.53, 1.539974]`: its
chain of pieces, the statement that every piece passes `pCheckPiece`, and its `landOK` check and the
W5 reading.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HS123

/-- The chain of the Small landing chunk about `D ∈ [1.53, 1.539974]`: 10 pieces. -/
@[expose]
def ds3_land_1p53_1p5399742 : List PieceCert := ds3_land_1p53_1p5399742_p0 ++ ds3_land_1p53_1p5399742_p1 ++ ds3_land_1p53_1p5399742_p2

/-- Every piece of the Small landing chunk about `D ∈ [1.53, 1.539974]` passes `pCheckPiece`. -/
theorem ds3_land_1p53_1p5399742_all : ∀ pc ∈ ds3_land_1p53_1p5399742, pCheckPiece (otField3P hTab) dOmSmall ds3_land_1p53_1p5399742_P pc = true :=
  List.all_eq_true.1 (by simp only [ds3_land_1p53_1p5399742, List.all_append, ds3_land_1p53_1p5399742_p0_ok, ds3_land_1p53_1p5399742_p1_ok, ds3_land_1p53_1p5399742_p2_ok, Bool.and_self])

/-- The Small dressed over-tilt chunk about `D ∈ [1.53, 1.539974]` of HS123 (cells 1 to 3). -/
@[expose]
def dchS_land_1p53_1p5399742 : ODChunk := ⟨(153 : ℚ) / 100, (3307069403 : ℚ) / 2147483648, ds3_land_1p53_1p5399742_P, ds3_init, dOmSmall, ds3_land_1p53_1p5399742, 1775469366435905536, ONE, 1152815645639335889⟩
/-- `landOK`: the landing ranges hold for about `D ∈ [1.53, 1.539974]`. -/
theorem dchS_land_1p53_1p5399742_land : dchS_land_1p53_1p5399742.landOK hTab = true := by decide +kernel
/-- The W5 reading holds for about `D ∈ [1.53, 1.539974]`. -/
theorem dchS_land_1p53_1p5399742_w5 : rsW5ReadOK hTab dchS_land_1p53_1p5399742.P dchS_land_1p53_1p5399742.pcs dchS_land_1p53_1p5399742.whi = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.HS123
