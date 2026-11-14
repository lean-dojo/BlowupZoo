/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HS123.DS3_pos_1p15_1p4_p0
public import BoussinesqBlowup.Original.Num.DressedRows

/-!
# HS123 (cells 1 to 3): Small positive chunk, `D ∈ [1.15, 1.4]`

The dressed Small over-tilt chunk `dchS_pos_1p15_1p4`, `D ∈ [1.15, 1.4]`: its chain of pieces, the
statement that every piece passes `pCheckPiece`, and its `posOK` check, a positive landing slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HS123

/-- The chain of the Small positive chunk `D ∈ [1.15, 1.4]`: 10 pieces on `u ∈ [0, 1.4]`. -/
@[expose] def ds3_pos_1p15_1p4 : List PieceCert := ds3_pos_1p15_1p4_p0

/-- Every piece of the Small positive chunk `D ∈ [1.15, 1.4]` passes `pCheckPiece`. -/
theorem ds3_pos_1p15_1p4_all : ∀ pc ∈ ds3_pos_1p15_1p4, pCheckPiece (otField3P hTab) dOmSmall ds3_pos_1p15_1p4_P pc = true :=
  List.all_eq_true.1 ds3_pos_1p15_1p4_p0_ok

/-- The Small dressed over-tilt chunk `D ∈ [1.15, 1.4]` of HS123 (cells 1 to 3). -/
@[expose]
def dchS_pos_1p15_1p4 : ODChunk := ⟨(23 : ℚ) / 20, (7 : ℚ) / 5, ds3_pos_1p15_1p4_P, ds3_init, dOmSmall, ds3_pos_1p15_1p4, 1614090106449585767, ONE, 1152618490378483532⟩
/-- `posOK`: the landing slope is positive for `D ∈ [1.15, 1.4]`. -/
theorem dchS_pos_1p15_1p4_pos : dchS_pos_1p15_1p4.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.HS123
