/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_pos_0p9_1p15_p0
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DPreSmall

/-!
# Cell 0: Small positive chunk, `D ∈ [0.9, 1.15]`

The dressed Small over-tilt chunk `dchS_pos_0p9_1p15`, `D ∈ [0.9, 1.15]`: its chain of pieces, the
statement that every piece passes `pCheckPiece`, and its `posOK` check, a positive landing slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox0

/-- The chain of the Small positive chunk `D ∈ [0.9, 1.15]`: 8 pieces on `u ∈ [0, 1.15]`. -/
def ds3_pos_0p9_1p15 : List PieceCert := ds3_pos_0p9_1p15_p0

/-- Every piece of the Small positive chunk `D ∈ [0.9, 1.15]` passes `pCheckPiece`. -/
theorem ds3_pos_0p9_1p15_all : ∀ pc ∈ ds3_pos_0p9_1p15, pCheckPiece (otField3P hTab) dOmSmall ds3_pos_0p9_1p15_P pc = true :=
  List.all_eq_true.1 ds3_pos_0p9_1p15_p0_ok

/-- The Small dressed over-tilt chunk `D ∈ [0.9, 1.15]` of cell 0, for the positive cover. -/
@[expose]
def dchS_pos_0p9_1p15 : ODChunk := ⟨(9 : ℚ) / 10, (23 : ℚ) / 20, ds3_pos_0p9_1p15_P, ds3_init, dOmSmall, ds3_pos_0p9_1p15, 1325859730297874023, ONE, 1152621192528184777⟩
/-- `ODChunk.ok`: Small chunk `D ∈ [0.9, 1.15]` of SB0 launches from cell 0's crossing. -/
theorem dchS_pos_0p9_1p15_ok : dchS_pos_0p9_1p15.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `posOK`: the landing slope is positive for `D ∈ [0.9, 1.15]`. -/
theorem dchS_pos_0p9_1p15_pos : dchS_pos_0p9_1p15.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.SubBox0
