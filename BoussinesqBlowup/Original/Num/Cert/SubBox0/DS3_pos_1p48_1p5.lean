/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_pos_1p48_1p5_p0
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DPreSmall

/-!
# Cell 0: Small positive chunk, `D ∈ [1.48, 1.5]`

The dressed Small over-tilt chunk `dchS_pos_1p48_1p5`, `D ∈ [1.48, 1.5]`: its chain of pieces, the
statement that every piece passes `pCheckPiece`, and its `posOK` check, a positive landing slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox0

/-- The chain of the Small positive chunk `D ∈ [1.48, 1.5]`: 7 pieces on `u ∈ [0, 1.5]`. -/
def ds3_pos_1p48_1p5 : List PieceCert := ds3_pos_1p48_1p5_p0

/-- Every piece of the Small positive chunk `D ∈ [1.48, 1.5]` passes `pCheckPiece`. -/
theorem ds3_pos_1p48_1p5_all : ∀ pc ∈ ds3_pos_1p48_1p5, pCheckPiece (otField3P hTab) dOmSmall ds3_pos_1p48_1p5_P pc = true :=
  List.all_eq_true.1 ds3_pos_1p48_1p5_p0_ok

/-- The Small dressed over-tilt chunk `D ∈ [1.48, 1.5]` of cell 0, for the positive cover. -/
@[expose]
def dchS_pos_1p48_1p5 : ODChunk := ⟨(37 : ℚ) / 25, (3 : ℚ) / 2, ds3_pos_1p48_1p5_P, ds3_init, dOmSmall, ds3_pos_1p48_1p5, 1729382256910270464, ONE, 1152613923741873807⟩
/-- `ODChunk.ok`: Small chunk `D ∈ [1.48, 1.5]` of SB0 launches from cell 0's crossing. -/
theorem dchS_pos_1p48_1p5_ok : dchS_pos_1p48_1p5.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `posOK`: the landing slope is positive for `D ∈ [1.48, 1.5]`. -/
theorem dchS_pos_1p48_1p5_pos : dchS_pos_1p48_1p5.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.SubBox0
