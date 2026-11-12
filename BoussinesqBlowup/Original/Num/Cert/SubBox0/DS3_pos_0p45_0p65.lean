/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_pos_0p45_0p65_p0
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DPreSmall

/-!
# Cell 0: Small positive chunk, `D ∈ [0.45, 0.65]`

The dressed Small over-tilt chunk `dchS_pos_0p45_0p65`, `D ∈ [0.45, 0.65]`: its chain of pieces, the
statement that every piece passes `pCheckPiece`, and its `posOK` check, a positive landing slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox0

/-- The chain of the Small positive chunk `D ∈ [0.45, 0.65]`: 8 pieces on `u ∈ [0, 0.65]`. -/
def ds3_pos_0p45_0p65 : List PieceCert := ds3_pos_0p45_0p65_p0

/-- Every piece of the Small positive chunk `D ∈ [0.45, 0.65]` passes `pCheckPiece`. -/
theorem ds3_pos_0p45_0p65_all : ∀ pc ∈ ds3_pos_0p45_0p65, pCheckPiece (otField3P hTab) dOmSmall ds3_pos_0p45_0p65_P pc = true :=
  List.all_eq_true.1 ds3_pos_0p45_0p65_p0_ok

/-- The Small dressed over-tilt chunk `D ∈ [0.45, 0.65]` of cell 0, for the positive cover. -/
@[expose]
def dchS_pos_0p45_0p65 : ODChunk := ⟨(9 : ℚ) / 20, (13 : ℚ) / 20, ds3_pos_0p45_0p65_P, ds3_init, dOmSmall, ds3_pos_0p45_0p65, 749398977994450560, ONE, 1152621192499040239⟩
/-- `ODChunk.ok`: Small chunk `D ∈ [0.45, 0.65]` of SB0 launches from cell 0's crossing. -/
theorem dchS_pos_0p45_0p65_ok : dchS_pos_0p45_0p65.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `posOK`: the landing slope is positive for `D ∈ [0.45, 0.65]`. -/
theorem dchS_pos_0p45_0p65_pos : dchS_pos_0p45_0p65.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.SubBox0
