/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HS45.DS3_pos_1p515_1p52_p0
public import BoussinesqBlowup.Original.Num.DressedRows

/-!
# HS45 (cells 4 and 5): Small positive chunk, `D ∈ [1.515, 1.52]`

The dressed Small over-tilt chunk `dchS_pos_1p515_1p52`, `D ∈ [1.515, 1.52]`: its chain of pieces,
the statement that every piece passes `pCheckPiece`, and its `posOK` check, a positive landing
slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HS45

/-- The chain of the Small positive chunk `D ∈ [1.515, 1.52]`: 10 pieces on `u ∈ [0, 1.52]`. -/
@[expose] def ds3_pos_1p515_1p52 : List PieceCert := ds3_pos_1p515_1p52_p0

/-- Every piece of the Small positive chunk `D ∈ [1.515, 1.52]` passes `pCheckPiece`. -/
theorem ds3_pos_1p515_1p52_all : ∀ pc ∈ ds3_pos_1p515_1p52, pCheckPiece (otField3P hTab) dOmSmall ds3_pos_1p515_1p52_P pc = true :=
  List.all_eq_true.1 ds3_pos_1p515_1p52_p0_ok

/-- The Small dressed over-tilt chunk `D ∈ [1.515, 1.52]` of HS45 (cells 4 and 5). -/
@[expose]
def dchS_pos_1p515_1p52 : ODChunk := ⟨(303 : ℚ) / 200, (38 : ℚ) / 25, ds3_pos_1p515_1p52_P, ds3_init, dOmSmall, ds3_pos_1p515_1p52, 1752440687002407424, ONE, 1152818293457058775⟩
/-- `posOK`: the landing slope is positive for `D ∈ [1.515, 1.52]`. -/
theorem dchS_pos_1p515_1p52_pos : dchS_pos_1p515_1p52.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.HS45
