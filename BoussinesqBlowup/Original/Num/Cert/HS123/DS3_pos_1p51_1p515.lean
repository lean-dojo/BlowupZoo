/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HS123.DS3_pos_1p51_1p515_p0
public import BoussinesqBlowup.Original.Num.DressedRows

/-!
# HS123 (cells 1 to 3): Small positive chunk, `D ∈ [1.51, 1.515]`

The dressed Small over-tilt chunk `dchS_pos_1p51_1p515`, `D ∈ [1.51, 1.515]`: its chain of pieces,
the statement that every piece passes `pCheckPiece`, and its `posOK` check, a positive landing
slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HS123

/-- The chain of the Small positive chunk `D ∈ [1.51, 1.515]`: 9 pieces on `u ∈ [0, 1.515]`. -/
@[expose] def ds3_pos_1p51_1p515 : List PieceCert := ds3_pos_1p51_1p515_p0

/-- Every piece of the Small positive chunk `D ∈ [1.51, 1.515]` passes `pCheckPiece`. -/
theorem ds3_pos_1p51_1p515_all : ∀ pc ∈ ds3_pos_1p51_1p515, pCheckPiece (otField3P hTab) dOmSmall ds3_pos_1p51_1p515_P pc = true :=
  List.all_eq_true.1 ds3_pos_1p51_1p515_p0_ok

/-- The Small dressed over-tilt chunk `D ∈ [1.51, 1.515]` of HS123 (cells 1 to 3). -/
@[expose]
def dchS_pos_1p51_1p515 : ODChunk := ⟨(151 : ℚ) / 100, (303 : ℚ) / 200, ds3_pos_1p51_1p515_P, ds3_init, dOmSmall, ds3_pos_1p51_1p515, 1746676079479373169, ONE, 1152624063004156499⟩
/-- `posOK`: the landing slope is positive for `D ∈ [1.51, 1.515]`. -/
theorem dchS_pos_1p51_1p515_pos : dchS_pos_1p51_1p515.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.HS123
