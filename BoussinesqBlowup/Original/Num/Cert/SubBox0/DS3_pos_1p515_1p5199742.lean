/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_pos_1p515_1p5199742_p0
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_pos_1p515_1p5199742_p1
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DPreSmall

/-!
# Cell 0: Small positive chunk, about `D ∈ [1.515, 1.519974]`

The dressed Small over-tilt chunk `dchS_pos_1p515_1p5199742`, about `D ∈ [1.515, 1.519974]`: its
chain of pieces, the statement that every piece passes `pCheckPiece`, and its `posOK` check, a
positive landing slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox0

/-- The chain of the Small positive chunk about `D ∈ [1.515, 1.519974]`: 11 pieces. -/
def ds3_pos_1p515_1p5199742 : List PieceCert := ds3_pos_1p515_1p5199742_p0 ++ ds3_pos_1p515_1p5199742_p1

/-- Every piece of the Small positive chunk about `D ∈ [1.515, 1.519974]` passes `pCheckPiece`. -/
theorem ds3_pos_1p515_1p5199742_all : ∀ pc ∈ ds3_pos_1p515_1p5199742, pCheckPiece (otField3P hTab) dOmSmall ds3_pos_1p515_1p5199742_P pc = true :=
  List.all_eq_true.1 (by simp only [ds3_pos_1p515_1p5199742, List.all_append, ds3_pos_1p515_1p5199742_p0_ok, ds3_pos_1p515_1p5199742_p1_ok, Bool.and_self])

/-- The Small dressed over-tilt chunk about `D ∈ [1.515, 1.519974]` of cell 0. -/
@[expose]
def dchS_pos_1p515_1p5199742 : ODChunk := ⟨(303 : ℚ) / 200, (6528239461 : ℚ) / 4294967296, ds3_pos_1p515_1p5199742_P, ds3_init, dOmSmall, ds3_pos_1p515_1p5199742, 1752410936590729216, ONE, 1152866871080982835⟩
/-- `ODChunk.ok` for this Small chunk, about `D ∈ [1.515, 1.519974]`, against cell 0. -/
theorem dchS_pos_1p515_1p5199742_ok : dchS_pos_1p515_1p5199742.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `posOK`: the landing slope is positive for about `D ∈ [1.515, 1.519974]`. -/
theorem dchS_pos_1p515_1p5199742_pos : dchS_pos_1p515_1p5199742.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.SubBox0
