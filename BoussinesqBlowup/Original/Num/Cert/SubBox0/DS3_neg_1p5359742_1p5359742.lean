/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_neg_1p5359742_1p5359742_p0
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_neg_1p5359742_1p5359742_p1
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_neg_1p5359742_1p5359742_p2
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DPreSmall

/-!
# Cell 0: Small negative chunk, about `D = 1.535974`

The dressed Small over-tilt chunk `dchS_neg_1p5359742_1p5359742`, about `D = 1.535974`: its chain of
pieces, the statement that every piece passes `pCheckPiece`, and its `negOK` check, a negative
landing slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox0

/-- The chain of the Small negative chunk about `D = 1.535974`: 13 pieces. -/
def ds3_neg_1p5359742_1p5359742 : List PieceCert := ds3_neg_1p5359742_1p5359742_p0 ++ ds3_neg_1p5359742_1p5359742_p1 ++ ds3_neg_1p5359742_1p5359742_p2

/-- Every piece of the Small negative chunk about `D = 1.535974` passes `pCheckPiece`. -/
theorem ds3_neg_1p5359742_1p5359742_all : ∀ pc ∈ ds3_neg_1p5359742_1p5359742, pCheckPiece (otField3P hTab) dOmSmall ds3_neg_1p5359742_1p5359742_P pc = true :=
  List.all_eq_true.1 (by simp only [ds3_neg_1p5359742_1p5359742, List.all_append, ds3_neg_1p5359742_1p5359742_p0_ok, ds3_neg_1p5359742_1p5359742_p1_ok, ds3_neg_1p5359742_1p5359742_p2_ok, Bool.and_self])

/-- The Small dressed over-tilt chunk about `D = 1.535974` of cell 0, for the negative cover. -/
@[expose]
def dchS_neg_1p5359742_1p5359742 : ODChunk := ⟨(6596958937 : ℚ) / 4294967296, (6596958937 : ℚ) / 4294967296, ds3_neg_1p5359742_1p5359742_P, ds3_init, dOmSmall, ds3_neg_1p5359742_1p5359742, 1770857680466870272, ONE, 1152866201191059805⟩
/-- `ODChunk.ok`: Small chunk about `D = 1.535974` of SB0 launches from cell 0's crossing. -/
theorem dchS_neg_1p5359742_1p5359742_ok : dchS_neg_1p5359742_1p5359742.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `negOK`: the landing slope is negative for about `D = 1.535974`. -/
theorem dchS_neg_1p5359742_1p5359742_neg : dchS_neg_1p5359742_1p5359742.negOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.SubBox0
