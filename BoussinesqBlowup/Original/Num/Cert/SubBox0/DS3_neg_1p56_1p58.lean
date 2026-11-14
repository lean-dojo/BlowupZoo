/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_neg_1p56_1p58_p0
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DPreSmall

/-!
# Cell 0: Small negative chunk, `D ∈ [1.56, 1.58]`

The dressed Small over-tilt chunk `dchS_neg_1p56_1p58`, `D ∈ [1.56, 1.58]`: its chain of pieces, the
statement that every piece passes `pCheckPiece`, and its `negOK` check, a negative landing slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox0

/-- The chain of the Small negative chunk `D ∈ [1.56, 1.58]`: 7 pieces on `u ∈ [0, 1.58]`. -/
def ds3_neg_1p56_1p58 : List PieceCert := ds3_neg_1p56_1p58_p0

/-- Every piece of the Small negative chunk `D ∈ [1.56, 1.58]` passes `pCheckPiece`. -/
theorem ds3_neg_1p56_1p58_all : ∀ pc ∈ ds3_neg_1p56_1p58, pCheckPiece (otField3P hTab) dOmSmall ds3_neg_1p56_1p58_P pc = true :=
  List.all_eq_true.1 ds3_neg_1p56_1p58_p0_ok

/-- The Small dressed over-tilt chunk `D ∈ [1.56, 1.58]` of cell 0, for the negative cover. -/
@[expose]
def dchS_neg_1p56_1p58 : ODChunk := ⟨(39 : ℚ) / 25, (79 : ℚ) / 50, ds3_neg_1p56_1p58_P, ds3_init, dOmSmall, ds3_neg_1p56_1p58, 1821615977278818304, ONE, 1152614004807391362⟩
/-- `ODChunk.ok`: Small chunk `D ∈ [1.56, 1.58]` of SB0 launches from cell 0's crossing. -/
theorem dchS_neg_1p56_1p58_ok : dchS_neg_1p56_1p58.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `negOK`: the landing slope is negative for `D ∈ [1.56, 1.58]`. -/
theorem dchS_neg_1p56_1p58_neg : dchS_neg_1p56_1p58.negOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.SubBox0
