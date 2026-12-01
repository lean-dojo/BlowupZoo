/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HS123.DS3_neg_1p56_1p58_p0
public import BoussinesqBlowup.Original.Num.DressedRows

/-!
# HS123 (cells 1 to 3): Small negative chunk, `D ∈ [1.56, 1.58]`

The dressed Small over-tilt chunk `dchS_neg_1p56_1p58`, `D ∈ [1.56, 1.58]`: its chain of pieces, the
statement that every piece passes `pCheckPiece`, and its `negOK` check, a negative landing slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HS123

/-- The chain of the Small negative chunk `D ∈ [1.56, 1.58]`: 7 pieces on `u ∈ [0, 1.58]`. -/
@[expose] def ds3_neg_1p56_1p58 : List PieceCert := ds3_neg_1p56_1p58_p0

/-- Every piece of the Small negative chunk `D ∈ [1.56, 1.58]` passes `pCheckPiece`. -/
theorem ds3_neg_1p56_1p58_all : ∀ pc ∈ ds3_neg_1p56_1p58, pCheckPiece (otField3P hTab) dOmSmall ds3_neg_1p56_1p58_P pc = true :=
  List.all_eq_true.1 ds3_neg_1p56_1p58_p0_ok

/-- The Small dressed over-tilt chunk `D ∈ [1.56, 1.58]` of HS123 (cells 1 to 3). -/
@[expose]
def dchS_neg_1p56_1p58 : ODChunk := ⟨(39 : ℚ) / 25, (79 : ℚ) / 50, ds3_neg_1p56_1p58_P, ds3_init, dOmSmall, ds3_neg_1p56_1p58, 1821615977278818304, ONE, 1152613923741993818⟩
/-- `negOK`: the landing slope is negative for `D ∈ [1.56, 1.58]`. -/
theorem dchS_neg_1p56_1p58_neg : dchS_neg_1p56_1p58.negOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.HS123
