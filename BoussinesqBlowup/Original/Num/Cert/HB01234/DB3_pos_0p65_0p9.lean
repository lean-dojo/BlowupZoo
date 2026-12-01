/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HB01234.DB3_pos_0p65_0p9_p0
public import BoussinesqBlowup.Original.Num.DressedRows

/-!
# HB01234 (cells 0 to 4): Big positive chunk, `D ∈ [0.65, 0.9]`

The dressed Big over-tilt chunk `dchB_pos_0p65_0p9`, `D ∈ [0.65, 0.9]`: its chain of pieces, the
statement that every piece passes `pCheckPiece`, and its `posOK` check, a positive landing slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HB01234

/-- The chain of the Big positive chunk `D ∈ [0.65, 0.9]`: 12 pieces on `u ∈ [0, 0.9]`. -/
@[expose] def db3_pos_0p65_0p9 : List PieceCert := db3_pos_0p65_0p9_p0

/-- Every piece of the Big positive chunk `D ∈ [0.65, 0.9]` passes `pCheckPiece`. -/
theorem db3_pos_0p65_0p9_all : ∀ pc ∈ db3_pos_0p65_0p9, pCheckPiece (otField3P hTab) dOmBig db3_pos_0p65_0p9_P pc = true :=
  List.all_eq_true.1 db3_pos_0p65_0p9_p0_ok

/-- The Big dressed over-tilt chunk `D ∈ [0.65, 0.9]` of HB01234 (cells 0 to 4). -/
@[expose]
def dchB_pos_0p65_0p9 : ODChunk := ⟨(13 : ℚ) / 20, (9 : ℚ) / 10, db3_pos_0p65_0p9_P, db3_init, dOmBig, db3_pos_0p65_0p9, 1037629354146162304, ONE, 1152621381652396334⟩
/-- `posOK`: the landing slope is positive for `D ∈ [0.65, 0.9]`. -/
theorem dchB_pos_0p65_0p9_pos : dchB_pos_0p65_0p9.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.HB01234
