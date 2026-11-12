/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HB01234.DB3_pos_1p4_1p45_p0
public import BoussinesqBlowup.Original.Num.DressedRows

/-!
# HB01234 (cells 0 to 4): Big positive chunk, `D ∈ [1.4, 1.45]`

The dressed Big over-tilt chunk `dchB_pos_1p4_1p45`, `D ∈ [1.4, 1.45]`: its chain of pieces, the
statement that every piece passes `pCheckPiece`, and its `posOK` check, a positive landing slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HB01234

/-- The chain of the Big positive chunk `D ∈ [1.4, 1.45]`: 9 pieces on `u ∈ [0, 1.45]`. -/
@[expose] def db3_pos_1p4_1p45 : List PieceCert := db3_pos_1p4_1p45_p0

/-- Every piece of the Big positive chunk `D ∈ [1.4, 1.45]` passes `pCheckPiece`. -/
theorem db3_pos_1p4_1p45_all : ∀ pc ∈ db3_pos_1p4_1p45, pCheckPiece (otField3P hTab) dOmBig db3_pos_1p4_1p45_P pc = true :=
  List.all_eq_true.1 db3_pos_1p4_1p45_p0_ok

/-- The Big dressed over-tilt chunk `D ∈ [1.4, 1.45]` of HB01234 (cells 0 to 4). -/
@[expose]
def dchB_pos_1p4_1p45 : ODChunk := ⟨(7 : ℚ) / 5, (29 : ℚ) / 20, db3_pos_1p4_1p45_P, db3_init, dOmBig, db3_pos_1p4_1p45, 1671736181679928116, ONE, 1152615977363344464⟩
/-- `posOK`: the landing slope is positive for `D ∈ [1.4, 1.45]`. -/
theorem dchB_pos_1p4_1p45_pos : dchB_pos_1p4_1p45.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.HB01234
