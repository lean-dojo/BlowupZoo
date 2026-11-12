/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HB01234.DB3_pos_1p15_1p4_p0
public import BoussinesqBlowup.Original.Num.DressedRows

/-!
# HB01234 (cells 0 to 4): Big positive chunk, `D ∈ [1.15, 1.4]`

The dressed Big over-tilt chunk `dchB_pos_1p15_1p4`, `D ∈ [1.15, 1.4]`: its chain of pieces, the
statement that every piece passes `pCheckPiece`, and its `posOK` check, a positive landing slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HB01234

/-- The chain of the Big positive chunk `D ∈ [1.15, 1.4]`: 9 pieces on `u ∈ [0, 1.4]`. -/
@[expose] def db3_pos_1p15_1p4 : List PieceCert := db3_pos_1p15_1p4_p0

/-- Every piece of the Big positive chunk `D ∈ [1.15, 1.4]` passes `pCheckPiece`. -/
theorem db3_pos_1p15_1p4_all : ∀ pc ∈ db3_pos_1p15_1p4, pCheckPiece (otField3P hTab) dOmBig db3_pos_1p15_1p4_P pc = true :=
  List.all_eq_true.1 db3_pos_1p15_1p4_p0_ok

/-- The Big dressed over-tilt chunk `D ∈ [1.15, 1.4]` of HB01234 (cells 0 to 4). -/
@[expose]
def dchB_pos_1p15_1p4 : ODChunk := ⟨(23 : ℚ) / 20, (7 : ℚ) / 5, db3_pos_1p15_1p4_P, db3_init, dOmBig, db3_pos_1p15_1p4, 1614090106449585767, ONE, 1152618679514580640⟩
/-- `posOK`: the landing slope is positive for `D ∈ [1.15, 1.4]`. -/
theorem dchB_pos_1p15_1p4_pos : dchB_pos_1p15_1p4.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.HB01234
