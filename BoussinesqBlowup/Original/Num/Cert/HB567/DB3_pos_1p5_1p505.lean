/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_pos_1p5_1p505_p0
public import BoussinesqBlowup.Original.Num.DressedRows

/-!
# HB567 (cells 5 to 7): Big positive chunk, `D ∈ [1.5, 1.505]`

The dressed Big over-tilt chunk `dchB_pos_1p5_1p505`, `D ∈ [1.5, 1.505]`: its chain of pieces, the
statement that every piece passes `pCheckPiece`, and its `posOK` check, a positive landing slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HB567

/-- The chain of the Big positive chunk `D ∈ [1.5, 1.505]`: 9 pieces on `u ∈ [0, 1.505]`. -/
@[expose] def db3_pos_1p5_1p505 : List PieceCert := db3_pos_1p5_1p505_p0

/-- Every piece of the Big positive chunk `D ∈ [1.5, 1.505]` passes `pCheckPiece`. -/
theorem db3_pos_1p5_1p505_all : ∀ pc ∈ db3_pos_1p5_1p505, pCheckPiece (otField3P hTab) dOmBig db3_pos_1p5_1p505_P pc = true :=
  List.all_eq_true.1 db3_pos_1p5_1p505_p0_ok

/-- The Big dressed over-tilt chunk `D ∈ [1.5, 1.505]` of HB567 (cells 5 to 7). -/
@[expose]
def dchB_pos_1p5_1p505 : ODChunk := ⟨(3 : ℚ) / 2, (301 : ℚ) / 200, db3_pos_1p5_1p505_P, db3_init, dOmBig, db3_pos_1p5_1p505, 1735146864433304699, ONE, 1152634726158371259⟩
/-- `posOK`: the landing slope is positive for `D ∈ [1.5, 1.505]`. -/
theorem dchB_pos_1p5_1p505_pos : dchB_pos_1p5_1p505.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.HB567
