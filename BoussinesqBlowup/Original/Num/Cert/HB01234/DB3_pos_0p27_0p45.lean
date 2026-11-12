/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HB01234.DB3_pos_0p27_0p45_p0
public import BoussinesqBlowup.Original.Num.DressedRows

/-!
# HB01234 (cells 0 to 4): Big positive chunk, `D ∈ [0.27, 0.45]`

The dressed Big over-tilt chunk `dchB_pos_0p27_0p45`, `D ∈ [0.27, 0.45]`: its chain of pieces, the
statement that every piece passes `pCheckPiece`, and its `posOK` check, a positive landing slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HB01234

/-- The chain of the Big positive chunk `D ∈ [0.27, 0.45]`: 10 pieces on `u ∈ [0, 0.45]`. -/
@[expose] def db3_pos_0p27_0p45 : List PieceCert := db3_pos_0p27_0p45_p0

/-- Every piece of the Big positive chunk `D ∈ [0.27, 0.45]` passes `pCheckPiece`. -/
theorem db3_pos_0p27_0p45_all : ∀ pc ∈ db3_pos_0p27_0p45, pCheckPiece (otField3P hTab) dOmBig db3_pos_0p27_0p45_P pc = true :=
  List.all_eq_true.1 db3_pos_0p27_0p45_p0_ok

/-- The Big dressed over-tilt chunk `D ∈ [0.27, 0.45]` of HB01234 (cells 0 to 4). -/
@[expose]
def dchB_pos_0p27_0p45 : ODChunk := ⟨(27 : ℚ) / 100, (9 : ℚ) / 20, db3_pos_0p27_0p45_P, db3_init, dOmBig, db3_pos_0p27_0p45, 518814677073081152, ONE, 1152621381597246552⟩
/-- `posOK`: the landing slope is positive for `D ∈ [0.27, 0.45]`. -/
theorem dchB_pos_0p27_0p45_pos : dchB_pos_0p27_0p45.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.HB01234
