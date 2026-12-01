/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HB01234.DB3_neg_1p5539742_1p5539742_p0
public import BoussinesqBlowup.Original.Num.Cert.HB01234.DB3_neg_1p5539742_1p5539742_p1
public import BoussinesqBlowup.Original.Num.DressedRows

/-!
# HB01234 (cells 0 to 4): Big negative chunk, about `D = 1.553974`

The dressed Big over-tilt chunk `dchB_neg_1p5539742_1p5539742`, about `D = 1.553974`: its chain of
pieces, the statement that every piece passes `pCheckPiece`, and its `negOK` check, a negative
landing slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HB01234

/-- The chain of the Big negative chunk about `D = 1.553974`: 10 pieces. -/
@[expose]
def db3_neg_1p5539742_1p5539742 : List PieceCert := db3_neg_1p5539742_1p5539742_p0 ++ db3_neg_1p5539742_1p5539742_p1

/-- Every piece of the Big negative chunk about `D = 1.553974` passes `pCheckPiece`. -/
theorem db3_neg_1p5539742_1p5539742_all : ∀ pc ∈ db3_neg_1p5539742_1p5539742, pCheckPiece (otField3P hTab) dOmBig db3_neg_1p5539742_1p5539742_P pc = true :=
  List.all_eq_true.1 (by simp only [db3_neg_1p5539742_1p5539742, List.all_append, db3_neg_1p5539742_1p5539742_p0_ok, db3_neg_1p5539742_1p5539742_p1_ok, Bool.and_self])

/-- The Big dressed over-tilt chunk about `D = 1.553974` of HB01234 (cells 0 to 4). -/
@[expose]
def dchB_neg_1p5539742_1p5539742 : ODChunk := ⟨(6674268347 : ℚ) / 4294967296, (6674268347 : ℚ) / 4294967296, db3_neg_1p5539742_1p5539742_P, db3_init, dOmBig, db3_neg_1p5539742_1p5539742, 1791610267193311232, ONE, 1152820944951035690⟩
/-- `negOK`: the landing slope is negative for about `D = 1.553974`. -/
theorem dchB_neg_1p5539742_1p5539742_neg : dchB_neg_1p5539742_1p5539742.negOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.HB01234
