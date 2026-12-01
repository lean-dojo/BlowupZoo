/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_neg_1p5579742_1p5579742_p0
public import BoussinesqBlowup.Original.Num.DressedRows

/-!
# HB567 (cells 5 to 7): Big negative chunk, about `D = 1.557974`

The dressed Big over-tilt chunk `dchB_neg_1p5579742_1p5579742`, about `D = 1.557974`: its chain of
pieces, the statement that every piece passes `pCheckPiece`, and its `negOK` check, a negative
landing slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HB567

/-- The chain of the Big negative chunk about `D = 1.557974`: 9 pieces. -/
@[expose] def db3_neg_1p5579742_1p5579742 : List PieceCert := db3_neg_1p5579742_1p5579742_p0

/-- Every piece of the Big negative chunk about `D = 1.557974` passes `pCheckPiece`. -/
theorem db3_neg_1p5579742_1p5579742_all : ∀ pc ∈ db3_neg_1p5579742_1p5579742, pCheckPiece (otField3P hTab) dOmBig db3_neg_1p5579742_1p5579742_P pc = true :=
  List.all_eq_true.1 db3_neg_1p5579742_1p5579742_p0_ok

/-- The Big dressed over-tilt chunk about `D = 1.557974` of HB567 (cells 5 to 7). -/
@[expose]
def dchB_neg_1p5579742_1p5579742 : ODChunk := ⟨(836431027 : ℚ) / 536870912, (836431027 : ℚ) / 536870912, db3_neg_1p5579742_1p5579742_P, db3_init, dOmBig, db3_neg_1p5579742_1p5579742, 1796221953162346496, ONE, 1152820959264591087⟩
/-- `negOK`: the landing slope is negative for about `D = 1.557974`. -/
theorem dchB_neg_1p5579742_1p5579742_neg : dchB_neg_1p5579742_1p5579742.negOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.HB567
