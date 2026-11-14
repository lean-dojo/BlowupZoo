/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HS123.DS3_neg_1p5399742_1p5399742_p0
public import BoussinesqBlowup.Original.Num.Cert.HS123.DS3_neg_1p5399742_1p5399742_p1
public import BoussinesqBlowup.Original.Num.DressedRows

/-!
# HS123 (cells 1 to 3): Small negative chunk, about `D = 1.539974`

The dressed Small over-tilt chunk `dchS_neg_1p5399742_1p5399742`, about `D = 1.539974`: its chain of
pieces, the statement that every piece passes `pCheckPiece`, and its `negOK` check, a negative
landing slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HS123

/-- The chain of the Small negative chunk about `D = 1.539974`: 10 pieces. -/
@[expose]
def ds3_neg_1p5399742_1p5399742 : List PieceCert := ds3_neg_1p5399742_1p5399742_p0 ++ ds3_neg_1p5399742_1p5399742_p1

/-- Every piece of the Small negative chunk about `D = 1.539974` passes `pCheckPiece`. -/
theorem ds3_neg_1p5399742_1p5399742_all : ∀ pc ∈ ds3_neg_1p5399742_1p5399742, pCheckPiece (otField3P hTab) dOmSmall ds3_neg_1p5399742_1p5399742_P pc = true :=
  List.all_eq_true.1 (by simp only [ds3_neg_1p5399742_1p5399742, List.all_append, ds3_neg_1p5399742_1p5399742_p0_ok, ds3_neg_1p5399742_1p5399742_p1_ok, Bool.and_self])

/-- The Small dressed over-tilt chunk about `D = 1.539974` of HS123 (cells 1 to 3). -/
@[expose]
def dchS_neg_1p5399742_1p5399742 : ODChunk := ⟨(3307069403 : ℚ) / 2147483648, (3307069403 : ℚ) / 2147483648, ds3_neg_1p5399742_1p5399742_P, ds3_init, dOmSmall, ds3_neg_1p5399742_1p5399742, 1775469366435905536, ONE, 1152815603081775801⟩
/-- `negOK`: the landing slope is negative for about `D = 1.539974`. -/
theorem dchS_neg_1p5399742_1p5399742_neg : dchS_neg_1p5399742_1p5399742.negOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.HS123
