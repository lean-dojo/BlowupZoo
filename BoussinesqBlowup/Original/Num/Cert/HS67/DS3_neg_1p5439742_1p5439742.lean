/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_neg_1p5439742_1p5439742_p0
public import BoussinesqBlowup.Original.Num.Cert.HS67.DS3_neg_1p5439742_1p5439742_p1
public import BoussinesqBlowup.Original.Num.DressedRows

/-!
# HS67 (cells 6 and 7): Small negative chunk, about `D = 1.543974`

The dressed Small over-tilt chunk `dchS_neg_1p5439742_1p5439742`, about `D = 1.543974`: its chain of
pieces, the statement that every piece passes `pCheckPiece`, and its `negOK` check, a negative
landing slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HS67

/-- The chain of the Small negative chunk about `D = 1.543974`: 10 pieces. -/
@[expose]
def ds3_neg_1p5439742_1p5439742 : List PieceCert := ds3_neg_1p5439742_1p5439742_p0 ++ ds3_neg_1p5439742_1p5439742_p1

/-- Every piece of the Small negative chunk about `D = 1.543974` passes `pCheckPiece`. -/
theorem ds3_neg_1p5439742_1p5439742_all : ∀ pc ∈ ds3_neg_1p5439742_1p5439742, pCheckPiece (otField3P hTab) dOmSmall ds3_neg_1p5439742_1p5439742_P pc = true :=
  List.all_eq_true.1 (by simp only [ds3_neg_1p5439742_1p5439742, List.all_append, ds3_neg_1p5439742_1p5439742_p0_ok, ds3_neg_1p5439742_1p5439742_p1_ok, Bool.and_self])

/-- The Small dressed over-tilt chunk about `D = 1.543974` of HS67 (cells 6 and 7). -/
@[expose]
def dchS_neg_1p5439742_1p5439742 : ODChunk := ⟨(6631318675 : ℚ) / 4294967296, (6631318675 : ℚ) / 4294967296, ds3_neg_1p5439742_1p5439742_P, ds3_init, dOmSmall, ds3_neg_1p5439742_1p5439742, 1780081052404940800, ONE, 1152815611182163637⟩
/-- `negOK`: the landing slope is negative for about `D = 1.543974`. -/
theorem dchS_neg_1p5439742_1p5439742_neg : dchS_neg_1p5439742_1p5439742.negOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.HS67
