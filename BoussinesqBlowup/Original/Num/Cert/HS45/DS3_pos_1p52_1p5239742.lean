/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HS45.DS3_pos_1p52_1p5239742_p0
public import BoussinesqBlowup.Original.Num.Cert.HS45.DS3_pos_1p52_1p5239742_p1
public import BoussinesqBlowup.Original.Num.Cert.HS45.DS3_pos_1p52_1p5239742_p2
public import BoussinesqBlowup.Original.Num.DressedRows

/-!
# HS45 (cells 4 and 5): Small positive chunk, about `D ∈ [1.52, 1.523974]`

The dressed Small over-tilt chunk `dchS_pos_1p52_1p5239742`, about `D ∈ [1.52, 1.523974]`: its chain
of pieces, the statement that every piece passes `pCheckPiece`, and its `posOK` check, a positive
landing slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HS45

/-- The chain of the Small positive chunk about `D ∈ [1.52, 1.523974]`: 14 pieces. -/
@[expose]
def ds3_pos_1p52_1p5239742 : List PieceCert := ds3_pos_1p52_1p5239742_p0 ++ ds3_pos_1p52_1p5239742_p1 ++ ds3_pos_1p52_1p5239742_p2

/-- Every piece of the Small positive chunk about `D ∈ [1.52, 1.523974]` passes `pCheckPiece`. -/
theorem ds3_pos_1p52_1p5239742_all : ∀ pc ∈ ds3_pos_1p52_1p5239742, pCheckPiece (otField3P hTab) dOmSmall ds3_pos_1p52_1p5239742_P pc = true :=
  List.all_eq_true.1 (by simp only [ds3_pos_1p52_1p5239742, List.all_append, ds3_pos_1p52_1p5239742_p0_ok, ds3_pos_1p52_1p5239742_p1_ok, ds3_pos_1p52_1p5239742_p2_ok, Bool.and_self])

/-- The Small dressed over-tilt chunk about `D ∈ [1.52, 1.523974]` of HS45 (cells 4 and 5). -/
@[expose]
def dchS_pos_1p52_1p5239742 : ODChunk := ⟨(38 : ℚ) / 25, (3272709665 : ℚ) / 2147483648, ds3_pos_1p52_1p5239742_P, ds3_init, dOmSmall, ds3_pos_1p52_1p5239742, 1757022622559764480, ONE, 1152866868808855349⟩
/-- `posOK`: the landing slope is positive for about `D ∈ [1.52, 1.523974]`. -/
theorem dchS_pos_1p52_1p5239742_pos : dchS_pos_1p52_1p5239742.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.HS45
