/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_pos_1p505_1p5099742_p0
public import BoussinesqBlowup.Original.Num.Cert.HB567.DB3_pos_1p505_1p5099742_p1
public import BoussinesqBlowup.Original.Num.DressedRows

/-!
# HB567 (cells 5 to 7): Big positive chunk, about `D ∈ [1.505, 1.509974]`

The dressed Big over-tilt chunk `dchB_pos_1p505_1p5099742`, about `D ∈ [1.505, 1.509974]`: its chain
of pieces, the statement that every piece passes `pCheckPiece`, and its `posOK` check, a positive
landing slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HB567

/-- The chain of the Big positive chunk about `D ∈ [1.505, 1.509974]`: 10 pieces. -/
@[expose]
def db3_pos_1p505_1p5099742 : List PieceCert := db3_pos_1p505_1p5099742_p0 ++ db3_pos_1p505_1p5099742_p1

/-- Every piece of the Big positive chunk about `D ∈ [1.505, 1.509974]` passes `pCheckPiece`. -/
theorem db3_pos_1p505_1p5099742_all : ∀ pc ∈ db3_pos_1p505_1p5099742, pCheckPiece (otField3P hTab) dOmBig db3_pos_1p505_1p5099742_P pc = true :=
  List.all_eq_true.1 (by simp only [db3_pos_1p505_1p5099742, List.all_append, db3_pos_1p505_1p5099742_p0_ok, db3_pos_1p505_1p5099742_p1_ok, Bool.and_self])

/-- The Big dressed over-tilt chunk about `D ∈ [1.505, 1.509974]` of HB567 (cells 5 to 7). -/
@[expose]
def dchB_pos_1p505_1p5099742 : ODChunk := ⟨(301 : ℚ) / 200, (1621322447 : ℚ) / 1073741824, db3_pos_1p505_1p5099742_P, db3_init, dOmBig, db3_pos_1p505_1p5099742, 1740881721533923328, ONE, 1152820943143467336⟩
/-- `posOK`: the landing slope is positive for about `D ∈ [1.505, 1.509974]`. -/
theorem dchB_pos_1p505_1p5099742_pos : dchB_pos_1p505_1p5099742.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.HB567
