/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_neg_1p5369742_1p5389742_p0
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_neg_1p5369742_1p5389742_p1
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DPreSmall

/-!
# Cell 0: Small negative chunk, about `D ∈ [1.536974, 1.538974]`

The dressed Small over-tilt chunk `dchS_neg_1p5369742_1p5389742`, about `D ∈ [1.536974, 1.538974]`:
its chain of pieces, the statement that every piece passes `pCheckPiece`, and its `negOK` check, a
negative landing slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox0

/-- The chain of the Small negative chunk about `D ∈ [1.536974, 1.538974]`: 11 pieces. -/
def ds3_neg_1p5369742_1p5389742 : List PieceCert := ds3_neg_1p5369742_1p5389742_p0 ++ ds3_neg_1p5369742_1p5389742_p1

/-- Every piece of this Small negative chunk passes `pCheckPiece` against `otField3P`. -/
theorem ds3_neg_1p5369742_1p5389742_all : ∀ pc ∈ ds3_neg_1p5369742_1p5389742, pCheckPiece (otField3P hTab) dOmSmall ds3_neg_1p5369742_1p5389742_P pc = true :=
  List.all_eq_true.1 (by simp only [ds3_neg_1p5369742_1p5389742, List.all_append, ds3_neg_1p5369742_1p5389742_p0_ok, ds3_neg_1p5369742_1p5389742_p1_ok, Bool.and_self])

/-- The Small dressed over-tilt chunk about `D ∈ [1.536974, 1.538974]` of cell 0. -/
@[expose]
def dchS_neg_1p5369742_1p5389742 : ODChunk := ⟨(7684871 : ℚ) / 5000000, (7694871 : ℚ) / 5000000, ds3_neg_1p5369742_1p5389742_P, ds3_init, dOmSmall, ds3_neg_1p5369742_1p5389742, 1774316450215118640, ONE, 1152816672291485476⟩
/-- `ODChunk.ok` for this Small chunk, about `D ∈ [1.536974, 1.538974]`, against cell 0. -/
theorem dchS_neg_1p5369742_1p5389742_ok : dchS_neg_1p5369742_1p5389742.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `negOK`: the landing slope is negative for about `D ∈ [1.536974, 1.538974]`. -/
theorem dchS_neg_1p5369742_1p5389742_neg : dchS_neg_1p5369742_1p5389742.negOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.SubBox0
