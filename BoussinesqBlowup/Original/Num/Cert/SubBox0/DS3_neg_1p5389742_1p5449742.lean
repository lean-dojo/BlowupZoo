/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_neg_1p5389742_1p5449742_p0
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_neg_1p5389742_1p5449742_p1
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DPreSmall

/-!
# Cell 0: Small negative chunk, about `D ∈ [1.538974, 1.544974]`

The dressed Small over-tilt chunk `dchS_neg_1p5389742_1p5449742`, about `D ∈ [1.538974, 1.544974]`:
its chain of pieces, the statement that every piece passes `pCheckPiece`, and its `negOK` check, a
negative landing slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox0

/-- The chain of the Small negative chunk about `D ∈ [1.538974, 1.544974]`: 9 pieces. -/
def ds3_neg_1p5389742_1p5449742 : List PieceCert := ds3_neg_1p5389742_1p5449742_p0 ++ ds3_neg_1p5389742_1p5449742_p1

/-- Every piece of this Small negative chunk passes `pCheckPiece` against `otField3P`. -/
theorem ds3_neg_1p5389742_1p5449742_all : ∀ pc ∈ ds3_neg_1p5389742_1p5449742, pCheckPiece (otField3P hTab) dOmSmall ds3_neg_1p5389742_1p5449742_P pc = true :=
  List.all_eq_true.1 (by simp only [ds3_neg_1p5389742_1p5449742, List.all_append, ds3_neg_1p5389742_1p5449742_p0_ok, ds3_neg_1p5389742_1p5449742_p1_ok, Bool.and_self])

/-- The Small dressed over-tilt chunk about `D ∈ [1.538974, 1.544974]` of cell 0. -/
@[expose]
def dchS_neg_1p5389742_1p5449742 : ODChunk := ⟨(7694871 : ℚ) / 5000000, (7724871 : ℚ) / 5000000, ds3_neg_1p5389742_1p5449742_P, ds3_init, dOmSmall, ds3_neg_1p5389742_1p5449742, 1781233979242759722, ONE, 1152815615908942620⟩
/-- `ODChunk.ok` for this Small chunk, about `D ∈ [1.538974, 1.544974]`, against cell 0. -/
theorem dchS_neg_1p5389742_1p5449742_ok : dchS_neg_1p5389742_1p5449742.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `negOK`: the landing slope is negative for about `D ∈ [1.538974, 1.544974]`. -/
theorem dchS_neg_1p5389742_1p5449742_neg : dchS_neg_1p5389742_1p5449742.negOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.SubBox0
