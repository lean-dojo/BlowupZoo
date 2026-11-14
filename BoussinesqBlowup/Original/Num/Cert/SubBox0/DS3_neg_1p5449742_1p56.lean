/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_neg_1p5449742_1p56_p0
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DPreSmall

/-!
# Cell 0: Small negative chunk, about `D ∈ [1.544974, 1.56]`

The dressed Small over-tilt chunk `dchS_neg_1p5449742_1p56`, about `D ∈ [1.544974, 1.56]`: its chain
of pieces, the statement that every piece passes `pCheckPiece`, and its `negOK` check, a negative
landing slope.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox0

/-- The chain of the Small negative chunk about `D ∈ [1.544974, 1.56]`: 8 pieces. -/
def ds3_neg_1p5449742_1p56 : List PieceCert := ds3_neg_1p5449742_1p56_p0

/-- Every piece of the Small negative chunk about `D ∈ [1.544974, 1.56]` passes `pCheckPiece`. -/
theorem ds3_neg_1p5449742_1p56_all : ∀ pc ∈ ds3_neg_1p5449742_1p56, pCheckPiece (otField3P hTab) dOmSmall ds3_neg_1p5449742_1p56_P pc = true :=
  List.all_eq_true.1 ds3_neg_1p5449742_1p56_p0_ok

/-- The Small dressed over-tilt chunk about `D ∈ [1.544974, 1.56]` of cell 0. -/
@[expose]
def dchS_neg_1p5449742_1p56 : ODChunk := ⟨(7724871 : ℚ) / 5000000, (39 : ℚ) / 25, ds3_neg_1p5449742_1p56_P, ds3_init, dOmSmall, ds3_neg_1p5449742_1p56, 1798557547186681344, ONE, 1152624140859535229⟩
/-- `ODChunk.ok` for this Small chunk, about `D ∈ [1.544974, 1.56]`, against cell 0. -/
theorem dchS_neg_1p5449742_1p56_ok : dchS_neg_1p5449742_1p56.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

/-- `negOK`: the landing slope is negative for about `D ∈ [1.544974, 1.56]`. -/
theorem dchS_neg_1p5449742_1p56_neg : dchS_neg_1p5449742_1p56.negOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.SubBox0
