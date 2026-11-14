/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DS3_theta_1p5359742_1p5479742_p0
public import BoussinesqBlowup.Original.Num.Cert.SubBox0.DPreSmall

/-!
# Cell 0: Small θ chunk, about `D ∈ [1.535974, 1.547974]`

The dressed Small over-tilt chunk `dchS_theta_1p5359742_1p5479742`, about
`D ∈ [1.535974, 1.547974]`: its chain of pieces, the statement that every piece passes
`pCheckPiece`, and no sign check (it serves the θ cover).
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox0

/-- The chain of the Small θ chunk about `D ∈ [1.535974, 1.547974]`: 9 pieces. -/
def ds3_theta_1p5359742_1p5479742 : List PieceCert := ds3_theta_1p5359742_1p5479742_p0

/-- Every piece of the Small θ chunk about `D ∈ [1.535974, 1.547974]` passes `pCheckPiece`. -/
theorem ds3_theta_1p5359742_1p5479742_all : ∀ pc ∈ ds3_theta_1p5359742_1p5479742, pCheckPiece (otField3P hTab) dOmSmall ds3_theta_1p5359742_1p5479742_P pc = true :=
  List.all_eq_true.1 ds3_theta_1p5359742_1p5479742_p0_ok

/-- The Small dressed over-tilt chunk about `D ∈ [1.535974, 1.547974]` of cell 0. -/
@[expose]
def dchS_theta_1p5359742_1p5479742 : ODChunk := ⟨(6596958937 : ℚ) / 4294967296, (6648498547 : ℚ) / 4294967296, ds3_theta_1p5359742_1p5479742_P, ds3_init, dOmSmall, ds3_theta_1p5359742_1p5479742, 1784692739179282432, ONE, 1152615797140491146⟩
/-- `ODChunk.ok` for this Small chunk, about `D ∈ [1.535974, 1.547974]`, against cell 0. -/
theorem dchS_theta_1p5359742_1p5479742_ok : dchS_theta_1p5359742_1p5479742.ok hTab cS (0.0008 : ℚ) (0.0002 : ℚ) = true := by
  decide +kernel

end BoussinesqBlowup.Num.Cert.SubBox0
