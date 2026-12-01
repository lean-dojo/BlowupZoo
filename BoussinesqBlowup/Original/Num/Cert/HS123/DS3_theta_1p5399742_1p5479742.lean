/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HS123.DS3_theta_1p5399742_1p5479742_p0
public import BoussinesqBlowup.Original.Num.DressedRows

/-!
# HS123 (cells 1 to 3): Small θ chunk, about `D ∈ [1.539974, 1.547974]`

The dressed Small over-tilt chunk `dchS_theta_1p5399742_1p5479742`, about
`D ∈ [1.539974, 1.547974]`: its chain of pieces, the statement that every piece passes
`pCheckPiece`, and no sign check (it serves the θ cover).
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HS123

/-- The chain of the Small θ chunk about `D ∈ [1.539974, 1.547974]`: 9 pieces. -/
@[expose] def ds3_theta_1p5399742_1p5479742 : List PieceCert := ds3_theta_1p5399742_1p5479742_p0

/-- Every piece of the Small θ chunk about `D ∈ [1.539974, 1.547974]` passes `pCheckPiece`. -/
theorem ds3_theta_1p5399742_1p5479742_all : ∀ pc ∈ ds3_theta_1p5399742_1p5479742, pCheckPiece (otField3P hTab) dOmSmall ds3_theta_1p5399742_1p5479742_P pc = true :=
  List.all_eq_true.1 ds3_theta_1p5399742_1p5479742_p0_ok

/-- The Small dressed over-tilt chunk about `D ∈ [1.539974, 1.547974]` of HS123 (cells 1 to 3). -/
@[expose]
def dchS_theta_1p5399742_1p5479742 : ODChunk := ⟨(3307069403 : ℚ) / 2147483648, (6648498547 : ℚ) / 4294967296, ds3_theta_1p5399742_1p5479742_P, ds3_init, dOmSmall, ds3_theta_1p5399742_1p5479742, 1784692739179282432, ONE, 1152615797139756148⟩

end BoussinesqBlowup.Num.Cert.HS123
