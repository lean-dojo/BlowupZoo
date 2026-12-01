/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.HB01234.DB3_theta_1p5539742_1p5579742_p0
public import BoussinesqBlowup.Original.Num.DressedRows

/-!
# HB01234 (cells 0 to 4): Big θ chunk, about `D ∈ [1.553974, 1.557974]`

The dressed Big over-tilt chunk `dchB_theta_1p5539742_1p5579742`, about `D ∈ [1.553974, 1.557974]`:
its chain of pieces, the statement that every piece passes `pCheckPiece`, and no sign check (it
serves the θ cover).
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.HB01234

/-- The chain of the Big θ chunk about `D ∈ [1.553974, 1.557974]`: 10 pieces. -/
@[expose] def db3_theta_1p5539742_1p5579742 : List PieceCert := db3_theta_1p5539742_1p5579742_p0

/-- Every piece of the Big θ chunk about `D ∈ [1.553974, 1.557974]` passes `pCheckPiece`. -/
theorem db3_theta_1p5539742_1p5579742_all : ∀ pc ∈ db3_theta_1p5539742_1p5579742, pCheckPiece (otField3P hTab) dOmBig db3_theta_1p5539742_1p5579742_P pc = true :=
  List.all_eq_true.1 db3_theta_1p5539742_1p5579742_p0_ok

/-- The Big dressed over-tilt chunk about `D ∈ [1.553974, 1.557974]` of HB01234 (cells 0 to 4). -/
@[expose]
def dchB_theta_1p5539742_1p5579742 : ODChunk := ⟨(6674268347 : ℚ) / 4294967296, (1672862055 : ℚ) / 1073741824, db3_theta_1p5539742_1p5579742_P, db3_init, dOmBig, db3_theta_1p5539742_1p5579742, 1796221954236088320, ONE, 1152636925782909834⟩

end BoussinesqBlowup.Num.Cert.HB01234
