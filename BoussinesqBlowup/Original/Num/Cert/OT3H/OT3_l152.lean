/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_l152_p0
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_l152_p1
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_l152_p2
public import BoussinesqBlowup.Original.Num.UndressedRows

/-!
# OT3H: chunk `ch_l152`, `D ∈ [1.52, 1.53]`

The undressed over-tilt chunk `ch_l152`, `D ∈ [1.52, 1.53]`, used by sub-box SB0 in the θ and
landing covers, with its check `landOK`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.OT3H

/-- The chain of OT3H chunk `ch_l152`, `D ∈ [1.52, 1.53]`: 6 pieces on `u ∈ [0, 1.53]`. -/
@[expose] def ot3_l152 : List PieceCert := ot3_l152_p0 ++ ot3_l152_p1 ++ ot3_l152_p2

/-- Every piece of chunk `ch_l152` passes `checkPiece` against `otField3F`. -/
theorem l152_all : ∀ pc ∈ ot3_l152, checkPiece (otField3F hTab) ot3_l152_P pc = true :=
  List.all_eq_true.1 (by simp only [ot3_l152, List.all_append, ot3_l152_p0_ok, ot3_l152_p1_ok, ot3_l152_p2_ok, Bool.and_self])

/-- The undressed over-tilt chunk `D ∈ [1.52, 1.53]`, used in the θ and landing covers. -/
@[expose]
def ch_l152 : OTChunk := ⟨1.52, 1.53, ot3_l152_P, ot3h_init, ot3_l152, 1763969902048475904, ONE⟩
/-- `landOK`: `C`, `Φ` and `β - 1` meet W3, W1, W9 for `D ∈ [1.52, 1.53]`. -/
theorem ch_l152_land : ch_l152.landOK hTab = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.OT3H
