/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_l153_p0
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_l153_p1
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_l153_p2
public import BoussinesqBlowup.Original.Num.UndressedRows

/-!
# OT3H: chunk `ch_l153`, `D ∈ [1.53, 1.54]`

The undressed over-tilt chunk `ch_l153`, `D ∈ [1.53, 1.54]`, used by sub-box SB0 in the θ and
landing covers, with its check `landOK`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.OT3H

/-- The chain of OT3H chunk `ch_l153`, `D ∈ [1.53, 1.54]`: 6 pieces on `u ∈ [0, 1.54]`. -/
@[expose] def ot3_l153 : List PieceCert := ot3_l153_p0 ++ ot3_l153_p1 ++ ot3_l153_p2

/-- Every piece of chunk `ch_l153` passes `checkPiece` against `otField3F`. -/
theorem l153_all : ∀ pc ∈ ot3_l153, checkPiece (otField3F hTab) ot3_l153_P pc = true :=
  List.all_eq_true.1 (by simp only [ot3_l153, List.all_append, ot3_l153_p0_ok, ot3_l153_p1_ok, ot3_l153_p2_ok, Bool.and_self])

/-- The undressed over-tilt chunk `D ∈ [1.53, 1.54]`, used in the θ and landing covers. -/
@[expose]
def ch_l153 : OTChunk := ⟨1.53, 1.54, ot3_l153_P, ot3h_init, ot3_l153, 1775499117094544384, ONE⟩
/-- `landOK`: `C`, `Φ` and `β - 1` meet W3, W1, W9 for `D ∈ [1.53, 1.54]`. -/
theorem ch_l153_land : ch_l153.landOK hTab = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.OT3H
