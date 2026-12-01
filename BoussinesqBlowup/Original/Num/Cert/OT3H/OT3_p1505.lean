/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_p1505_p0
public import BoussinesqBlowup.Original.Num.UndressedRows

/-!
# OT3H: chunk `ch_p1505`, `D ∈ [1.505, 1.51]`

The undressed over-tilt chunk `ch_p1505`, `D ∈ [1.505, 1.51]`, used by sub-box SB0 in the θ and
positive covers, with its check `posOK`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.OT3H

/-- The chain of OT3H chunk `ch_p1505`, `D ∈ [1.505, 1.51]`: 6 pieces on `u ∈ [0, 1.51]`. -/
@[expose] def ot3_p1505 : List PieceCert := ot3_p1505_p0

/-- Every piece of chunk `ch_p1505` passes `checkPiece` against `otField3F`. -/
theorem p1505_all : ∀ pc ∈ ot3_p1505, checkPiece (otField3F hTab) ot3_p1505_P pc = true :=
  List.all_eq_true.1 ot3_p1505_p0_ok

/-- The undressed over-tilt chunk `D ∈ [1.505, 1.51]`, used in the θ and positive covers. -/
@[expose]
def ch_p1505 : OTChunk := ⟨1.505, 1.51, ot3_p1505_P, ot3h_init, ot3_p1505, 1740911471956338944, ONE⟩
/-- `posOK`: the landing slope is positive for `D ∈ [1.505, 1.51]`. -/
theorem ch_p1505_pos : ch_p1505.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.OT3H
