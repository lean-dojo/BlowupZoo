/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.FlatStepTableData
public import BoussinesqBlowup.Original.Num.Cert.OT3H.OT3_Params
public import BoussinesqBlowup.Original.Num.UndressedRows

/-!
# OT3H: chunk `ch_i05`, `D ∈ [0.016, 0.032]`

The undressed over-tilt chunk `ch_i05`, `D ∈ [0.016, 0.032]` and its pieces, used by sub-box SB0
in the θ and positive covers, with its check `posOK`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.OT3H

/-- OT3H pieces of chunk `ch_i05`, `D ∈ [0.016, 0.032]`, part 0: 1 piece on `u ∈ [0, 0.032]`. -/
@[expose] def ot3_i05_p0 : List PieceCert := [
  { u0 := 0, len := 36893488147419104,
    lo := #[[1152883072404104064, 1612066018942462720, 575273165446584512, 392914960869474, (-8002244308471678)],
           [1614371836946145536, 1150565860435248768, (-1862616532495521), 127721336977970592, (-2662048935623168512)],
           [337966538717568768, (-110653698381014944), (-639610115114313216), (-425067863321351680), 2774143382996558848]],
    hi := #[[1152921505759769600, 1625004712257795328, 577627137799223424, 386718449480671, (-7868431114196776)],
           [1622698844603795456, 1155273525680581632, (-1838065291671293), 125982747998049424, (-2623726935981749760)],
           [341001125884819584, (-89288730654468736), (-635537655075885952), (-416365572522495616), 2741263920291423232]],
    cuts := [0, 30984765436308825, 36893488147419104] }]

/-- The kernel checks this piece with `checkPiece` against `otField3F`. -/
theorem ot3_i05_p0_ok : ot3_i05_p0.all (checkPiece (otField3F hTab) ot3_i05_P) = true := by
  decide +kernel

/-- The chain of OT3H chunk `ch_i05`, `D ∈ [0.016, 0.032]`: 1 piece on `u ∈ [0, 0.032]`. -/
@[expose] def ot3_i05 : List PieceCert := ot3_i05_p0

/-- Every piece of chunk `ch_i05` passes `checkPiece` against `otField3F`. -/
theorem i05_all : ∀ pc ∈ ot3_i05, checkPiece (otField3F hTab) ot3_i05_P pc = true :=
  List.all_eq_true.1 ot3_i05_p0_ok

/-- The undressed over-tilt chunk `D ∈ [0.016, 0.032]`, used in the θ and positive covers. -/
@[expose]
def ch_i05 : OTChunk := ⟨0.016, 0.032, ot3_i05_P, ot3h_init, ot3_i05, 36893488147419104, ONE⟩
/-- `posOK`: the landing slope is positive for `D ∈ [0.016, 0.032]`. -/
theorem ch_i05_pos : ch_i05.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.OT3H
