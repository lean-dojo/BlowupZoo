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
# OT3H: chunk `ch_i07`, `D ∈ [0.064, 0.128]`

The undressed over-tilt chunk `ch_i07`, `D ∈ [0.064, 0.128]` and its pieces, used by sub-box SB0
in the θ and positive covers, with its check `posOK`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.OT3H

/-- OT3H pieces of chunk `ch_i07`, `D ∈ [0.064, 0.128]`, part 0: 1 piece on `u ∈ [0, 0.128]`. -/
@[expose] def ot3_i07_p0 : List PieceCert := [
  { u0 := 0, len := 147573952589676416,
    lo := #[[1152883072280759296, 1579936487891055616, 548437934817017280, 228183778508737280, (-1578474267512917248)],
           [1614371801770473728, 1113450784391312768, 213756200652435104, (-1372408431382734336), (-17261676467735169024)],
           [337966538717569344, (-267261246920454752), (-809205034135901312), 248726398116220128, 24503840478451486720]],
    hi := #[[1152921505759768576, 1657434293962548224, 583381855836197888, 221372171221801792, (-1523763754126310144)],
           [1622698844603793408, 1182786472332622848, 210170566134619488, (-1339902982302747648), (-16582583665215490048)],
           [341001160974425600, 76533450606999936, (-846131610163767808), 375344822788692352, 23232611643714617344]],
    cuts := [0, 42658095670453302, 61104839744162838, 76669280056355259, 93386641873154526, 117597993469898292, 138927041305124943,
      147573952589676416] }]

/-- The kernel checks this piece with `checkPiece` against `otField3F`. -/
theorem ot3_i07_p0_ok : ot3_i07_p0.all (checkPiece (otField3F hTab) ot3_i07_P) = true := by
  decide +kernel

/-- The chain of OT3H chunk `ch_i07`, `D ∈ [0.064, 0.128]`: 1 piece on `u ∈ [0, 0.128]`. -/
@[expose] def ot3_i07 : List PieceCert := ot3_i07_p0

/-- Every piece of chunk `ch_i07` passes `checkPiece` against `otField3F`. -/
theorem i07_all : ∀ pc ∈ ot3_i07, checkPiece (otField3F hTab) ot3_i07_P pc = true :=
  List.all_eq_true.1 ot3_i07_p0_ok

/-- The undressed over-tilt chunk `D ∈ [0.064, 0.128]`, used in the θ and positive covers. -/
@[expose]
def ch_i07 : OTChunk := ⟨0.064, 0.128, ot3_i07_P, ot3h_init, ot3_i07, 147573952589676416, ONE⟩
/-- `posOK`: the landing slope is positive for `D ∈ [0.064, 0.128]`. -/
theorem ch_i07_pos : ch_i07.posOK = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.OT3H
