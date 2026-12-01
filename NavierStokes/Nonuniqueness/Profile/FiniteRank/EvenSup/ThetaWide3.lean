/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.Defs
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.Defs -- shake: keep

/-!
# The angular rows of kind 3 in slots of width 300

The stored rows are the angular rows of width `233` moved to slots of width `300`
(`thetaWideStored3_check`, kernel reduction).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

/-- Angular rows `0` to `7` of kind `3`, width `300`. -/
def thetaWideChunk3_0 : ℕ :=
  nat_literal% (thetaWideChunkBuild 3 0)

/-- Angular rows `8` to `15` of kind `3`, width `300`. -/
def thetaWideChunk3_1 : ℕ :=
  nat_literal% (thetaWideChunkBuild 3 1)

/-- Angular rows `16` to `23` of kind `3`, width `300`. -/
def thetaWideChunk3_2 : ℕ :=
  nat_literal% (thetaWideChunkBuild 3 2)

/-- Angular rows `24` to `31` of kind `3`, width `300`. -/
def thetaWideChunk3_3 : ℕ :=
  nat_literal% (thetaWideChunkBuild 3 3)

/-- Angular rows `32` to `39` of kind `3`, width `300`. -/
def thetaWideChunk3_4 : ℕ :=
  nat_literal% (thetaWideChunkBuild 3 4)

/-- Angular rows `40` to `47` of kind `3`, width `300`. -/
def thetaWideChunk3_5 : ℕ :=
  nat_literal% (thetaWideChunkBuild 3 5)

/-- Angular rows `48` to `55` of kind `3`, width `300`. -/
def thetaWideChunk3_6 : ℕ :=
  nat_literal% (thetaWideChunkBuild 3 6)

/-- Angular rows `56` to `63` of kind `3`, width `300`. -/
def thetaWideChunk3_7 : ℕ :=
  nat_literal% (thetaWideChunkBuild 3 7)

/-- Angular rows `64` to `71` of kind `3`, width `300`. -/
def thetaWideChunk3_8 : ℕ :=
  nat_literal% (thetaWideChunkBuild 3 8)

/-- Angular rows `72` to `79` of kind `3`, width `300`. -/
def thetaWideChunk3_9 : ℕ :=
  nat_literal% (thetaWideChunkBuild 3 9)

/-- Angular rows `80` to `87` of kind `3`, width `300`. -/
def thetaWideChunk3_10 : ℕ :=
  nat_literal% (thetaWideChunkBuild 3 10)

/-- Angular rows `88` to `95` of kind `3`, width `300`. -/
def thetaWideChunk3_11 : ℕ :=
  nat_literal% (thetaWideChunkBuild 3 11)

/-- Angular rows `96` to `103` of kind `3`, width `300`. -/
def thetaWideChunk3_12 : ℕ :=
  nat_literal% (thetaWideChunkBuild 3 12)

/-- Angular rows `104` to `111` of kind `3`, width `300`. -/
def thetaWideChunk3_13 : ℕ :=
  nat_literal% (thetaWideChunkBuild 3 13)

/-- Angular rows `112` to `119` of kind `3`, width `300`. -/
def thetaWideChunk3_14 : ℕ :=
  nat_literal% (thetaWideChunkBuild 3 14)

/-- Angular rows `120` to `127` of kind `3`, width `300`. -/
def thetaWideChunk3_15 : ℕ :=
  nat_literal% (thetaWideChunkBuild 3 15)

/-- Angular rows `128` to `135` of kind `3`, width `300`. -/
def thetaWideChunk3_16 : ℕ :=
  nat_literal% (thetaWideChunkBuild 3 16)

/-- Angular rows `136` to `143` of kind `3`, width `300`. -/
def thetaWideChunk3_17 : ℕ :=
  nat_literal% (thetaWideChunkBuild 3 17)

/-- Angular rows `144` to `151` of kind `3`, width `300`. -/
def thetaWideChunk3_18 : ℕ :=
  nat_literal% (thetaWideChunkBuild 3 18)

/-- The stored chunks of kind `3`. -/
def thetaWideChunks3 : List ℕ :=
    [thetaWideChunk3_0, thetaWideChunk3_1, thetaWideChunk3_2, thetaWideChunk3_3, thetaWideChunk3_4,
    thetaWideChunk3_5, thetaWideChunk3_6, thetaWideChunk3_7, thetaWideChunk3_8, thetaWideChunk3_9,
    thetaWideChunk3_10, thetaWideChunk3_11, thetaWideChunk3_12, thetaWideChunk3_13,
    thetaWideChunk3_14, thetaWideChunk3_15, thetaWideChunk3_16, thetaWideChunk3_17,
    thetaWideChunk3_18]

set_option maxRecDepth 100000 in
/-- For angular kind `3` and `l < 150`, the stored 613-slot row equals `thetaWideRow 3 l`, widening
the signed slots from 233 to 300 bits. -/
theorem thetaWideStored3_check : natAll 150 (fun l ↦ Nat.beq
    (slot (300 * 613) (l % 8) (thetaWideChunks3.getD (l / 8) 0))
    (thetaWideRow 3 l)) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
