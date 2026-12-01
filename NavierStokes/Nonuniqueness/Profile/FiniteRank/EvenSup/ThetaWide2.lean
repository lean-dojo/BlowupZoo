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
# The angular rows of kind 2 in slots of width 300

The stored rows are the angular rows of width `233` moved to slots of width `300`
(`thetaWideStored2_check`, kernel reduction).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

/-- Angular rows `0` to `7` of kind `2`, width `300`. -/
def thetaWideChunk2_0 : ℕ :=
  nat_literal% (thetaWideChunkBuild 2 0)

/-- Angular rows `8` to `15` of kind `2`, width `300`. -/
def thetaWideChunk2_1 : ℕ :=
  nat_literal% (thetaWideChunkBuild 2 1)

/-- Angular rows `16` to `23` of kind `2`, width `300`. -/
def thetaWideChunk2_2 : ℕ :=
  nat_literal% (thetaWideChunkBuild 2 2)

/-- Angular rows `24` to `31` of kind `2`, width `300`. -/
def thetaWideChunk2_3 : ℕ :=
  nat_literal% (thetaWideChunkBuild 2 3)

/-- Angular rows `32` to `39` of kind `2`, width `300`. -/
def thetaWideChunk2_4 : ℕ :=
  nat_literal% (thetaWideChunkBuild 2 4)

/-- Angular rows `40` to `47` of kind `2`, width `300`. -/
def thetaWideChunk2_5 : ℕ :=
  nat_literal% (thetaWideChunkBuild 2 5)

/-- Angular rows `48` to `55` of kind `2`, width `300`. -/
def thetaWideChunk2_6 : ℕ :=
  nat_literal% (thetaWideChunkBuild 2 6)

/-- Angular rows `56` to `63` of kind `2`, width `300`. -/
def thetaWideChunk2_7 : ℕ :=
  nat_literal% (thetaWideChunkBuild 2 7)

/-- Angular rows `64` to `71` of kind `2`, width `300`. -/
def thetaWideChunk2_8 : ℕ :=
  nat_literal% (thetaWideChunkBuild 2 8)

/-- Angular rows `72` to `79` of kind `2`, width `300`. -/
def thetaWideChunk2_9 : ℕ :=
  nat_literal% (thetaWideChunkBuild 2 9)

/-- Angular rows `80` to `87` of kind `2`, width `300`. -/
def thetaWideChunk2_10 : ℕ :=
  nat_literal% (thetaWideChunkBuild 2 10)

/-- Angular rows `88` to `95` of kind `2`, width `300`. -/
def thetaWideChunk2_11 : ℕ :=
  nat_literal% (thetaWideChunkBuild 2 11)

/-- Angular rows `96` to `103` of kind `2`, width `300`. -/
def thetaWideChunk2_12 : ℕ :=
  nat_literal% (thetaWideChunkBuild 2 12)

/-- Angular rows `104` to `111` of kind `2`, width `300`. -/
def thetaWideChunk2_13 : ℕ :=
  nat_literal% (thetaWideChunkBuild 2 13)

/-- Angular rows `112` to `119` of kind `2`, width `300`. -/
def thetaWideChunk2_14 : ℕ :=
  nat_literal% (thetaWideChunkBuild 2 14)

/-- Angular rows `120` to `127` of kind `2`, width `300`. -/
def thetaWideChunk2_15 : ℕ :=
  nat_literal% (thetaWideChunkBuild 2 15)

/-- Angular rows `128` to `135` of kind `2`, width `300`. -/
def thetaWideChunk2_16 : ℕ :=
  nat_literal% (thetaWideChunkBuild 2 16)

/-- Angular rows `136` to `143` of kind `2`, width `300`. -/
def thetaWideChunk2_17 : ℕ :=
  nat_literal% (thetaWideChunkBuild 2 17)

/-- Angular rows `144` to `151` of kind `2`, width `300`. -/
def thetaWideChunk2_18 : ℕ :=
  nat_literal% (thetaWideChunkBuild 2 18)

/-- The stored chunks of kind `2`. -/
def thetaWideChunks2 : List ℕ :=
    [thetaWideChunk2_0, thetaWideChunk2_1, thetaWideChunk2_2, thetaWideChunk2_3, thetaWideChunk2_4,
    thetaWideChunk2_5, thetaWideChunk2_6, thetaWideChunk2_7, thetaWideChunk2_8, thetaWideChunk2_9,
    thetaWideChunk2_10, thetaWideChunk2_11, thetaWideChunk2_12, thetaWideChunk2_13,
    thetaWideChunk2_14, thetaWideChunk2_15, thetaWideChunk2_16, thetaWideChunk2_17,
    thetaWideChunk2_18]

set_option maxRecDepth 100000 in
/-- For angular kind `2` and `l < 150`, the stored 613-slot row equals `thetaWideRow 2 l`, widening
the signed slots from 233 to 300 bits. -/
theorem thetaWideStored2_check : natAll 150 (fun l ↦ Nat.beq
    (slot (300 * 613) (l % 8) (thetaWideChunks2.getD (l / 8) 0))
    (thetaWideRow 2 l)) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
