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
# The angular rows of kind 1 in slots of width 300

The stored rows are the angular rows of width `233` moved to slots of width `300`
(`thetaWideStored1_check`, kernel reduction).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

/-- Angular rows `0` to `7` of kind `1`, width `300`. -/
def thetaWideChunk1_0 : ℕ :=
  nat_literal% (thetaWideChunkBuild 1 0)

/-- Angular rows `8` to `15` of kind `1`, width `300`. -/
def thetaWideChunk1_1 : ℕ :=
  nat_literal% (thetaWideChunkBuild 1 1)

/-- Angular rows `16` to `23` of kind `1`, width `300`. -/
def thetaWideChunk1_2 : ℕ :=
  nat_literal% (thetaWideChunkBuild 1 2)

/-- Angular rows `24` to `31` of kind `1`, width `300`. -/
def thetaWideChunk1_3 : ℕ :=
  nat_literal% (thetaWideChunkBuild 1 3)

/-- Angular rows `32` to `39` of kind `1`, width `300`. -/
def thetaWideChunk1_4 : ℕ :=
  nat_literal% (thetaWideChunkBuild 1 4)

/-- Angular rows `40` to `47` of kind `1`, width `300`. -/
def thetaWideChunk1_5 : ℕ :=
  nat_literal% (thetaWideChunkBuild 1 5)

/-- Angular rows `48` to `55` of kind `1`, width `300`. -/
def thetaWideChunk1_6 : ℕ :=
  nat_literal% (thetaWideChunkBuild 1 6)

/-- Angular rows `56` to `63` of kind `1`, width `300`. -/
def thetaWideChunk1_7 : ℕ :=
  nat_literal% (thetaWideChunkBuild 1 7)

/-- Angular rows `64` to `71` of kind `1`, width `300`. -/
def thetaWideChunk1_8 : ℕ :=
  nat_literal% (thetaWideChunkBuild 1 8)

/-- Angular rows `72` to `79` of kind `1`, width `300`. -/
def thetaWideChunk1_9 : ℕ :=
  nat_literal% (thetaWideChunkBuild 1 9)

/-- Angular rows `80` to `87` of kind `1`, width `300`. -/
def thetaWideChunk1_10 : ℕ :=
  nat_literal% (thetaWideChunkBuild 1 10)

/-- Angular rows `88` to `95` of kind `1`, width `300`. -/
def thetaWideChunk1_11 : ℕ :=
  nat_literal% (thetaWideChunkBuild 1 11)

/-- Angular rows `96` to `103` of kind `1`, width `300`. -/
def thetaWideChunk1_12 : ℕ :=
  nat_literal% (thetaWideChunkBuild 1 12)

/-- Angular rows `104` to `111` of kind `1`, width `300`. -/
def thetaWideChunk1_13 : ℕ :=
  nat_literal% (thetaWideChunkBuild 1 13)

/-- Angular rows `112` to `119` of kind `1`, width `300`. -/
def thetaWideChunk1_14 : ℕ :=
  nat_literal% (thetaWideChunkBuild 1 14)

/-- Angular rows `120` to `127` of kind `1`, width `300`. -/
def thetaWideChunk1_15 : ℕ :=
  nat_literal% (thetaWideChunkBuild 1 15)

/-- Angular rows `128` to `135` of kind `1`, width `300`. -/
def thetaWideChunk1_16 : ℕ :=
  nat_literal% (thetaWideChunkBuild 1 16)

/-- Angular rows `136` to `143` of kind `1`, width `300`. -/
def thetaWideChunk1_17 : ℕ :=
  nat_literal% (thetaWideChunkBuild 1 17)

/-- Angular rows `144` to `151` of kind `1`, width `300`. -/
def thetaWideChunk1_18 : ℕ :=
  nat_literal% (thetaWideChunkBuild 1 18)

/-- The stored chunks of kind `1`. -/
def thetaWideChunks1 : List ℕ :=
    [thetaWideChunk1_0, thetaWideChunk1_1, thetaWideChunk1_2, thetaWideChunk1_3, thetaWideChunk1_4,
    thetaWideChunk1_5, thetaWideChunk1_6, thetaWideChunk1_7, thetaWideChunk1_8, thetaWideChunk1_9,
    thetaWideChunk1_10, thetaWideChunk1_11, thetaWideChunk1_12, thetaWideChunk1_13,
    thetaWideChunk1_14, thetaWideChunk1_15, thetaWideChunk1_16, thetaWideChunk1_17,
    thetaWideChunk1_18]

set_option maxRecDepth 100000 in
/-- For angular kind `1` and `l < 150`, the stored 613-slot row equals `thetaWideRow 1 l`, widening
the signed slots from 233 to 300 bits. -/
theorem thetaWideStored1_check : natAll 150 (fun l ↦ Nat.beq
    (slot (300 * 613) (l % 8) (thetaWideChunks1.getD (l / 8) 0))
    (thetaWideRow 1 l)) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
