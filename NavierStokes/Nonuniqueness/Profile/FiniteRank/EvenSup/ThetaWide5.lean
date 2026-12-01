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
# The angular rows of kind 5 in slots of width 300

The stored rows are the angular rows of width `233` moved to slots of width `300`
(`thetaWideStored5_check`, kernel reduction).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

/-- Angular rows `0` to `7` of kind `5`, width `300`. -/
def thetaWideChunk5_0 : ℕ :=
  nat_literal% (thetaWideChunkBuild 5 0)

/-- Angular rows `8` to `15` of kind `5`, width `300`. -/
def thetaWideChunk5_1 : ℕ :=
  nat_literal% (thetaWideChunkBuild 5 1)

/-- Angular rows `16` to `23` of kind `5`, width `300`. -/
def thetaWideChunk5_2 : ℕ :=
  nat_literal% (thetaWideChunkBuild 5 2)

/-- Angular rows `24` to `31` of kind `5`, width `300`. -/
def thetaWideChunk5_3 : ℕ :=
  nat_literal% (thetaWideChunkBuild 5 3)

/-- Angular rows `32` to `39` of kind `5`, width `300`. -/
def thetaWideChunk5_4 : ℕ :=
  nat_literal% (thetaWideChunkBuild 5 4)

/-- Angular rows `40` to `47` of kind `5`, width `300`. -/
def thetaWideChunk5_5 : ℕ :=
  nat_literal% (thetaWideChunkBuild 5 5)

/-- Angular rows `48` to `55` of kind `5`, width `300`. -/
def thetaWideChunk5_6 : ℕ :=
  nat_literal% (thetaWideChunkBuild 5 6)

/-- Angular rows `56` to `63` of kind `5`, width `300`. -/
def thetaWideChunk5_7 : ℕ :=
  nat_literal% (thetaWideChunkBuild 5 7)

/-- Angular rows `64` to `71` of kind `5`, width `300`. -/
def thetaWideChunk5_8 : ℕ :=
  nat_literal% (thetaWideChunkBuild 5 8)

/-- Angular rows `72` to `79` of kind `5`, width `300`. -/
def thetaWideChunk5_9 : ℕ :=
  nat_literal% (thetaWideChunkBuild 5 9)

/-- Angular rows `80` to `87` of kind `5`, width `300`. -/
def thetaWideChunk5_10 : ℕ :=
  nat_literal% (thetaWideChunkBuild 5 10)

/-- Angular rows `88` to `95` of kind `5`, width `300`. -/
def thetaWideChunk5_11 : ℕ :=
  nat_literal% (thetaWideChunkBuild 5 11)

/-- Angular rows `96` to `103` of kind `5`, width `300`. -/
def thetaWideChunk5_12 : ℕ :=
  nat_literal% (thetaWideChunkBuild 5 12)

/-- Angular rows `104` to `111` of kind `5`, width `300`. -/
def thetaWideChunk5_13 : ℕ :=
  nat_literal% (thetaWideChunkBuild 5 13)

/-- Angular rows `112` to `119` of kind `5`, width `300`. -/
def thetaWideChunk5_14 : ℕ :=
  nat_literal% (thetaWideChunkBuild 5 14)

/-- Angular rows `120` to `127` of kind `5`, width `300`. -/
def thetaWideChunk5_15 : ℕ :=
  nat_literal% (thetaWideChunkBuild 5 15)

/-- Angular rows `128` to `135` of kind `5`, width `300`. -/
def thetaWideChunk5_16 : ℕ :=
  nat_literal% (thetaWideChunkBuild 5 16)

/-- Angular rows `136` to `143` of kind `5`, width `300`. -/
def thetaWideChunk5_17 : ℕ :=
  nat_literal% (thetaWideChunkBuild 5 17)

/-- Angular rows `144` to `151` of kind `5`, width `300`. -/
def thetaWideChunk5_18 : ℕ :=
  nat_literal% (thetaWideChunkBuild 5 18)

/-- The stored chunks of kind `5`. -/
def thetaWideChunks5 : List ℕ :=
    [thetaWideChunk5_0, thetaWideChunk5_1, thetaWideChunk5_2, thetaWideChunk5_3, thetaWideChunk5_4,
    thetaWideChunk5_5, thetaWideChunk5_6, thetaWideChunk5_7, thetaWideChunk5_8, thetaWideChunk5_9,
    thetaWideChunk5_10, thetaWideChunk5_11, thetaWideChunk5_12, thetaWideChunk5_13,
    thetaWideChunk5_14, thetaWideChunk5_15, thetaWideChunk5_16, thetaWideChunk5_17,
    thetaWideChunk5_18]

set_option maxRecDepth 100000 in
/-- For angular kind `5` and `l < 150`, the stored 613-slot row equals `thetaWideRow 5 l`, widening
the signed slots from 233 to 300 bits. -/
theorem thetaWideStored5_check : natAll 150 (fun l ↦ Nat.beq
    (slot (300 * 613) (l % 8) (thetaWideChunks5.getD (l / 8) 0))
    (thetaWideRow 5 l)) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
