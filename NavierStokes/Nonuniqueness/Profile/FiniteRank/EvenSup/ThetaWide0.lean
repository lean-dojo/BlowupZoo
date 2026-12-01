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
# The angular rows of kind 0 in slots of width 300

The stored rows are the angular rows of width `233` moved to slots of width `300`
(`thetaWideStored0_check`, kernel reduction).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

/-- Angular rows `0` to `7` of kind `0`, width `300`. -/
def thetaWideChunk0_0 : ℕ :=
  nat_literal% (thetaWideChunkBuild 0 0)

/-- Angular rows `8` to `15` of kind `0`, width `300`. -/
def thetaWideChunk0_1 : ℕ :=
  nat_literal% (thetaWideChunkBuild 0 1)

/-- Angular rows `16` to `23` of kind `0`, width `300`. -/
def thetaWideChunk0_2 : ℕ :=
  nat_literal% (thetaWideChunkBuild 0 2)

/-- Angular rows `24` to `31` of kind `0`, width `300`. -/
def thetaWideChunk0_3 : ℕ :=
  nat_literal% (thetaWideChunkBuild 0 3)

/-- Angular rows `32` to `39` of kind `0`, width `300`. -/
def thetaWideChunk0_4 : ℕ :=
  nat_literal% (thetaWideChunkBuild 0 4)

/-- Angular rows `40` to `47` of kind `0`, width `300`. -/
def thetaWideChunk0_5 : ℕ :=
  nat_literal% (thetaWideChunkBuild 0 5)

/-- Angular rows `48` to `55` of kind `0`, width `300`. -/
def thetaWideChunk0_6 : ℕ :=
  nat_literal% (thetaWideChunkBuild 0 6)

/-- Angular rows `56` to `63` of kind `0`, width `300`. -/
def thetaWideChunk0_7 : ℕ :=
  nat_literal% (thetaWideChunkBuild 0 7)

/-- Angular rows `64` to `71` of kind `0`, width `300`. -/
def thetaWideChunk0_8 : ℕ :=
  nat_literal% (thetaWideChunkBuild 0 8)

/-- Angular rows `72` to `79` of kind `0`, width `300`. -/
def thetaWideChunk0_9 : ℕ :=
  nat_literal% (thetaWideChunkBuild 0 9)

/-- Angular rows `80` to `87` of kind `0`, width `300`. -/
def thetaWideChunk0_10 : ℕ :=
  nat_literal% (thetaWideChunkBuild 0 10)

/-- Angular rows `88` to `95` of kind `0`, width `300`. -/
def thetaWideChunk0_11 : ℕ :=
  nat_literal% (thetaWideChunkBuild 0 11)

/-- Angular rows `96` to `103` of kind `0`, width `300`. -/
def thetaWideChunk0_12 : ℕ :=
  nat_literal% (thetaWideChunkBuild 0 12)

/-- Angular rows `104` to `111` of kind `0`, width `300`. -/
def thetaWideChunk0_13 : ℕ :=
  nat_literal% (thetaWideChunkBuild 0 13)

/-- Angular rows `112` to `119` of kind `0`, width `300`. -/
def thetaWideChunk0_14 : ℕ :=
  nat_literal% (thetaWideChunkBuild 0 14)

/-- Angular rows `120` to `127` of kind `0`, width `300`. -/
def thetaWideChunk0_15 : ℕ :=
  nat_literal% (thetaWideChunkBuild 0 15)

/-- Angular rows `128` to `135` of kind `0`, width `300`. -/
def thetaWideChunk0_16 : ℕ :=
  nat_literal% (thetaWideChunkBuild 0 16)

/-- Angular rows `136` to `143` of kind `0`, width `300`. -/
def thetaWideChunk0_17 : ℕ :=
  nat_literal% (thetaWideChunkBuild 0 17)

/-- Angular rows `144` to `151` of kind `0`, width `300`. -/
def thetaWideChunk0_18 : ℕ :=
  nat_literal% (thetaWideChunkBuild 0 18)

/-- The stored chunks of kind `0`. -/
def thetaWideChunks0 : List ℕ :=
    [thetaWideChunk0_0, thetaWideChunk0_1, thetaWideChunk0_2, thetaWideChunk0_3, thetaWideChunk0_4,
    thetaWideChunk0_5, thetaWideChunk0_6, thetaWideChunk0_7, thetaWideChunk0_8, thetaWideChunk0_9,
    thetaWideChunk0_10, thetaWideChunk0_11, thetaWideChunk0_12, thetaWideChunk0_13,
    thetaWideChunk0_14, thetaWideChunk0_15, thetaWideChunk0_16, thetaWideChunk0_17,
    thetaWideChunk0_18]

set_option maxRecDepth 100000 in
/-- For angular kind `0` and `l < 150`, the stored 613-slot row equals `thetaWideRow 0 l`, widening
the signed slots from 233 to 300 bits. -/
theorem thetaWideStored0_check : natAll 150 (fun l ↦ Nat.beq
    (slot (300 * 613) (l % 8) (thetaWideChunks0.getD (l / 8) 0))
    (thetaWideRow 0 l)) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
