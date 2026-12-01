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
# The angular rows of kind 4 in slots of width 300

The stored rows are the angular rows of width `233` moved to slots of width `300`
(`thetaWideStored4_check`, kernel reduction).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

/-- Angular rows `0` to `7` of kind `4`, width `300`. -/
def thetaWideChunk4_0 : ℕ :=
  nat_literal% (thetaWideChunkBuild 4 0)

/-- Angular rows `8` to `15` of kind `4`, width `300`. -/
def thetaWideChunk4_1 : ℕ :=
  nat_literal% (thetaWideChunkBuild 4 1)

/-- Angular rows `16` to `23` of kind `4`, width `300`. -/
def thetaWideChunk4_2 : ℕ :=
  nat_literal% (thetaWideChunkBuild 4 2)

/-- Angular rows `24` to `31` of kind `4`, width `300`. -/
def thetaWideChunk4_3 : ℕ :=
  nat_literal% (thetaWideChunkBuild 4 3)

/-- Angular rows `32` to `39` of kind `4`, width `300`. -/
def thetaWideChunk4_4 : ℕ :=
  nat_literal% (thetaWideChunkBuild 4 4)

/-- Angular rows `40` to `47` of kind `4`, width `300`. -/
def thetaWideChunk4_5 : ℕ :=
  nat_literal% (thetaWideChunkBuild 4 5)

/-- Angular rows `48` to `55` of kind `4`, width `300`. -/
def thetaWideChunk4_6 : ℕ :=
  nat_literal% (thetaWideChunkBuild 4 6)

/-- Angular rows `56` to `63` of kind `4`, width `300`. -/
def thetaWideChunk4_7 : ℕ :=
  nat_literal% (thetaWideChunkBuild 4 7)

/-- Angular rows `64` to `71` of kind `4`, width `300`. -/
def thetaWideChunk4_8 : ℕ :=
  nat_literal% (thetaWideChunkBuild 4 8)

/-- Angular rows `72` to `79` of kind `4`, width `300`. -/
def thetaWideChunk4_9 : ℕ :=
  nat_literal% (thetaWideChunkBuild 4 9)

/-- Angular rows `80` to `87` of kind `4`, width `300`. -/
def thetaWideChunk4_10 : ℕ :=
  nat_literal% (thetaWideChunkBuild 4 10)

/-- Angular rows `88` to `95` of kind `4`, width `300`. -/
def thetaWideChunk4_11 : ℕ :=
  nat_literal% (thetaWideChunkBuild 4 11)

/-- Angular rows `96` to `103` of kind `4`, width `300`. -/
def thetaWideChunk4_12 : ℕ :=
  nat_literal% (thetaWideChunkBuild 4 12)

/-- Angular rows `104` to `111` of kind `4`, width `300`. -/
def thetaWideChunk4_13 : ℕ :=
  nat_literal% (thetaWideChunkBuild 4 13)

/-- Angular rows `112` to `119` of kind `4`, width `300`. -/
def thetaWideChunk4_14 : ℕ :=
  nat_literal% (thetaWideChunkBuild 4 14)

/-- Angular rows `120` to `127` of kind `4`, width `300`. -/
def thetaWideChunk4_15 : ℕ :=
  nat_literal% (thetaWideChunkBuild 4 15)

/-- Angular rows `128` to `135` of kind `4`, width `300`. -/
def thetaWideChunk4_16 : ℕ :=
  nat_literal% (thetaWideChunkBuild 4 16)

/-- Angular rows `136` to `143` of kind `4`, width `300`. -/
def thetaWideChunk4_17 : ℕ :=
  nat_literal% (thetaWideChunkBuild 4 17)

/-- Angular rows `144` to `151` of kind `4`, width `300`. -/
def thetaWideChunk4_18 : ℕ :=
  nat_literal% (thetaWideChunkBuild 4 18)

/-- The stored chunks of kind `4`. -/
def thetaWideChunks4 : List ℕ :=
    [thetaWideChunk4_0, thetaWideChunk4_1, thetaWideChunk4_2, thetaWideChunk4_3, thetaWideChunk4_4,
    thetaWideChunk4_5, thetaWideChunk4_6, thetaWideChunk4_7, thetaWideChunk4_8, thetaWideChunk4_9,
    thetaWideChunk4_10, thetaWideChunk4_11, thetaWideChunk4_12, thetaWideChunk4_13,
    thetaWideChunk4_14, thetaWideChunk4_15, thetaWideChunk4_16, thetaWideChunk4_17,
    thetaWideChunk4_18]

set_option maxRecDepth 100000 in
/-- For angular kind `4` and `l < 150`, the stored 613-slot row equals `thetaWideRow 4 l`, widening
the signed slots from 233 to 300 bits. -/
theorem thetaWideStored4_check : natAll 150 (fun l ↦ Nat.beq
    (slot (300 * 613) (l % 8) (thetaWideChunks4.getD (l / 8) 0))
    (thetaWideRow 4 l)) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
