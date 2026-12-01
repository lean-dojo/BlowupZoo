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
# The angular rows of kind 6 in slots of width 300

The stored rows are the angular rows of width `233` moved to slots of width `300`
(`thetaWideStored6_check`, kernel reduction).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

/-- Angular rows `0` to `7` of kind `6`, width `300`. -/
def thetaWideChunk6_0 : ℕ :=
  nat_literal% (thetaWideChunkBuild 6 0)

/-- Angular rows `8` to `15` of kind `6`, width `300`. -/
def thetaWideChunk6_1 : ℕ :=
  nat_literal% (thetaWideChunkBuild 6 1)

/-- Angular rows `16` to `23` of kind `6`, width `300`. -/
def thetaWideChunk6_2 : ℕ :=
  nat_literal% (thetaWideChunkBuild 6 2)

/-- Angular rows `24` to `31` of kind `6`, width `300`. -/
def thetaWideChunk6_3 : ℕ :=
  nat_literal% (thetaWideChunkBuild 6 3)

/-- Angular rows `32` to `39` of kind `6`, width `300`. -/
def thetaWideChunk6_4 : ℕ :=
  nat_literal% (thetaWideChunkBuild 6 4)

/-- Angular rows `40` to `47` of kind `6`, width `300`. -/
def thetaWideChunk6_5 : ℕ :=
  nat_literal% (thetaWideChunkBuild 6 5)

/-- Angular rows `48` to `55` of kind `6`, width `300`. -/
def thetaWideChunk6_6 : ℕ :=
  nat_literal% (thetaWideChunkBuild 6 6)

/-- Angular rows `56` to `63` of kind `6`, width `300`. -/
def thetaWideChunk6_7 : ℕ :=
  nat_literal% (thetaWideChunkBuild 6 7)

/-- Angular rows `64` to `71` of kind `6`, width `300`. -/
def thetaWideChunk6_8 : ℕ :=
  nat_literal% (thetaWideChunkBuild 6 8)

/-- Angular rows `72` to `79` of kind `6`, width `300`. -/
def thetaWideChunk6_9 : ℕ :=
  nat_literal% (thetaWideChunkBuild 6 9)

/-- Angular rows `80` to `87` of kind `6`, width `300`. -/
def thetaWideChunk6_10 : ℕ :=
  nat_literal% (thetaWideChunkBuild 6 10)

/-- Angular rows `88` to `95` of kind `6`, width `300`. -/
def thetaWideChunk6_11 : ℕ :=
  nat_literal% (thetaWideChunkBuild 6 11)

/-- Angular rows `96` to `103` of kind `6`, width `300`. -/
def thetaWideChunk6_12 : ℕ :=
  nat_literal% (thetaWideChunkBuild 6 12)

/-- Angular rows `104` to `111` of kind `6`, width `300`. -/
def thetaWideChunk6_13 : ℕ :=
  nat_literal% (thetaWideChunkBuild 6 13)

/-- Angular rows `112` to `119` of kind `6`, width `300`. -/
def thetaWideChunk6_14 : ℕ :=
  nat_literal% (thetaWideChunkBuild 6 14)

/-- Angular rows `120` to `127` of kind `6`, width `300`. -/
def thetaWideChunk6_15 : ℕ :=
  nat_literal% (thetaWideChunkBuild 6 15)

/-- Angular rows `128` to `135` of kind `6`, width `300`. -/
def thetaWideChunk6_16 : ℕ :=
  nat_literal% (thetaWideChunkBuild 6 16)

/-- Angular rows `136` to `143` of kind `6`, width `300`. -/
def thetaWideChunk6_17 : ℕ :=
  nat_literal% (thetaWideChunkBuild 6 17)

/-- Angular rows `144` to `151` of kind `6`, width `300`. -/
def thetaWideChunk6_18 : ℕ :=
  nat_literal% (thetaWideChunkBuild 6 18)

/-- The stored chunks of kind `6`. -/
def thetaWideChunks6 : List ℕ :=
    [thetaWideChunk6_0, thetaWideChunk6_1, thetaWideChunk6_2, thetaWideChunk6_3, thetaWideChunk6_4,
    thetaWideChunk6_5, thetaWideChunk6_6, thetaWideChunk6_7, thetaWideChunk6_8, thetaWideChunk6_9,
    thetaWideChunk6_10, thetaWideChunk6_11, thetaWideChunk6_12, thetaWideChunk6_13,
    thetaWideChunk6_14, thetaWideChunk6_15, thetaWideChunk6_16, thetaWideChunk6_17,
    thetaWideChunk6_18]

set_option maxRecDepth 100000 in
/-- For angular kind `6` and `l < 150`, the stored 613-slot row equals `thetaWideRow 6 l`, widening
the signed slots from 233 to 300 bits. -/
theorem thetaWideStored6_check : natAll 150 (fun l ↦ Nat.beq
    (slot (300 * 613) (l % 8) (thetaWideChunks6.getD (l / 8) 0))
    (thetaWideRow 6 l)) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
