/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassMomentColumns
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassMomentColumns -- shake: keep

/-!
# The integer Gram matrix of component 2

The columns of `massHat 2`, reversed, in chunks of eight columns computed during
elaboration.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenMass

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-- Columns `0` to `7` of component `2`. -/
def massChunk2_0 : ℕ :=
  nat_literal% (massHatChunkBuild 2 0 8)

/-- Columns `8` to `15` of component `2`. -/
def massChunk2_1 : ℕ :=
  nat_literal% (massHatChunkBuild 2 8 8)

/-- Columns `16` to `23` of component `2`. -/
def massChunk2_2 : ℕ :=
  nat_literal% (massHatChunkBuild 2 16 8)

/-- Columns `24` to `31` of component `2`. -/
def massChunk2_3 : ℕ :=
  nat_literal% (massHatChunkBuild 2 24 8)

/-- Columns `32` to `39` of component `2`. -/
def massChunk2_4 : ℕ :=
  nat_literal% (massHatChunkBuild 2 32 8)

/-- Columns `40` to `47` of component `2`. -/
def massChunk2_5 : ℕ :=
  nat_literal% (massHatChunkBuild 2 40 8)

/-- Columns `48` to `55` of component `2`. -/
def massChunk2_6 : ℕ :=
  nat_literal% (massHatChunkBuild 2 48 8)

/-- Columns `56` to `63` of component `2`. -/
def massChunk2_7 : ℕ :=
  nat_literal% (massHatChunkBuild 2 56 8)

/-- Columns `64` to `71` of component `2`. -/
def massChunk2_8 : ℕ :=
  nat_literal% (massHatChunkBuild 2 64 8)

/-- Columns `72` to `79` of component `2`. -/
def massChunk2_9 : ℕ :=
  nat_literal% (massHatChunkBuild 2 72 8)

/-- Columns `80` to `87` of component `2`. -/
def massChunk2_10 : ℕ :=
  nat_literal% (massHatChunkBuild 2 80 8)

/-- Columns `88` to `95` of component `2`. -/
def massChunk2_11 : ℕ :=
  nat_literal% (massHatChunkBuild 2 88 8)

/-- Columns `96` to `103` of component `2`. -/
def massChunk2_12 : ℕ :=
  nat_literal% (massHatChunkBuild 2 96 8)

/-- Columns `104` to `111` of component `2`. -/
def massChunk2_13 : ℕ :=
  nat_literal% (massHatChunkBuild 2 104 8)

/-- Columns `112` to `119` of component `2`. -/
def massChunk2_14 : ℕ :=
  nat_literal% (massHatChunkBuild 2 112 8)

/-- Columns `120` to `127` of component `2`. -/
def massChunk2_15 : ℕ :=
  nat_literal% (massHatChunkBuild 2 120 8)

/-- Columns `128` to `135` of component `2`. -/
def massChunk2_16 : ℕ :=
  nat_literal% (massHatChunkBuild 2 128 8)

/-- Columns `136` to `143` of component `2`. -/
def massChunk2_17 : ℕ :=
  nat_literal% (massHatChunkBuild 2 136 8)

/-- Columns `144` to `149` of component `2`. -/
def massChunk2_18 : ℕ :=
  nat_literal% (massHatChunkBuild 2 144 6)

/-- The chunks of component `2`. -/
def massChunks2 : List ℕ :=
  [massChunk2_0, massChunk2_1, massChunk2_2, massChunk2_3, massChunk2_4, massChunk2_5, massChunk2_6,
  massChunk2_7, massChunk2_8, massChunk2_9, massChunk2_10, massChunk2_11, massChunk2_12,
  massChunk2_13, massChunk2_14, massChunk2_15, massChunk2_16, massChunk2_17, massChunk2_18]

end NavierStokes.Nonuniqueness.FiniteRank.EvenMass
