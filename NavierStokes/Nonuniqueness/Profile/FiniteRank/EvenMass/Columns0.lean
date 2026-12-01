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
# The integer Gram matrix of component 0

The columns of `massHat 0`, reversed, in chunks of eight columns computed during
elaboration.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenMass

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-- Columns `0` to `7` of component `0`. -/
def massChunk0_0 : ℕ :=
  nat_literal% (massHatChunkBuild 0 0 8)

/-- Columns `8` to `15` of component `0`. -/
def massChunk0_1 : ℕ :=
  nat_literal% (massHatChunkBuild 0 8 8)

/-- Columns `16` to `23` of component `0`. -/
def massChunk0_2 : ℕ :=
  nat_literal% (massHatChunkBuild 0 16 8)

/-- Columns `24` to `31` of component `0`. -/
def massChunk0_3 : ℕ :=
  nat_literal% (massHatChunkBuild 0 24 8)

/-- Columns `32` to `39` of component `0`. -/
def massChunk0_4 : ℕ :=
  nat_literal% (massHatChunkBuild 0 32 8)

/-- Columns `40` to `47` of component `0`. -/
def massChunk0_5 : ℕ :=
  nat_literal% (massHatChunkBuild 0 40 8)

/-- Columns `48` to `55` of component `0`. -/
def massChunk0_6 : ℕ :=
  nat_literal% (massHatChunkBuild 0 48 8)

/-- Columns `56` to `63` of component `0`. -/
def massChunk0_7 : ℕ :=
  nat_literal% (massHatChunkBuild 0 56 8)

/-- Columns `64` to `71` of component `0`. -/
def massChunk0_8 : ℕ :=
  nat_literal% (massHatChunkBuild 0 64 8)

/-- Columns `72` to `79` of component `0`. -/
def massChunk0_9 : ℕ :=
  nat_literal% (massHatChunkBuild 0 72 8)

/-- Columns `80` to `87` of component `0`. -/
def massChunk0_10 : ℕ :=
  nat_literal% (massHatChunkBuild 0 80 8)

/-- Columns `88` to `95` of component `0`. -/
def massChunk0_11 : ℕ :=
  nat_literal% (massHatChunkBuild 0 88 8)

/-- Columns `96` to `103` of component `0`. -/
def massChunk0_12 : ℕ :=
  nat_literal% (massHatChunkBuild 0 96 8)

/-- Columns `104` to `111` of component `0`. -/
def massChunk0_13 : ℕ :=
  nat_literal% (massHatChunkBuild 0 104 8)

/-- Columns `112` to `119` of component `0`. -/
def massChunk0_14 : ℕ :=
  nat_literal% (massHatChunkBuild 0 112 8)

/-- Columns `120` to `127` of component `0`. -/
def massChunk0_15 : ℕ :=
  nat_literal% (massHatChunkBuild 0 120 8)

/-- Columns `128` to `135` of component `0`. -/
def massChunk0_16 : ℕ :=
  nat_literal% (massHatChunkBuild 0 128 8)

/-- Columns `136` to `143` of component `0`. -/
def massChunk0_17 : ℕ :=
  nat_literal% (massHatChunkBuild 0 136 8)

/-- Columns `144` to `149` of component `0`. -/
def massChunk0_18 : ℕ :=
  nat_literal% (massHatChunkBuild 0 144 6)

/-- The chunks of component `0`. -/
def massChunks0 : List ℕ :=
  [massChunk0_0, massChunk0_1, massChunk0_2, massChunk0_3, massChunk0_4, massChunk0_5, massChunk0_6,
  massChunk0_7, massChunk0_8, massChunk0_9, massChunk0_10, massChunk0_11, massChunk0_12,
  massChunk0_13, massChunk0_14, massChunk0_15, massChunk0_16, massChunk0_17, massChunk0_18]

end NavierStokes.Nonuniqueness.FiniteRank.EvenMass
