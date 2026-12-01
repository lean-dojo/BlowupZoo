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
# The integer Gram matrix of component 1

The columns of `massHat 1`, reversed, in chunks of eight columns computed during
elaboration.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenMass

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-- Columns `0` to `7` of component `1`. -/
def massChunk1_0 : ℕ :=
  nat_literal% (massHatChunkBuild 1 0 8)

/-- Columns `8` to `15` of component `1`. -/
def massChunk1_1 : ℕ :=
  nat_literal% (massHatChunkBuild 1 8 8)

/-- Columns `16` to `23` of component `1`. -/
def massChunk1_2 : ℕ :=
  nat_literal% (massHatChunkBuild 1 16 8)

/-- Columns `24` to `31` of component `1`. -/
def massChunk1_3 : ℕ :=
  nat_literal% (massHatChunkBuild 1 24 8)

/-- Columns `32` to `39` of component `1`. -/
def massChunk1_4 : ℕ :=
  nat_literal% (massHatChunkBuild 1 32 8)

/-- Columns `40` to `47` of component `1`. -/
def massChunk1_5 : ℕ :=
  nat_literal% (massHatChunkBuild 1 40 8)

/-- Columns `48` to `55` of component `1`. -/
def massChunk1_6 : ℕ :=
  nat_literal% (massHatChunkBuild 1 48 8)

/-- Columns `56` to `63` of component `1`. -/
def massChunk1_7 : ℕ :=
  nat_literal% (massHatChunkBuild 1 56 8)

/-- Columns `64` to `71` of component `1`. -/
def massChunk1_8 : ℕ :=
  nat_literal% (massHatChunkBuild 1 64 8)

/-- Columns `72` to `79` of component `1`. -/
def massChunk1_9 : ℕ :=
  nat_literal% (massHatChunkBuild 1 72 8)

/-- Columns `80` to `87` of component `1`. -/
def massChunk1_10 : ℕ :=
  nat_literal% (massHatChunkBuild 1 80 8)

/-- Columns `88` to `95` of component `1`. -/
def massChunk1_11 : ℕ :=
  nat_literal% (massHatChunkBuild 1 88 8)

/-- Columns `96` to `103` of component `1`. -/
def massChunk1_12 : ℕ :=
  nat_literal% (massHatChunkBuild 1 96 8)

/-- Columns `104` to `111` of component `1`. -/
def massChunk1_13 : ℕ :=
  nat_literal% (massHatChunkBuild 1 104 8)

/-- Columns `112` to `119` of component `1`. -/
def massChunk1_14 : ℕ :=
  nat_literal% (massHatChunkBuild 1 112 8)

/-- Columns `120` to `127` of component `1`. -/
def massChunk1_15 : ℕ :=
  nat_literal% (massHatChunkBuild 1 120 8)

/-- Columns `128` to `135` of component `1`. -/
def massChunk1_16 : ℕ :=
  nat_literal% (massHatChunkBuild 1 128 8)

/-- Columns `136` to `143` of component `1`. -/
def massChunk1_17 : ℕ :=
  nat_literal% (massHatChunkBuild 1 136 8)

/-- Columns `144` to `149` of component `1`. -/
def massChunk1_18 : ℕ :=
  nat_literal% (massHatChunkBuild 1 144 6)

/-- The chunks of component `1`. -/
def massChunks1 : List ℕ :=
  [massChunk1_0, massChunk1_1, massChunk1_2, massChunk1_3, massChunk1_4, massChunk1_5, massChunk1_6,
  massChunk1_7, massChunk1_8, massChunk1_9, massChunk1_10, massChunk1_11, massChunk1_12,
  massChunk1_13, massChunk1_14, massChunk1_15, massChunk1_16, massChunk1_17, massChunk1_18]

end NavierStokes.Nonuniqueness.FiniteRank.EvenMass
