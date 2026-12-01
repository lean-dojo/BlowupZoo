/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionStored
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionTables -- shake: keep
meta import NavierStokes.Nonuniqueness.Profile.TrigTableLiterals -- shake: keep

/-!
# The angular rows of kind 2 at the nodes of the residual rule in `θ`

The rows of `angularChunkBuild` for the indices `l < 150` at the nodes `b π / 1224`, `b ≤ 612`,
in slots of 233 bits, by chunks of 8 rows computed during elaboration.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank NavierStokes.SpectralProfile

/-- Angular rows `0` to `7` of kind `2`. -/
def thetaChunk2_0 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 2 0 8)

/-- Angular rows `8` to `15` of kind `2`. -/
def thetaChunk2_1 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 2 8 8)

/-- Angular rows `16` to `23` of kind `2`. -/
def thetaChunk2_2 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 2 16 8)

/-- Angular rows `24` to `31` of kind `2`. -/
def thetaChunk2_3 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 2 24 8)

/-- Angular rows `32` to `39` of kind `2`. -/
def thetaChunk2_4 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 2 32 8)

/-- Angular rows `40` to `47` of kind `2`. -/
def thetaChunk2_5 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 2 40 8)

/-- Angular rows `48` to `55` of kind `2`. -/
def thetaChunk2_6 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 2 48 8)

/-- Angular rows `56` to `63` of kind `2`. -/
def thetaChunk2_7 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 2 56 8)

/-- Angular rows `64` to `71` of kind `2`. -/
def thetaChunk2_8 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 2 64 8)

/-- Angular rows `72` to `79` of kind `2`. -/
def thetaChunk2_9 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 2 72 8)

/-- Angular rows `80` to `87` of kind `2`. -/
def thetaChunk2_10 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 2 80 8)

/-- Angular rows `88` to `95` of kind `2`. -/
def thetaChunk2_11 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 2 88 8)

/-- Angular rows `96` to `103` of kind `2`. -/
def thetaChunk2_12 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 2 96 8)

/-- Angular rows `104` to `111` of kind `2`. -/
def thetaChunk2_13 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 2 104 8)

/-- Angular rows `112` to `119` of kind `2`. -/
def thetaChunk2_14 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 2 112 8)

/-- Angular rows `120` to `127` of kind `2`. -/
def thetaChunk2_15 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 2 120 8)

/-- Angular rows `128` to `135` of kind `2`. -/
def thetaChunk2_16 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 2 128 8)

/-- Angular rows `136` to `143` of kind `2`. -/
def thetaChunk2_17 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 2 136 8)

/-- Angular rows `144` to `149` of kind `2`. -/
def thetaChunk2_18 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 2 144 6)

/-- The chunks of kind `2`. -/
def thetaChunks2 : List ℕ :=
  [thetaChunk2_0, thetaChunk2_1, thetaChunk2_2, thetaChunk2_3, thetaChunk2_4, thetaChunk2_5,
  thetaChunk2_6, thetaChunk2_7, thetaChunk2_8, thetaChunk2_9, thetaChunk2_10, thetaChunk2_11,
  thetaChunk2_12, thetaChunk2_13, thetaChunk2_14, thetaChunk2_15, thetaChunk2_16, thetaChunk2_17,
  thetaChunk2_18]

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
