/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionStored
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionStored -- shake: keep

/-!
# The angular rows of kind 0 at the nodes of the residual rule in `θ`

The rows of `angularChunkBuild` for the indices `l < 150` at the nodes `b π / 1224`, `b ≤ 612`,
in slots of 233 bits, by chunks of 8 rows computed during elaboration.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank NavierStokes.SpectralProfile

/-- Angular rows `0` to `7` of kind `0`. -/
def thetaChunk0_0 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 0 0 8)

/-- Angular rows `8` to `15` of kind `0`. -/
def thetaChunk0_1 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 0 8 8)

/-- Angular rows `16` to `23` of kind `0`. -/
def thetaChunk0_2 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 0 16 8)

/-- Angular rows `24` to `31` of kind `0`. -/
def thetaChunk0_3 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 0 24 8)

/-- Angular rows `32` to `39` of kind `0`. -/
def thetaChunk0_4 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 0 32 8)

/-- Angular rows `40` to `47` of kind `0`. -/
def thetaChunk0_5 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 0 40 8)

/-- Angular rows `48` to `55` of kind `0`. -/
def thetaChunk0_6 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 0 48 8)

/-- Angular rows `56` to `63` of kind `0`. -/
def thetaChunk0_7 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 0 56 8)

/-- Angular rows `64` to `71` of kind `0`. -/
def thetaChunk0_8 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 0 64 8)

/-- Angular rows `72` to `79` of kind `0`. -/
def thetaChunk0_9 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 0 72 8)

/-- Angular rows `80` to `87` of kind `0`. -/
def thetaChunk0_10 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 0 80 8)

/-- Angular rows `88` to `95` of kind `0`. -/
def thetaChunk0_11 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 0 88 8)

/-- Angular rows `96` to `103` of kind `0`. -/
def thetaChunk0_12 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 0 96 8)

/-- Angular rows `104` to `111` of kind `0`. -/
def thetaChunk0_13 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 0 104 8)

/-- Angular rows `112` to `119` of kind `0`. -/
def thetaChunk0_14 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 0 112 8)

/-- Angular rows `120` to `127` of kind `0`. -/
def thetaChunk0_15 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 0 120 8)

/-- Angular rows `128` to `135` of kind `0`. -/
def thetaChunk0_16 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 0 128 8)

/-- Angular rows `136` to `143` of kind `0`. -/
def thetaChunk0_17 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 0 136 8)

/-- Angular rows `144` to `149` of kind `0`. -/
def thetaChunk0_18 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 0 144 6)

/-- The chunks of kind `0`. -/
def thetaChunks0 : List ℕ :=
  [thetaChunk0_0, thetaChunk0_1, thetaChunk0_2, thetaChunk0_3, thetaChunk0_4, thetaChunk0_5,
  thetaChunk0_6, thetaChunk0_7, thetaChunk0_8, thetaChunk0_9, thetaChunk0_10, thetaChunk0_11,
  thetaChunk0_12, thetaChunk0_13, thetaChunk0_14, thetaChunk0_15, thetaChunk0_16, thetaChunk0_17,
  thetaChunk0_18]

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
