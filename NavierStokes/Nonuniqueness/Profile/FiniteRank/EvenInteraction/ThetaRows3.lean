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
# The angular rows of kind 3 at the nodes of the residual rule in `θ`

The rows of `angularChunkBuild` for the indices `l < 150` at the nodes `b π / 1224`, `b ≤ 612`,
in slots of 233 bits, by chunks of 8 rows computed during elaboration.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank NavierStokes.SpectralProfile

/-- Angular rows `0` to `7` of kind `3`. -/
def thetaChunk3_0 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 3 0 8)

/-- Angular rows `8` to `15` of kind `3`. -/
def thetaChunk3_1 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 3 8 8)

/-- Angular rows `16` to `23` of kind `3`. -/
def thetaChunk3_2 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 3 16 8)

/-- Angular rows `24` to `31` of kind `3`. -/
def thetaChunk3_3 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 3 24 8)

/-- Angular rows `32` to `39` of kind `3`. -/
def thetaChunk3_4 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 3 32 8)

/-- Angular rows `40` to `47` of kind `3`. -/
def thetaChunk3_5 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 3 40 8)

/-- Angular rows `48` to `55` of kind `3`. -/
def thetaChunk3_6 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 3 48 8)

/-- Angular rows `56` to `63` of kind `3`. -/
def thetaChunk3_7 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 3 56 8)

/-- Angular rows `64` to `71` of kind `3`. -/
def thetaChunk3_8 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 3 64 8)

/-- Angular rows `72` to `79` of kind `3`. -/
def thetaChunk3_9 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 3 72 8)

/-- Angular rows `80` to `87` of kind `3`. -/
def thetaChunk3_10 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 3 80 8)

/-- Angular rows `88` to `95` of kind `3`. -/
def thetaChunk3_11 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 3 88 8)

/-- Angular rows `96` to `103` of kind `3`. -/
def thetaChunk3_12 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 3 96 8)

/-- Angular rows `104` to `111` of kind `3`. -/
def thetaChunk3_13 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 3 104 8)

/-- Angular rows `112` to `119` of kind `3`. -/
def thetaChunk3_14 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 3 112 8)

/-- Angular rows `120` to `127` of kind `3`. -/
def thetaChunk3_15 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 3 120 8)

/-- Angular rows `128` to `135` of kind `3`. -/
def thetaChunk3_16 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 3 128 8)

/-- Angular rows `136` to `143` of kind `3`. -/
def thetaChunk3_17 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 3 136 8)

/-- Angular rows `144` to `149` of kind `3`. -/
def thetaChunk3_18 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 3 144 6)

/-- The chunks of kind `3`. -/
def thetaChunks3 : List ℕ :=
  [thetaChunk3_0, thetaChunk3_1, thetaChunk3_2, thetaChunk3_3, thetaChunk3_4, thetaChunk3_5,
  thetaChunk3_6, thetaChunk3_7, thetaChunk3_8, thetaChunk3_9, thetaChunk3_10, thetaChunk3_11,
  thetaChunk3_12, thetaChunk3_13, thetaChunk3_14, thetaChunk3_15, thetaChunk3_16, thetaChunk3_17,
  thetaChunk3_18]

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
