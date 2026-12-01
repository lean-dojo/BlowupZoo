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
# The angular rows of kind 5 at the nodes of the residual rule in `θ`

The rows of `angularChunkBuild` for the indices `l < 150` at the nodes `b π / 1224`, `b ≤ 612`,
in slots of 233 bits, by chunks of 8 rows computed during elaboration.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank NavierStokes.SpectralProfile

/-- Angular rows `0` to `7` of kind `5`. -/
def thetaChunk5_0 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 5 0 8)

/-- Angular rows `8` to `15` of kind `5`. -/
def thetaChunk5_1 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 5 8 8)

/-- Angular rows `16` to `23` of kind `5`. -/
def thetaChunk5_2 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 5 16 8)

/-- Angular rows `24` to `31` of kind `5`. -/
def thetaChunk5_3 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 5 24 8)

/-- Angular rows `32` to `39` of kind `5`. -/
def thetaChunk5_4 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 5 32 8)

/-- Angular rows `40` to `47` of kind `5`. -/
def thetaChunk5_5 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 5 40 8)

/-- Angular rows `48` to `55` of kind `5`. -/
def thetaChunk5_6 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 5 48 8)

/-- Angular rows `56` to `63` of kind `5`. -/
def thetaChunk5_7 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 5 56 8)

/-- Angular rows `64` to `71` of kind `5`. -/
def thetaChunk5_8 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 5 64 8)

/-- Angular rows `72` to `79` of kind `5`. -/
def thetaChunk5_9 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 5 72 8)

/-- Angular rows `80` to `87` of kind `5`. -/
def thetaChunk5_10 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 5 80 8)

/-- Angular rows `88` to `95` of kind `5`. -/
def thetaChunk5_11 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 5 88 8)

/-- Angular rows `96` to `103` of kind `5`. -/
def thetaChunk5_12 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 5 96 8)

/-- Angular rows `104` to `111` of kind `5`. -/
def thetaChunk5_13 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 5 104 8)

/-- Angular rows `112` to `119` of kind `5`. -/
def thetaChunk5_14 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 5 112 8)

/-- Angular rows `120` to `127` of kind `5`. -/
def thetaChunk5_15 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 5 120 8)

/-- Angular rows `128` to `135` of kind `5`. -/
def thetaChunk5_16 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 5 128 8)

/-- Angular rows `136` to `143` of kind `5`. -/
def thetaChunk5_17 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 5 136 8)

/-- Angular rows `144` to `149` of kind `5`. -/
def thetaChunk5_18 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 5 144 6)

/-- The chunks of kind `5`. -/
def thetaChunks5 : List ℕ :=
  [thetaChunk5_0, thetaChunk5_1, thetaChunk5_2, thetaChunk5_3, thetaChunk5_4, thetaChunk5_5,
  thetaChunk5_6, thetaChunk5_7, thetaChunk5_8, thetaChunk5_9, thetaChunk5_10, thetaChunk5_11,
  thetaChunk5_12, thetaChunk5_13, thetaChunk5_14, thetaChunk5_15, thetaChunk5_16, thetaChunk5_17,
  thetaChunk5_18]

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
