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
# The angular rows of kind 6 at the nodes of the residual rule in `θ`

The rows of `angularChunkBuild` for the indices `l < 150` at the nodes `b π / 1224`, `b ≤ 612`,
in slots of 233 bits, by chunks of 8 rows computed during elaboration.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank NavierStokes.SpectralProfile

/-- Angular rows `0` to `7` of kind `6`. -/
def thetaChunk6_0 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 6 0 8)

/-- Angular rows `8` to `15` of kind `6`. -/
def thetaChunk6_1 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 6 8 8)

/-- Angular rows `16` to `23` of kind `6`. -/
def thetaChunk6_2 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 6 16 8)

/-- Angular rows `24` to `31` of kind `6`. -/
def thetaChunk6_3 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 6 24 8)

/-- Angular rows `32` to `39` of kind `6`. -/
def thetaChunk6_4 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 6 32 8)

/-- Angular rows `40` to `47` of kind `6`. -/
def thetaChunk6_5 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 6 40 8)

/-- Angular rows `48` to `55` of kind `6`. -/
def thetaChunk6_6 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 6 48 8)

/-- Angular rows `56` to `63` of kind `6`. -/
def thetaChunk6_7 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 6 56 8)

/-- Angular rows `64` to `71` of kind `6`. -/
def thetaChunk6_8 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 6 64 8)

/-- Angular rows `72` to `79` of kind `6`. -/
def thetaChunk6_9 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 6 72 8)

/-- Angular rows `80` to `87` of kind `6`. -/
def thetaChunk6_10 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 6 80 8)

/-- Angular rows `88` to `95` of kind `6`. -/
def thetaChunk6_11 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 6 88 8)

/-- Angular rows `96` to `103` of kind `6`. -/
def thetaChunk6_12 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 6 96 8)

/-- Angular rows `104` to `111` of kind `6`. -/
def thetaChunk6_13 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 6 104 8)

/-- Angular rows `112` to `119` of kind `6`. -/
def thetaChunk6_14 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 6 112 8)

/-- Angular rows `120` to `127` of kind `6`. -/
def thetaChunk6_15 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 6 120 8)

/-- Angular rows `128` to `135` of kind `6`. -/
def thetaChunk6_16 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 6 128 8)

/-- Angular rows `136` to `143` of kind `6`. -/
def thetaChunk6_17 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 6 136 8)

/-- Angular rows `144` to `149` of kind `6`. -/
def thetaChunk6_18 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 6 144 6)

/-- The chunks of kind `6`. -/
def thetaChunks6 : List ℕ :=
  [thetaChunk6_0, thetaChunk6_1, thetaChunk6_2, thetaChunk6_3, thetaChunk6_4, thetaChunk6_5,
  thetaChunk6_6, thetaChunk6_7, thetaChunk6_8, thetaChunk6_9, thetaChunk6_10, thetaChunk6_11,
  thetaChunk6_12, thetaChunk6_13, thetaChunk6_14, thetaChunk6_15, thetaChunk6_16, thetaChunk6_17,
  thetaChunk6_18]

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
