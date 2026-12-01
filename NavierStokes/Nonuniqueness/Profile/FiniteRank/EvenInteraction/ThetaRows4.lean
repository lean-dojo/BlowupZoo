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
# The angular rows of kind 4 at the nodes of the residual rule in `θ`

The rows of `angularChunkBuild` for the indices `l < 150` at the nodes `b π / 1224`, `b ≤ 612`,
in slots of 233 bits, by chunks of 8 rows computed during elaboration.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank NavierStokes.SpectralProfile

/-- Angular rows `0` to `7` of kind `4`. -/
def thetaChunk4_0 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 4 0 8)

/-- Angular rows `8` to `15` of kind `4`. -/
def thetaChunk4_1 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 4 8 8)

/-- Angular rows `16` to `23` of kind `4`. -/
def thetaChunk4_2 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 4 16 8)

/-- Angular rows `24` to `31` of kind `4`. -/
def thetaChunk4_3 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 4 24 8)

/-- Angular rows `32` to `39` of kind `4`. -/
def thetaChunk4_4 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 4 32 8)

/-- Angular rows `40` to `47` of kind `4`. -/
def thetaChunk4_5 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 4 40 8)

/-- Angular rows `48` to `55` of kind `4`. -/
def thetaChunk4_6 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 4 48 8)

/-- Angular rows `56` to `63` of kind `4`. -/
def thetaChunk4_7 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 4 56 8)

/-- Angular rows `64` to `71` of kind `4`. -/
def thetaChunk4_8 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 4 64 8)

/-- Angular rows `72` to `79` of kind `4`. -/
def thetaChunk4_9 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 4 72 8)

/-- Angular rows `80` to `87` of kind `4`. -/
def thetaChunk4_10 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 4 80 8)

/-- Angular rows `88` to `95` of kind `4`. -/
def thetaChunk4_11 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 4 88 8)

/-- Angular rows `96` to `103` of kind `4`. -/
def thetaChunk4_12 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 4 96 8)

/-- Angular rows `104` to `111` of kind `4`. -/
def thetaChunk4_13 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 4 104 8)

/-- Angular rows `112` to `119` of kind `4`. -/
def thetaChunk4_14 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 4 112 8)

/-- Angular rows `120` to `127` of kind `4`. -/
def thetaChunk4_15 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 4 120 8)

/-- Angular rows `128` to `135` of kind `4`. -/
def thetaChunk4_16 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 4 128 8)

/-- Angular rows `136` to `143` of kind `4`. -/
def thetaChunk4_17 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 4 136 8)

/-- Angular rows `144` to `149` of kind `4`. -/
def thetaChunk4_18 : ℕ :=
  nat_literal% (angularChunkBuild 150 612 trigTableLiteral612 82 233 4 144 6)

/-- The chunks of kind `4`. -/
def thetaChunks4 : List ℕ :=
  [thetaChunk4_0, thetaChunk4_1, thetaChunk4_2, thetaChunk4_3, thetaChunk4_4, thetaChunk4_5,
  thetaChunk4_6, thetaChunk4_7, thetaChunk4_8, thetaChunk4_9, thetaChunk4_10, thetaChunk4_11,
  thetaChunk4_12, thetaChunk4_13, thetaChunk4_14, thetaChunk4_15, thetaChunk4_16, thetaChunk4_17,
  thetaChunk4_18]

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
