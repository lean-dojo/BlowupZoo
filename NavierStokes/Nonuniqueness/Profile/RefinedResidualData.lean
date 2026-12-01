/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.RefinedResidualRows

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Profile.RefinedResidualRows -- shake: keep

/-!
# The data rows of the refined candidate for the residual program

The radial, swirl and pressure words of the refined candidate as rows of numerators on the grid
`2 ^ -120` rounded toward zero, and the polar rows as the rounded overwrite of the radial rows,
stored in chunks of `20` rows computed from the words during elaboration (`nat_literal%`) and
read by a balanced `cond` tree on the chunk index. The literals prove nothing by themselves:
the row checks against the words and the stencil check are separate certificates.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Chunk 0 of the refined radial rows. -/
def refinedRadialChunk0 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 0)

/-- Chunk 1 of the refined radial rows. -/
def refinedRadialChunk1 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 1)

/-- Chunk 2 of the refined radial rows. -/
def refinedRadialChunk2 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 2)

/-- Chunk 3 of the refined radial rows. -/
def refinedRadialChunk3 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 3)

/-- Chunk 4 of the refined radial rows. -/
def refinedRadialChunk4 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 4)

/-- Chunk 5 of the refined radial rows. -/
def refinedRadialChunk5 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 5)

/-- Chunk 6 of the refined radial rows. -/
def refinedRadialChunk6 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 6)

/-- Chunk 7 of the refined radial rows. -/
def refinedRadialChunk7 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 7)

/-- Chunk 8 of the refined radial rows. -/
def refinedRadialChunk8 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 8)

/-- Chunk 9 of the refined radial rows. -/
def refinedRadialChunk9 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 9)

/-- Chunk 10 of the refined radial rows. -/
def refinedRadialChunk10 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 10)

/-- Chunk 11 of the refined radial rows. -/
def refinedRadialChunk11 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 11)

/-- Chunk 12 of the refined radial rows. -/
def refinedRadialChunk12 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 12)

/-- Chunk 13 of the refined radial rows. -/
def refinedRadialChunk13 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 13)

/-- Chunk 14 of the refined radial rows. -/
def refinedRadialChunk14 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 14)

/-- Chunk 15 of the refined radial rows. -/
def refinedRadialChunk15 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 15)

/-- Chunk 16 of the refined radial rows. -/
def refinedRadialChunk16 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 16)

/-- Chunk 17 of the refined radial rows. -/
def refinedRadialChunk17 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 17)

/-- Chunk 18 of the refined radial rows. -/
def refinedRadialChunk18 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 18)

/-- Chunk 19 of the refined radial rows. -/
def refinedRadialChunk19 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 19)

/-- Chunk 20 of the refined radial rows. -/
def refinedRadialChunk20 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 20)

/-- Chunk 21 of the refined radial rows. -/
def refinedRadialChunk21 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 21)

/-- Chunk 22 of the refined radial rows. -/
def refinedRadialChunk22 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 22)

/-- Chunk 23 of the refined radial rows. -/
def refinedRadialChunk23 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 23)

/-- Chunk 24 of the refined radial rows. -/
def refinedRadialChunk24 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 24)

/-- Chunk 25 of the refined radial rows. -/
def refinedRadialChunk25 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 25)

/-- Chunk 26 of the refined radial rows. -/
def refinedRadialChunk26 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 26)

/-- Chunk 27 of the refined radial rows. -/
def refinedRadialChunk27 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 27)

/-- Chunk 28 of the refined radial rows. -/
def refinedRadialChunk28 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 28)

/-- Chunk 29 of the refined radial rows. -/
def refinedRadialChunk29 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 29)

/-- Chunk 30 of the refined radial rows. -/
def refinedRadialChunk30 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 30)

/-- Chunk 31 of the refined radial rows. -/
def refinedRadialChunk31 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 31)

/-- Chunk 32 of the refined radial rows. -/
def refinedRadialChunk32 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 32)

/-- Chunk 33 of the refined radial rows. -/
def refinedRadialChunk33 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 33)

/-- Chunk 34 of the refined radial rows. -/
def refinedRadialChunk34 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 34)

/-- Chunk 35 of the refined radial rows. -/
def refinedRadialChunk35 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 35)

/-- Chunk 36 of the refined radial rows. -/
def refinedRadialChunk36 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 36)

/-- Chunk 37 of the refined radial rows. -/
def refinedRadialChunk37 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 37)

/-- Chunk 38 of the refined radial rows. -/
def refinedRadialChunk38 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 38)

/-- Chunk 39 of the refined radial rows. -/
def refinedRadialChunk39 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 39)

/-- Chunk 40 of the refined radial rows. -/
def refinedRadialChunk40 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 40)

/-- Chunk 41 of the refined radial rows. -/
def refinedRadialChunk41 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 41)

/-- Chunk 42 of the refined radial rows. -/
def refinedRadialChunk42 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 42)

/-- Chunk 43 of the refined radial rows. -/
def refinedRadialChunk43 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 43)

/-- Chunk 44 of the refined radial rows. -/
def refinedRadialChunk44 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 44)

/-- Chunk 45 of the refined radial rows. -/
def refinedRadialChunk45 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 45)

/-- Chunk 46 of the refined radial rows. -/
def refinedRadialChunk46 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 46)

/-- Chunk 47 of the refined radial rows. -/
def refinedRadialChunk47 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 47)

/-- Chunk 48 of the refined radial rows. -/
def refinedRadialChunk48 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 48)

/-- Chunk 49 of the refined radial rows. -/
def refinedRadialChunk49 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 49)

/-- Chunk 50 of the refined radial rows. -/
def refinedRadialChunk50 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 50)

/-- Chunk 51 of the refined radial rows. -/
def refinedRadialChunk51 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 51)

/-- Chunk 52 of the refined radial rows. -/
def refinedRadialChunk52 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 52)

/-- Chunk 53 of the refined radial rows. -/
def refinedRadialChunk53 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 53)

/-- Chunk 54 of the refined radial rows. -/
def refinedRadialChunk54 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 54)

/-- Chunk 55 of the refined radial rows. -/
def refinedRadialChunk55 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 55)

/-- Chunk 56 of the refined radial rows. -/
def refinedRadialChunk56 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 56)

/-- Chunk 57 of the refined radial rows. -/
def refinedRadialChunk57 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 57)

/-- Chunk 58 of the refined radial rows. -/
def refinedRadialChunk58 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 58)

/-- Chunk 59 of the refined radial rows. -/
def refinedRadialChunk59 : ℕ := nat_literal% (truncGridChunk refinedRadialWordRows 20 59)

/-- The chunk `k` of the refined radial rows. -/
def refinedRadialChunk (k : ℕ) : ℕ :=
  cond (Nat.blt k 30)
    (cond (Nat.blt k 15)
      (cond (Nat.blt k 7)
        (cond (Nat.blt k 3)
          (cond (Nat.blt k 1)
            (refinedRadialChunk0)
            (cond (Nat.blt k 2)
              (refinedRadialChunk1)
              (refinedRadialChunk2)))
          (cond (Nat.blt k 5)
            (cond (Nat.blt k 4)
              (refinedRadialChunk3)
              (refinedRadialChunk4))
            (cond (Nat.blt k 6)
              (refinedRadialChunk5)
              (refinedRadialChunk6))))
        (cond (Nat.blt k 11)
          (cond (Nat.blt k 9)
            (cond (Nat.blt k 8)
              (refinedRadialChunk7)
              (refinedRadialChunk8))
            (cond (Nat.blt k 10)
              (refinedRadialChunk9)
              (refinedRadialChunk10)))
          (cond (Nat.blt k 13)
            (cond (Nat.blt k 12)
              (refinedRadialChunk11)
              (refinedRadialChunk12))
            (cond (Nat.blt k 14)
              (refinedRadialChunk13)
              (refinedRadialChunk14)))))
      (cond (Nat.blt k 22)
        (cond (Nat.blt k 18)
          (cond (Nat.blt k 16)
            (refinedRadialChunk15)
            (cond (Nat.blt k 17)
              (refinedRadialChunk16)
              (refinedRadialChunk17)))
          (cond (Nat.blt k 20)
            (cond (Nat.blt k 19)
              (refinedRadialChunk18)
              (refinedRadialChunk19))
            (cond (Nat.blt k 21)
              (refinedRadialChunk20)
              (refinedRadialChunk21))))
        (cond (Nat.blt k 26)
          (cond (Nat.blt k 24)
            (cond (Nat.blt k 23)
              (refinedRadialChunk22)
              (refinedRadialChunk23))
            (cond (Nat.blt k 25)
              (refinedRadialChunk24)
              (refinedRadialChunk25)))
          (cond (Nat.blt k 28)
            (cond (Nat.blt k 27)
              (refinedRadialChunk26)
              (refinedRadialChunk27))
            (cond (Nat.blt k 29)
              (refinedRadialChunk28)
              (refinedRadialChunk29))))))
    (cond (Nat.blt k 45)
      (cond (Nat.blt k 37)
        (cond (Nat.blt k 33)
          (cond (Nat.blt k 31)
            (refinedRadialChunk30)
            (cond (Nat.blt k 32)
              (refinedRadialChunk31)
              (refinedRadialChunk32)))
          (cond (Nat.blt k 35)
            (cond (Nat.blt k 34)
              (refinedRadialChunk33)
              (refinedRadialChunk34))
            (cond (Nat.blt k 36)
              (refinedRadialChunk35)
              (refinedRadialChunk36))))
        (cond (Nat.blt k 41)
          (cond (Nat.blt k 39)
            (cond (Nat.blt k 38)
              (refinedRadialChunk37)
              (refinedRadialChunk38))
            (cond (Nat.blt k 40)
              (refinedRadialChunk39)
              (refinedRadialChunk40)))
          (cond (Nat.blt k 43)
            (cond (Nat.blt k 42)
              (refinedRadialChunk41)
              (refinedRadialChunk42))
            (cond (Nat.blt k 44)
              (refinedRadialChunk43)
              (refinedRadialChunk44)))))
      (cond (Nat.blt k 52)
        (cond (Nat.blt k 48)
          (cond (Nat.blt k 46)
            (refinedRadialChunk45)
            (cond (Nat.blt k 47)
              (refinedRadialChunk46)
              (refinedRadialChunk47)))
          (cond (Nat.blt k 50)
            (cond (Nat.blt k 49)
              (refinedRadialChunk48)
              (refinedRadialChunk49))
            (cond (Nat.blt k 51)
              (refinedRadialChunk50)
              (refinedRadialChunk51))))
        (cond (Nat.blt k 56)
          (cond (Nat.blt k 54)
            (cond (Nat.blt k 53)
              (refinedRadialChunk52)
              (refinedRadialChunk53))
            (cond (Nat.blt k 55)
              (refinedRadialChunk54)
              (refinedRadialChunk55)))
          (cond (Nat.blt k 58)
            (cond (Nat.blt k 57)
              (refinedRadialChunk56)
              (refinedRadialChunk57))
            (cond (Nat.blt k 59)
              (refinedRadialChunk58)
              (refinedRadialChunk59))))))

/-- The refined radial row `m` of truncated numerators. -/
def refinedRadialRow (m : ℕ) : ℕ := slot (224 * 150) (m % 20) (refinedRadialChunk (m / 20))

/-- Chunk 0 of the refined swirl rows. -/
def refinedSwirlChunk0 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 0)

/-- Chunk 1 of the refined swirl rows. -/
def refinedSwirlChunk1 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 1)

/-- Chunk 2 of the refined swirl rows. -/
def refinedSwirlChunk2 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 2)

/-- Chunk 3 of the refined swirl rows. -/
def refinedSwirlChunk3 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 3)

/-- Chunk 4 of the refined swirl rows. -/
def refinedSwirlChunk4 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 4)

/-- Chunk 5 of the refined swirl rows. -/
def refinedSwirlChunk5 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 5)

/-- Chunk 6 of the refined swirl rows. -/
def refinedSwirlChunk6 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 6)

/-- Chunk 7 of the refined swirl rows. -/
def refinedSwirlChunk7 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 7)

/-- Chunk 8 of the refined swirl rows. -/
def refinedSwirlChunk8 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 8)

/-- Chunk 9 of the refined swirl rows. -/
def refinedSwirlChunk9 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 9)

/-- Chunk 10 of the refined swirl rows. -/
def refinedSwirlChunk10 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 10)

/-- Chunk 11 of the refined swirl rows. -/
def refinedSwirlChunk11 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 11)

/-- Chunk 12 of the refined swirl rows. -/
def refinedSwirlChunk12 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 12)

/-- Chunk 13 of the refined swirl rows. -/
def refinedSwirlChunk13 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 13)

/-- Chunk 14 of the refined swirl rows. -/
def refinedSwirlChunk14 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 14)

/-- Chunk 15 of the refined swirl rows. -/
def refinedSwirlChunk15 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 15)

/-- Chunk 16 of the refined swirl rows. -/
def refinedSwirlChunk16 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 16)

/-- Chunk 17 of the refined swirl rows. -/
def refinedSwirlChunk17 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 17)

/-- Chunk 18 of the refined swirl rows. -/
def refinedSwirlChunk18 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 18)

/-- Chunk 19 of the refined swirl rows. -/
def refinedSwirlChunk19 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 19)

/-- Chunk 20 of the refined swirl rows. -/
def refinedSwirlChunk20 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 20)

/-- Chunk 21 of the refined swirl rows. -/
def refinedSwirlChunk21 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 21)

/-- Chunk 22 of the refined swirl rows. -/
def refinedSwirlChunk22 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 22)

/-- Chunk 23 of the refined swirl rows. -/
def refinedSwirlChunk23 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 23)

/-- Chunk 24 of the refined swirl rows. -/
def refinedSwirlChunk24 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 24)

/-- Chunk 25 of the refined swirl rows. -/
def refinedSwirlChunk25 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 25)

/-- Chunk 26 of the refined swirl rows. -/
def refinedSwirlChunk26 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 26)

/-- Chunk 27 of the refined swirl rows. -/
def refinedSwirlChunk27 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 27)

/-- Chunk 28 of the refined swirl rows. -/
def refinedSwirlChunk28 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 28)

/-- Chunk 29 of the refined swirl rows. -/
def refinedSwirlChunk29 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 29)

/-- Chunk 30 of the refined swirl rows. -/
def refinedSwirlChunk30 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 30)

/-- Chunk 31 of the refined swirl rows. -/
def refinedSwirlChunk31 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 31)

/-- Chunk 32 of the refined swirl rows. -/
def refinedSwirlChunk32 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 32)

/-- Chunk 33 of the refined swirl rows. -/
def refinedSwirlChunk33 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 33)

/-- Chunk 34 of the refined swirl rows. -/
def refinedSwirlChunk34 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 34)

/-- Chunk 35 of the refined swirl rows. -/
def refinedSwirlChunk35 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 35)

/-- Chunk 36 of the refined swirl rows. -/
def refinedSwirlChunk36 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 36)

/-- Chunk 37 of the refined swirl rows. -/
def refinedSwirlChunk37 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 37)

/-- Chunk 38 of the refined swirl rows. -/
def refinedSwirlChunk38 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 38)

/-- Chunk 39 of the refined swirl rows. -/
def refinedSwirlChunk39 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 39)

/-- Chunk 40 of the refined swirl rows. -/
def refinedSwirlChunk40 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 40)

/-- Chunk 41 of the refined swirl rows. -/
def refinedSwirlChunk41 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 41)

/-- Chunk 42 of the refined swirl rows. -/
def refinedSwirlChunk42 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 42)

/-- Chunk 43 of the refined swirl rows. -/
def refinedSwirlChunk43 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 43)

/-- Chunk 44 of the refined swirl rows. -/
def refinedSwirlChunk44 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 44)

/-- Chunk 45 of the refined swirl rows. -/
def refinedSwirlChunk45 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 45)

/-- Chunk 46 of the refined swirl rows. -/
def refinedSwirlChunk46 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 46)

/-- Chunk 47 of the refined swirl rows. -/
def refinedSwirlChunk47 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 47)

/-- Chunk 48 of the refined swirl rows. -/
def refinedSwirlChunk48 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 48)

/-- Chunk 49 of the refined swirl rows. -/
def refinedSwirlChunk49 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 49)

/-- Chunk 50 of the refined swirl rows. -/
def refinedSwirlChunk50 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 50)

/-- Chunk 51 of the refined swirl rows. -/
def refinedSwirlChunk51 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 51)

/-- Chunk 52 of the refined swirl rows. -/
def refinedSwirlChunk52 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 52)

/-- Chunk 53 of the refined swirl rows. -/
def refinedSwirlChunk53 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 53)

/-- Chunk 54 of the refined swirl rows. -/
def refinedSwirlChunk54 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 54)

/-- Chunk 55 of the refined swirl rows. -/
def refinedSwirlChunk55 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 55)

/-- Chunk 56 of the refined swirl rows. -/
def refinedSwirlChunk56 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 56)

/-- Chunk 57 of the refined swirl rows. -/
def refinedSwirlChunk57 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 57)

/-- Chunk 58 of the refined swirl rows. -/
def refinedSwirlChunk58 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 58)

/-- Chunk 59 of the refined swirl rows. -/
def refinedSwirlChunk59 : ℕ := nat_literal% (truncGridChunk refinedSwirlWordRows 20 59)

/-- The chunk `k` of the refined swirl rows. -/
def refinedSwirlChunk (k : ℕ) : ℕ :=
  cond (Nat.blt k 30)
    (cond (Nat.blt k 15)
      (cond (Nat.blt k 7)
        (cond (Nat.blt k 3)
          (cond (Nat.blt k 1)
            (refinedSwirlChunk0)
            (cond (Nat.blt k 2)
              (refinedSwirlChunk1)
              (refinedSwirlChunk2)))
          (cond (Nat.blt k 5)
            (cond (Nat.blt k 4)
              (refinedSwirlChunk3)
              (refinedSwirlChunk4))
            (cond (Nat.blt k 6)
              (refinedSwirlChunk5)
              (refinedSwirlChunk6))))
        (cond (Nat.blt k 11)
          (cond (Nat.blt k 9)
            (cond (Nat.blt k 8)
              (refinedSwirlChunk7)
              (refinedSwirlChunk8))
            (cond (Nat.blt k 10)
              (refinedSwirlChunk9)
              (refinedSwirlChunk10)))
          (cond (Nat.blt k 13)
            (cond (Nat.blt k 12)
              (refinedSwirlChunk11)
              (refinedSwirlChunk12))
            (cond (Nat.blt k 14)
              (refinedSwirlChunk13)
              (refinedSwirlChunk14)))))
      (cond (Nat.blt k 22)
        (cond (Nat.blt k 18)
          (cond (Nat.blt k 16)
            (refinedSwirlChunk15)
            (cond (Nat.blt k 17)
              (refinedSwirlChunk16)
              (refinedSwirlChunk17)))
          (cond (Nat.blt k 20)
            (cond (Nat.blt k 19)
              (refinedSwirlChunk18)
              (refinedSwirlChunk19))
            (cond (Nat.blt k 21)
              (refinedSwirlChunk20)
              (refinedSwirlChunk21))))
        (cond (Nat.blt k 26)
          (cond (Nat.blt k 24)
            (cond (Nat.blt k 23)
              (refinedSwirlChunk22)
              (refinedSwirlChunk23))
            (cond (Nat.blt k 25)
              (refinedSwirlChunk24)
              (refinedSwirlChunk25)))
          (cond (Nat.blt k 28)
            (cond (Nat.blt k 27)
              (refinedSwirlChunk26)
              (refinedSwirlChunk27))
            (cond (Nat.blt k 29)
              (refinedSwirlChunk28)
              (refinedSwirlChunk29))))))
    (cond (Nat.blt k 45)
      (cond (Nat.blt k 37)
        (cond (Nat.blt k 33)
          (cond (Nat.blt k 31)
            (refinedSwirlChunk30)
            (cond (Nat.blt k 32)
              (refinedSwirlChunk31)
              (refinedSwirlChunk32)))
          (cond (Nat.blt k 35)
            (cond (Nat.blt k 34)
              (refinedSwirlChunk33)
              (refinedSwirlChunk34))
            (cond (Nat.blt k 36)
              (refinedSwirlChunk35)
              (refinedSwirlChunk36))))
        (cond (Nat.blt k 41)
          (cond (Nat.blt k 39)
            (cond (Nat.blt k 38)
              (refinedSwirlChunk37)
              (refinedSwirlChunk38))
            (cond (Nat.blt k 40)
              (refinedSwirlChunk39)
              (refinedSwirlChunk40)))
          (cond (Nat.blt k 43)
            (cond (Nat.blt k 42)
              (refinedSwirlChunk41)
              (refinedSwirlChunk42))
            (cond (Nat.blt k 44)
              (refinedSwirlChunk43)
              (refinedSwirlChunk44)))))
      (cond (Nat.blt k 52)
        (cond (Nat.blt k 48)
          (cond (Nat.blt k 46)
            (refinedSwirlChunk45)
            (cond (Nat.blt k 47)
              (refinedSwirlChunk46)
              (refinedSwirlChunk47)))
          (cond (Nat.blt k 50)
            (cond (Nat.blt k 49)
              (refinedSwirlChunk48)
              (refinedSwirlChunk49))
            (cond (Nat.blt k 51)
              (refinedSwirlChunk50)
              (refinedSwirlChunk51))))
        (cond (Nat.blt k 56)
          (cond (Nat.blt k 54)
            (cond (Nat.blt k 53)
              (refinedSwirlChunk52)
              (refinedSwirlChunk53))
            (cond (Nat.blt k 55)
              (refinedSwirlChunk54)
              (refinedSwirlChunk55)))
          (cond (Nat.blt k 58)
            (cond (Nat.blt k 57)
              (refinedSwirlChunk56)
              (refinedSwirlChunk57))
            (cond (Nat.blt k 59)
              (refinedSwirlChunk58)
              (refinedSwirlChunk59))))))

/-- The refined swirl row `m` of truncated numerators. -/
def refinedSwirlRow (m : ℕ) : ℕ := slot (224 * 150) (m % 20) (refinedSwirlChunk (m / 20))

/-- Chunk 0 of the refined pressure rows. -/
def refinedPressureChunk0 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 0)

/-- Chunk 1 of the refined pressure rows. -/
def refinedPressureChunk1 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 1)

/-- Chunk 2 of the refined pressure rows. -/
def refinedPressureChunk2 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 2)

/-- Chunk 3 of the refined pressure rows. -/
def refinedPressureChunk3 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 3)

/-- Chunk 4 of the refined pressure rows. -/
def refinedPressureChunk4 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 4)

/-- Chunk 5 of the refined pressure rows. -/
def refinedPressureChunk5 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 5)

/-- Chunk 6 of the refined pressure rows. -/
def refinedPressureChunk6 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 6)

/-- Chunk 7 of the refined pressure rows. -/
def refinedPressureChunk7 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 7)

/-- Chunk 8 of the refined pressure rows. -/
def refinedPressureChunk8 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 8)

/-- Chunk 9 of the refined pressure rows. -/
def refinedPressureChunk9 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 9)

/-- Chunk 10 of the refined pressure rows. -/
def refinedPressureChunk10 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 10)

/-- Chunk 11 of the refined pressure rows. -/
def refinedPressureChunk11 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 11)

/-- Chunk 12 of the refined pressure rows. -/
def refinedPressureChunk12 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 12)

/-- Chunk 13 of the refined pressure rows. -/
def refinedPressureChunk13 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 13)

/-- Chunk 14 of the refined pressure rows. -/
def refinedPressureChunk14 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 14)

/-- Chunk 15 of the refined pressure rows. -/
def refinedPressureChunk15 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 15)

/-- Chunk 16 of the refined pressure rows. -/
def refinedPressureChunk16 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 16)

/-- Chunk 17 of the refined pressure rows. -/
def refinedPressureChunk17 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 17)

/-- Chunk 18 of the refined pressure rows. -/
def refinedPressureChunk18 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 18)

/-- Chunk 19 of the refined pressure rows. -/
def refinedPressureChunk19 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 19)

/-- Chunk 20 of the refined pressure rows. -/
def refinedPressureChunk20 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 20)

/-- Chunk 21 of the refined pressure rows. -/
def refinedPressureChunk21 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 21)

/-- Chunk 22 of the refined pressure rows. -/
def refinedPressureChunk22 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 22)

/-- Chunk 23 of the refined pressure rows. -/
def refinedPressureChunk23 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 23)

/-- Chunk 24 of the refined pressure rows. -/
def refinedPressureChunk24 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 24)

/-- Chunk 25 of the refined pressure rows. -/
def refinedPressureChunk25 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 25)

/-- Chunk 26 of the refined pressure rows. -/
def refinedPressureChunk26 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 26)

/-- Chunk 27 of the refined pressure rows. -/
def refinedPressureChunk27 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 27)

/-- Chunk 28 of the refined pressure rows. -/
def refinedPressureChunk28 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 28)

/-- Chunk 29 of the refined pressure rows. -/
def refinedPressureChunk29 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 29)

/-- Chunk 30 of the refined pressure rows. -/
def refinedPressureChunk30 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 30)

/-- Chunk 31 of the refined pressure rows. -/
def refinedPressureChunk31 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 31)

/-- Chunk 32 of the refined pressure rows. -/
def refinedPressureChunk32 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 32)

/-- Chunk 33 of the refined pressure rows. -/
def refinedPressureChunk33 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 33)

/-- Chunk 34 of the refined pressure rows. -/
def refinedPressureChunk34 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 34)

/-- Chunk 35 of the refined pressure rows. -/
def refinedPressureChunk35 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 35)

/-- Chunk 36 of the refined pressure rows. -/
def refinedPressureChunk36 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 36)

/-- Chunk 37 of the refined pressure rows. -/
def refinedPressureChunk37 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 37)

/-- Chunk 38 of the refined pressure rows. -/
def refinedPressureChunk38 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 38)

/-- Chunk 39 of the refined pressure rows. -/
def refinedPressureChunk39 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 39)

/-- Chunk 40 of the refined pressure rows. -/
def refinedPressureChunk40 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 40)

/-- Chunk 41 of the refined pressure rows. -/
def refinedPressureChunk41 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 41)

/-- Chunk 42 of the refined pressure rows. -/
def refinedPressureChunk42 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 42)

/-- Chunk 43 of the refined pressure rows. -/
def refinedPressureChunk43 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 43)

/-- Chunk 44 of the refined pressure rows. -/
def refinedPressureChunk44 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 44)

/-- Chunk 45 of the refined pressure rows. -/
def refinedPressureChunk45 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 45)

/-- Chunk 46 of the refined pressure rows. -/
def refinedPressureChunk46 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 46)

/-- Chunk 47 of the refined pressure rows. -/
def refinedPressureChunk47 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 47)

/-- Chunk 48 of the refined pressure rows. -/
def refinedPressureChunk48 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 48)

/-- Chunk 49 of the refined pressure rows. -/
def refinedPressureChunk49 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 49)

/-- Chunk 50 of the refined pressure rows. -/
def refinedPressureChunk50 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 50)

/-- Chunk 51 of the refined pressure rows. -/
def refinedPressureChunk51 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 51)

/-- Chunk 52 of the refined pressure rows. -/
def refinedPressureChunk52 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 52)

/-- Chunk 53 of the refined pressure rows. -/
def refinedPressureChunk53 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 53)

/-- Chunk 54 of the refined pressure rows. -/
def refinedPressureChunk54 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 54)

/-- Chunk 55 of the refined pressure rows. -/
def refinedPressureChunk55 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 55)

/-- Chunk 56 of the refined pressure rows. -/
def refinedPressureChunk56 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 56)

/-- Chunk 57 of the refined pressure rows. -/
def refinedPressureChunk57 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 57)

/-- Chunk 58 of the refined pressure rows. -/
def refinedPressureChunk58 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 58)

/-- Chunk 59 of the refined pressure rows. -/
def refinedPressureChunk59 : ℕ := nat_literal% (truncGridChunk refinedPressureWordRows 20 59)

/-- The chunk `k` of the refined pressure rows. -/
def refinedPressureChunk (k : ℕ) : ℕ :=
  cond (Nat.blt k 30)
    (cond (Nat.blt k 15)
      (cond (Nat.blt k 7)
        (cond (Nat.blt k 3)
          (cond (Nat.blt k 1)
            (refinedPressureChunk0)
            (cond (Nat.blt k 2)
              (refinedPressureChunk1)
              (refinedPressureChunk2)))
          (cond (Nat.blt k 5)
            (cond (Nat.blt k 4)
              (refinedPressureChunk3)
              (refinedPressureChunk4))
            (cond (Nat.blt k 6)
              (refinedPressureChunk5)
              (refinedPressureChunk6))))
        (cond (Nat.blt k 11)
          (cond (Nat.blt k 9)
            (cond (Nat.blt k 8)
              (refinedPressureChunk7)
              (refinedPressureChunk8))
            (cond (Nat.blt k 10)
              (refinedPressureChunk9)
              (refinedPressureChunk10)))
          (cond (Nat.blt k 13)
            (cond (Nat.blt k 12)
              (refinedPressureChunk11)
              (refinedPressureChunk12))
            (cond (Nat.blt k 14)
              (refinedPressureChunk13)
              (refinedPressureChunk14)))))
      (cond (Nat.blt k 22)
        (cond (Nat.blt k 18)
          (cond (Nat.blt k 16)
            (refinedPressureChunk15)
            (cond (Nat.blt k 17)
              (refinedPressureChunk16)
              (refinedPressureChunk17)))
          (cond (Nat.blt k 20)
            (cond (Nat.blt k 19)
              (refinedPressureChunk18)
              (refinedPressureChunk19))
            (cond (Nat.blt k 21)
              (refinedPressureChunk20)
              (refinedPressureChunk21))))
        (cond (Nat.blt k 26)
          (cond (Nat.blt k 24)
            (cond (Nat.blt k 23)
              (refinedPressureChunk22)
              (refinedPressureChunk23))
            (cond (Nat.blt k 25)
              (refinedPressureChunk24)
              (refinedPressureChunk25)))
          (cond (Nat.blt k 28)
            (cond (Nat.blt k 27)
              (refinedPressureChunk26)
              (refinedPressureChunk27))
            (cond (Nat.blt k 29)
              (refinedPressureChunk28)
              (refinedPressureChunk29))))))
    (cond (Nat.blt k 45)
      (cond (Nat.blt k 37)
        (cond (Nat.blt k 33)
          (cond (Nat.blt k 31)
            (refinedPressureChunk30)
            (cond (Nat.blt k 32)
              (refinedPressureChunk31)
              (refinedPressureChunk32)))
          (cond (Nat.blt k 35)
            (cond (Nat.blt k 34)
              (refinedPressureChunk33)
              (refinedPressureChunk34))
            (cond (Nat.blt k 36)
              (refinedPressureChunk35)
              (refinedPressureChunk36))))
        (cond (Nat.blt k 41)
          (cond (Nat.blt k 39)
            (cond (Nat.blt k 38)
              (refinedPressureChunk37)
              (refinedPressureChunk38))
            (cond (Nat.blt k 40)
              (refinedPressureChunk39)
              (refinedPressureChunk40)))
          (cond (Nat.blt k 43)
            (cond (Nat.blt k 42)
              (refinedPressureChunk41)
              (refinedPressureChunk42))
            (cond (Nat.blt k 44)
              (refinedPressureChunk43)
              (refinedPressureChunk44)))))
      (cond (Nat.blt k 52)
        (cond (Nat.blt k 48)
          (cond (Nat.blt k 46)
            (refinedPressureChunk45)
            (cond (Nat.blt k 47)
              (refinedPressureChunk46)
              (refinedPressureChunk47)))
          (cond (Nat.blt k 50)
            (cond (Nat.blt k 49)
              (refinedPressureChunk48)
              (refinedPressureChunk49))
            (cond (Nat.blt k 51)
              (refinedPressureChunk50)
              (refinedPressureChunk51))))
        (cond (Nat.blt k 56)
          (cond (Nat.blt k 54)
            (cond (Nat.blt k 53)
              (refinedPressureChunk52)
              (refinedPressureChunk53))
            (cond (Nat.blt k 55)
              (refinedPressureChunk54)
              (refinedPressureChunk55)))
          (cond (Nat.blt k 58)
            (cond (Nat.blt k 57)
              (refinedPressureChunk56)
              (refinedPressureChunk57))
            (cond (Nat.blt k 59)
              (refinedPressureChunk58)
              (refinedPressureChunk59))))))

/-- The refined pressure row `m` of truncated numerators. -/
def refinedPressureRow (m : ℕ) : ℕ := slot (224 * 150) (m % 20) (refinedPressureChunk (m / 20))

/-- Chunk 0 of the refined polar rows. -/
def refinedPolarChunk0 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 0)

/-- Chunk 1 of the refined polar rows. -/
def refinedPolarChunk1 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 1)

/-- Chunk 2 of the refined polar rows. -/
def refinedPolarChunk2 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 2)

/-- Chunk 3 of the refined polar rows. -/
def refinedPolarChunk3 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 3)

/-- Chunk 4 of the refined polar rows. -/
def refinedPolarChunk4 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 4)

/-- Chunk 5 of the refined polar rows. -/
def refinedPolarChunk5 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 5)

/-- Chunk 6 of the refined polar rows. -/
def refinedPolarChunk6 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 6)

/-- Chunk 7 of the refined polar rows. -/
def refinedPolarChunk7 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 7)

/-- Chunk 8 of the refined polar rows. -/
def refinedPolarChunk8 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 8)

/-- Chunk 9 of the refined polar rows. -/
def refinedPolarChunk9 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 9)

/-- Chunk 10 of the refined polar rows. -/
def refinedPolarChunk10 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 10)

/-- Chunk 11 of the refined polar rows. -/
def refinedPolarChunk11 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 11)

/-- Chunk 12 of the refined polar rows. -/
def refinedPolarChunk12 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 12)

/-- Chunk 13 of the refined polar rows. -/
def refinedPolarChunk13 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 13)

/-- Chunk 14 of the refined polar rows. -/
def refinedPolarChunk14 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 14)

/-- Chunk 15 of the refined polar rows. -/
def refinedPolarChunk15 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 15)

/-- Chunk 16 of the refined polar rows. -/
def refinedPolarChunk16 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 16)

/-- Chunk 17 of the refined polar rows. -/
def refinedPolarChunk17 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 17)

/-- Chunk 18 of the refined polar rows. -/
def refinedPolarChunk18 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 18)

/-- Chunk 19 of the refined polar rows. -/
def refinedPolarChunk19 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 19)

/-- Chunk 20 of the refined polar rows. -/
def refinedPolarChunk20 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 20)

/-- Chunk 21 of the refined polar rows. -/
def refinedPolarChunk21 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 21)

/-- Chunk 22 of the refined polar rows. -/
def refinedPolarChunk22 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 22)

/-- Chunk 23 of the refined polar rows. -/
def refinedPolarChunk23 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 23)

/-- Chunk 24 of the refined polar rows. -/
def refinedPolarChunk24 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 24)

/-- Chunk 25 of the refined polar rows. -/
def refinedPolarChunk25 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 25)

/-- Chunk 26 of the refined polar rows. -/
def refinedPolarChunk26 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 26)

/-- Chunk 27 of the refined polar rows. -/
def refinedPolarChunk27 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 27)

/-- Chunk 28 of the refined polar rows. -/
def refinedPolarChunk28 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 28)

/-- Chunk 29 of the refined polar rows. -/
def refinedPolarChunk29 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 29)

/-- Chunk 30 of the refined polar rows. -/
def refinedPolarChunk30 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 30)

/-- Chunk 31 of the refined polar rows. -/
def refinedPolarChunk31 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 31)

/-- Chunk 32 of the refined polar rows. -/
def refinedPolarChunk32 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 32)

/-- Chunk 33 of the refined polar rows. -/
def refinedPolarChunk33 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 33)

/-- Chunk 34 of the refined polar rows. -/
def refinedPolarChunk34 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 34)

/-- Chunk 35 of the refined polar rows. -/
def refinedPolarChunk35 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 35)

/-- Chunk 36 of the refined polar rows. -/
def refinedPolarChunk36 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 36)

/-- Chunk 37 of the refined polar rows. -/
def refinedPolarChunk37 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 37)

/-- Chunk 38 of the refined polar rows. -/
def refinedPolarChunk38 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 38)

/-- Chunk 39 of the refined polar rows. -/
def refinedPolarChunk39 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 39)

/-- Chunk 40 of the refined polar rows. -/
def refinedPolarChunk40 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 40)

/-- Chunk 41 of the refined polar rows. -/
def refinedPolarChunk41 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 41)

/-- Chunk 42 of the refined polar rows. -/
def refinedPolarChunk42 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 42)

/-- Chunk 43 of the refined polar rows. -/
def refinedPolarChunk43 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 43)

/-- Chunk 44 of the refined polar rows. -/
def refinedPolarChunk44 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 44)

/-- Chunk 45 of the refined polar rows. -/
def refinedPolarChunk45 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 45)

/-- Chunk 46 of the refined polar rows. -/
def refinedPolarChunk46 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 46)

/-- Chunk 47 of the refined polar rows. -/
def refinedPolarChunk47 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 47)

/-- Chunk 48 of the refined polar rows. -/
def refinedPolarChunk48 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 48)

/-- Chunk 49 of the refined polar rows. -/
def refinedPolarChunk49 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 49)

/-- Chunk 50 of the refined polar rows. -/
def refinedPolarChunk50 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 50)

/-- Chunk 51 of the refined polar rows. -/
def refinedPolarChunk51 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 51)

/-- Chunk 52 of the refined polar rows. -/
def refinedPolarChunk52 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 52)

/-- Chunk 53 of the refined polar rows. -/
def refinedPolarChunk53 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 53)

/-- Chunk 54 of the refined polar rows. -/
def refinedPolarChunk54 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 54)

/-- Chunk 55 of the refined polar rows. -/
def refinedPolarChunk55 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 55)

/-- Chunk 56 of the refined polar rows. -/
def refinedPolarChunk56 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 56)

/-- Chunk 57 of the refined polar rows. -/
def refinedPolarChunk57 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 57)

/-- Chunk 58 of the refined polar rows. -/
def refinedPolarChunk58 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 58)

/-- Chunk 59 of the refined polar rows. -/
def refinedPolarChunk59 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 59)

/-- Chunk 60 of the refined polar rows. -/
def refinedPolarChunk60 : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) 20 60)

/-- The chunk `k` of the refined polar rows. -/
def refinedPolarChunk (k : ℕ) : ℕ :=
  cond (Nat.blt k 30)
    (cond (Nat.blt k 15)
      (cond (Nat.blt k 7)
        (cond (Nat.blt k 3)
          (cond (Nat.blt k 1)
            (refinedPolarChunk0)
            (cond (Nat.blt k 2)
              (refinedPolarChunk1)
              (refinedPolarChunk2)))
          (cond (Nat.blt k 5)
            (cond (Nat.blt k 4)
              (refinedPolarChunk3)
              (refinedPolarChunk4))
            (cond (Nat.blt k 6)
              (refinedPolarChunk5)
              (refinedPolarChunk6))))
        (cond (Nat.blt k 11)
          (cond (Nat.blt k 9)
            (cond (Nat.blt k 8)
              (refinedPolarChunk7)
              (refinedPolarChunk8))
            (cond (Nat.blt k 10)
              (refinedPolarChunk9)
              (refinedPolarChunk10)))
          (cond (Nat.blt k 13)
            (cond (Nat.blt k 12)
              (refinedPolarChunk11)
              (refinedPolarChunk12))
            (cond (Nat.blt k 14)
              (refinedPolarChunk13)
              (refinedPolarChunk14)))))
      (cond (Nat.blt k 22)
        (cond (Nat.blt k 18)
          (cond (Nat.blt k 16)
            (refinedPolarChunk15)
            (cond (Nat.blt k 17)
              (refinedPolarChunk16)
              (refinedPolarChunk17)))
          (cond (Nat.blt k 20)
            (cond (Nat.blt k 19)
              (refinedPolarChunk18)
              (refinedPolarChunk19))
            (cond (Nat.blt k 21)
              (refinedPolarChunk20)
              (refinedPolarChunk21))))
        (cond (Nat.blt k 26)
          (cond (Nat.blt k 24)
            (cond (Nat.blt k 23)
              (refinedPolarChunk22)
              (refinedPolarChunk23))
            (cond (Nat.blt k 25)
              (refinedPolarChunk24)
              (refinedPolarChunk25)))
          (cond (Nat.blt k 28)
            (cond (Nat.blt k 27)
              (refinedPolarChunk26)
              (refinedPolarChunk27))
            (cond (Nat.blt k 29)
              (refinedPolarChunk28)
              (refinedPolarChunk29))))))
    (cond (Nat.blt k 45)
      (cond (Nat.blt k 37)
        (cond (Nat.blt k 33)
          (cond (Nat.blt k 31)
            (refinedPolarChunk30)
            (cond (Nat.blt k 32)
              (refinedPolarChunk31)
              (refinedPolarChunk32)))
          (cond (Nat.blt k 35)
            (cond (Nat.blt k 34)
              (refinedPolarChunk33)
              (refinedPolarChunk34))
            (cond (Nat.blt k 36)
              (refinedPolarChunk35)
              (refinedPolarChunk36))))
        (cond (Nat.blt k 41)
          (cond (Nat.blt k 39)
            (cond (Nat.blt k 38)
              (refinedPolarChunk37)
              (refinedPolarChunk38))
            (cond (Nat.blt k 40)
              (refinedPolarChunk39)
              (refinedPolarChunk40)))
          (cond (Nat.blt k 43)
            (cond (Nat.blt k 42)
              (refinedPolarChunk41)
              (refinedPolarChunk42))
            (cond (Nat.blt k 44)
              (refinedPolarChunk43)
              (refinedPolarChunk44)))))
      (cond (Nat.blt k 53)
        (cond (Nat.blt k 49)
          (cond (Nat.blt k 47)
            (cond (Nat.blt k 46)
              (refinedPolarChunk45)
              (refinedPolarChunk46))
            (cond (Nat.blt k 48)
              (refinedPolarChunk47)
              (refinedPolarChunk48)))
          (cond (Nat.blt k 51)
            (cond (Nat.blt k 50)
              (refinedPolarChunk49)
              (refinedPolarChunk50))
            (cond (Nat.blt k 52)
              (refinedPolarChunk51)
              (refinedPolarChunk52))))
        (cond (Nat.blt k 57)
          (cond (Nat.blt k 55)
            (cond (Nat.blt k 54)
              (refinedPolarChunk53)
              (refinedPolarChunk54))
            (cond (Nat.blt k 56)
              (refinedPolarChunk55)
              (refinedPolarChunk56)))
          (cond (Nat.blt k 59)
            (cond (Nat.blt k 58)
              (refinedPolarChunk57)
              (refinedPolarChunk58))
            (cond (Nat.blt k 60)
              (refinedPolarChunk59)
              (refinedPolarChunk60))))))

/-- The refined polar row `m`, the rounded overwrite of the radial rows. -/
def refinedPolarRow (m : ℕ) : ℕ := slot (224 * 150) (m % 20) (refinedPolarChunk (m / 20))

end NavierStokes.SpectralProfile
