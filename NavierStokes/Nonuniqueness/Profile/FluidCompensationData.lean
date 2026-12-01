/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.RefinedDataRadial
public import NavierStokes.Nonuniqueness.Profile.RefinedDataSwirl
public import CAS.Numerics.Binary64Grid
public import CAS.Numerics.PackedLinearAlgebra
public meta import CAS.Numerics.NatLiteral
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Profile.RefinedDataRadial -- shake: keep
meta import NavierStokes.Nonuniqueness.Profile.RefinedDataSwirl -- shake: keep
meta import CAS.Numerics.Binary64Grid -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# Radial and swirl numerators of the refined candidate for the gradient

Every radial and swirl word of the refined candidate is a multiple of `2 ^ (-136)` below `16` in
absolute value. The gradient certificate combines the coefficient rows with the radial modes in
biased slots of `232` bits, so the numerators on the grid with `136` fractional bits are stored at
that width: `fluidGridRow` turns a row of `150` words into its row of biased numerators
(`biasedGridWord`), and the rows are stored in literals of `30` rows, computed during elaboration
from the word rows of `RefinedDataRadial` and `RefinedDataSwirl`. `fluidRadialRowAt m` and
`fluidSwirlRowAt m` read radial row `m` through a balanced `cond` tree and one shift; the
certificates `Certificates.FluidRadialRows*` and `Certificates.FluidSwirlRows*` compare every
stored numerator with the shift decoding of its word (`gridRowCheck`).

`fluidDivergenceRow m` is the row of `3 x m + m x (m - 1) - (m + 1) x (m + 1)` of the radial
numerators `x` (zero outside `m < 1200`), `-2 μ_l` times the polar coefficient after the
overwrite.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- The biased numerators on the grid `2 ^ (-136)` of a row of `150` words, in slots of
`232` bits. -/
def fluidGridRow (row : ℕ) : ℕ :=
  packSlots 232 150 fun l ↦ biasedGridWord 232 136 (CAS.Numerics.slot 64 l row)

/-- Radial rows `0` to `29` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_0 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (0 + r)))

/-- Radial rows `30` to `59` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_1 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (30 + r)))

/-- Radial rows `60` to `89` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_2 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (60 + r)))

/-- Radial rows `90` to `119` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_3 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (90 + r)))

/-- Radial rows `120` to `149` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_4 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (120 + r)))

/-- Radial rows `150` to `179` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_5 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (150 + r)))

/-- Radial rows `180` to `209` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_6 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (180 + r)))

/-- Radial rows `210` to `239` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_7 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (210 + r)))

/-- Radial rows `240` to `269` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_8 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (240 + r)))

/-- Radial rows `270` to `299` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_9 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (270 + r)))

/-- Radial rows `300` to `329` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_10 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (300 + r)))

/-- Radial rows `330` to `359` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_11 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (330 + r)))

/-- Radial rows `360` to `389` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_12 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (360 + r)))

/-- Radial rows `390` to `419` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_13 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (390 + r)))

/-- Radial rows `420` to `449` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_14 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (420 + r)))

/-- Radial rows `450` to `479` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_15 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (450 + r)))

/-- Radial rows `480` to `509` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_16 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (480 + r)))

/-- Radial rows `510` to `539` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_17 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (510 + r)))

/-- Radial rows `540` to `569` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_18 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (540 + r)))

/-- Radial rows `570` to `599` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_19 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (570 + r)))

/-- Radial rows `600` to `629` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_20 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (600 + r)))

/-- Radial rows `630` to `659` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_21 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (630 + r)))

/-- Radial rows `660` to `689` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_22 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (660 + r)))

/-- Radial rows `690` to `719` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_23 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (690 + r)))

/-- Radial rows `720` to `749` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_24 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (720 + r)))

/-- Radial rows `750` to `779` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_25 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (750 + r)))

/-- Radial rows `780` to `809` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_26 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (780 + r)))

/-- Radial rows `810` to `839` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_27 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (810 + r)))

/-- Radial rows `840` to `869` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_28 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (840 + r)))

/-- Radial rows `870` to `899` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_29 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (870 + r)))

/-- Radial rows `900` to `929` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_30 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (900 + r)))

/-- Radial rows `930` to `959` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_31 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (930 + r)))

/-- Radial rows `960` to `989` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_32 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (960 + r)))

/-- Radial rows `990` to `1019` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_33 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (990 + r)))

/-- Radial rows `1020` to `1049` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_34 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (1020 + r)))

/-- Radial rows `1050` to `1079` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_35 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (1050 + r)))

/-- Radial rows `1080` to `1109` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_36 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (1080 + r)))

/-- Radial rows `1110` to `1139` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_37 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (1110 + r)))

/-- Radial rows `1140` to `1169` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_38 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (1140 + r)))

/-- Radial rows `1170` to `1199` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidRadialBlock_39 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedRadialWordRows.getNat (1170 + r)))

/-- Stored block `b` of the radial rows, selected by a balanced `cond` tree. -/
def fluidRadialBlock (b : ℕ) : ℕ :=
  cond (Nat.blt b 20)
    (cond (Nat.blt b 10)
      (cond (Nat.blt b 5)
        (cond (Nat.blt b 2)
          (cond (Nat.blt b 1)
            fluidRadialBlock_0
            fluidRadialBlock_1)
          (cond (Nat.blt b 3)
            fluidRadialBlock_2
            (cond (Nat.blt b 4)
              fluidRadialBlock_3
              fluidRadialBlock_4)))
        (cond (Nat.blt b 7)
          (cond (Nat.blt b 6)
            fluidRadialBlock_5
            fluidRadialBlock_6)
          (cond (Nat.blt b 8)
            fluidRadialBlock_7
            (cond (Nat.blt b 9)
              fluidRadialBlock_8
              fluidRadialBlock_9))))
      (cond (Nat.blt b 15)
        (cond (Nat.blt b 12)
          (cond (Nat.blt b 11)
            fluidRadialBlock_10
            fluidRadialBlock_11)
          (cond (Nat.blt b 13)
            fluidRadialBlock_12
            (cond (Nat.blt b 14)
              fluidRadialBlock_13
              fluidRadialBlock_14)))
        (cond (Nat.blt b 17)
          (cond (Nat.blt b 16)
            fluidRadialBlock_15
            fluidRadialBlock_16)
          (cond (Nat.blt b 18)
            fluidRadialBlock_17
            (cond (Nat.blt b 19)
              fluidRadialBlock_18
              fluidRadialBlock_19)))))
    (cond (Nat.blt b 30)
      (cond (Nat.blt b 25)
        (cond (Nat.blt b 22)
          (cond (Nat.blt b 21)
            fluidRadialBlock_20
            fluidRadialBlock_21)
          (cond (Nat.blt b 23)
            fluidRadialBlock_22
            (cond (Nat.blt b 24)
              fluidRadialBlock_23
              fluidRadialBlock_24)))
        (cond (Nat.blt b 27)
          (cond (Nat.blt b 26)
            fluidRadialBlock_25
            fluidRadialBlock_26)
          (cond (Nat.blt b 28)
            fluidRadialBlock_27
            (cond (Nat.blt b 29)
              fluidRadialBlock_28
              fluidRadialBlock_29))))
      (cond (Nat.blt b 35)
        (cond (Nat.blt b 32)
          (cond (Nat.blt b 31)
            fluidRadialBlock_30
            fluidRadialBlock_31)
          (cond (Nat.blt b 33)
            fluidRadialBlock_32
            (cond (Nat.blt b 34)
              fluidRadialBlock_33
              fluidRadialBlock_34)))
        (cond (Nat.blt b 37)
          (cond (Nat.blt b 36)
            fluidRadialBlock_35
            fluidRadialBlock_36)
          (cond (Nat.blt b 38)
            fluidRadialBlock_37
            (cond (Nat.blt b 39)
              fluidRadialBlock_38
              fluidRadialBlock_39)))))

/-- Radial row `m` on the grid `2 ^ (-136)`, from its stored block. -/
def fluidRadialRowAt (m : ℕ) : ℕ :=
  CAS.Numerics.slot (232 * 150) (m % 30) (fluidRadialBlock (m / 30))

/-- Swirl rows `0` to `29` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_0 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (0 + r)))

/-- Swirl rows `30` to `59` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_1 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (30 + r)))

/-- Swirl rows `60` to `89` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_2 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (60 + r)))

/-- Swirl rows `90` to `119` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_3 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (90 + r)))

/-- Swirl rows `120` to `149` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_4 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (120 + r)))

/-- Swirl rows `150` to `179` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_5 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (150 + r)))

/-- Swirl rows `180` to `209` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_6 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (180 + r)))

/-- Swirl rows `210` to `239` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_7 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (210 + r)))

/-- Swirl rows `240` to `269` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_8 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (240 + r)))

/-- Swirl rows `270` to `299` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_9 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (270 + r)))

/-- Swirl rows `300` to `329` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_10 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (300 + r)))

/-- Swirl rows `330` to `359` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_11 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (330 + r)))

/-- Swirl rows `360` to `389` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_12 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (360 + r)))

/-- Swirl rows `390` to `419` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_13 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (390 + r)))

/-- Swirl rows `420` to `449` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_14 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (420 + r)))

/-- Swirl rows `450` to `479` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_15 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (450 + r)))

/-- Swirl rows `480` to `509` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_16 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (480 + r)))

/-- Swirl rows `510` to `539` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_17 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (510 + r)))

/-- Swirl rows `540` to `569` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_18 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (540 + r)))

/-- Swirl rows `570` to `599` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_19 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (570 + r)))

/-- Swirl rows `600` to `629` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_20 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (600 + r)))

/-- Swirl rows `630` to `659` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_21 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (630 + r)))

/-- Swirl rows `660` to `689` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_22 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (660 + r)))

/-- Swirl rows `690` to `719` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_23 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (690 + r)))

/-- Swirl rows `720` to `749` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_24 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (720 + r)))

/-- Swirl rows `750` to `779` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_25 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (750 + r)))

/-- Swirl rows `780` to `809` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_26 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (780 + r)))

/-- Swirl rows `810` to `839` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_27 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (810 + r)))

/-- Swirl rows `840` to `869` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_28 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (840 + r)))

/-- Swirl rows `870` to `899` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_29 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (870 + r)))

/-- Swirl rows `900` to `929` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_30 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (900 + r)))

/-- Swirl rows `930` to `959` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_31 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (930 + r)))

/-- Swirl rows `960` to `989` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_32 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (960 + r)))

/-- Swirl rows `990` to `1019` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_33 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (990 + r)))

/-- Swirl rows `1020` to `1049` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_34 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (1020 + r)))

/-- Swirl rows `1050` to `1079` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_35 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (1050 + r)))

/-- Swirl rows `1080` to `1109` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_36 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (1080 + r)))

/-- Swirl rows `1110` to `1139` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_37 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (1110 + r)))

/-- Swirl rows `1140` to `1169` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_38 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (1140 + r)))

/-- Swirl rows `1170` to `1199` of the refined candidate, grid `2 ^ (-136)`. -/
def fluidSwirlBlock_39 : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow (refinedSwirlWordRows.getNat (1170 + r)))

/-- Stored block `b` of the swirl rows, selected by a balanced `cond` tree. -/
def fluidSwirlBlock (b : ℕ) : ℕ :=
  cond (Nat.blt b 20)
    (cond (Nat.blt b 10)
      (cond (Nat.blt b 5)
        (cond (Nat.blt b 2)
          (cond (Nat.blt b 1)
            fluidSwirlBlock_0
            fluidSwirlBlock_1)
          (cond (Nat.blt b 3)
            fluidSwirlBlock_2
            (cond (Nat.blt b 4)
              fluidSwirlBlock_3
              fluidSwirlBlock_4)))
        (cond (Nat.blt b 7)
          (cond (Nat.blt b 6)
            fluidSwirlBlock_5
            fluidSwirlBlock_6)
          (cond (Nat.blt b 8)
            fluidSwirlBlock_7
            (cond (Nat.blt b 9)
              fluidSwirlBlock_8
              fluidSwirlBlock_9))))
      (cond (Nat.blt b 15)
        (cond (Nat.blt b 12)
          (cond (Nat.blt b 11)
            fluidSwirlBlock_10
            fluidSwirlBlock_11)
          (cond (Nat.blt b 13)
            fluidSwirlBlock_12
            (cond (Nat.blt b 14)
              fluidSwirlBlock_13
              fluidSwirlBlock_14)))
        (cond (Nat.blt b 17)
          (cond (Nat.blt b 16)
            fluidSwirlBlock_15
            fluidSwirlBlock_16)
          (cond (Nat.blt b 18)
            fluidSwirlBlock_17
            (cond (Nat.blt b 19)
              fluidSwirlBlock_18
              fluidSwirlBlock_19)))))
    (cond (Nat.blt b 30)
      (cond (Nat.blt b 25)
        (cond (Nat.blt b 22)
          (cond (Nat.blt b 21)
            fluidSwirlBlock_20
            fluidSwirlBlock_21)
          (cond (Nat.blt b 23)
            fluidSwirlBlock_22
            (cond (Nat.blt b 24)
              fluidSwirlBlock_23
              fluidSwirlBlock_24)))
        (cond (Nat.blt b 27)
          (cond (Nat.blt b 26)
            fluidSwirlBlock_25
            fluidSwirlBlock_26)
          (cond (Nat.blt b 28)
            fluidSwirlBlock_27
            (cond (Nat.blt b 29)
              fluidSwirlBlock_28
              fluidSwirlBlock_29))))
      (cond (Nat.blt b 35)
        (cond (Nat.blt b 32)
          (cond (Nat.blt b 31)
            fluidSwirlBlock_30
            fluidSwirlBlock_31)
          (cond (Nat.blt b 33)
            fluidSwirlBlock_32
            (cond (Nat.blt b 34)
              fluidSwirlBlock_33
              fluidSwirlBlock_34)))
        (cond (Nat.blt b 37)
          (cond (Nat.blt b 36)
            fluidSwirlBlock_35
            fluidSwirlBlock_36)
          (cond (Nat.blt b 38)
            fluidSwirlBlock_37
            (cond (Nat.blt b 39)
              fluidSwirlBlock_38
              fluidSwirlBlock_39)))))

/-- Swirl row `m` on the grid `2 ^ (-136)`, from its stored block. -/
def fluidSwirlRowAt (m : ℕ) : ℕ :=
  CAS.Numerics.slot (232 * 150) (m % 30) (fluidSwirlBlock (m / 30))

/-- The row of `3 x m + m x (m - 1) - (m + 1) x (m + 1)` of the radial numerators `x`, in
biased slots of `232` bits; rows past the last radial index are zero. -/
def fluidDivergenceRow (m : ℕ) : ℕ :=
  packedRowCombination 232 150 3 (2 ^ 12)
    (fun j ↦ cond (Nat.beq j 0) (2 ^ 12 + 3)
      (cond (Nat.beq j 1) (2 ^ 12 + m) (2 ^ 12 - (m + 1))))
    (fun j ↦ cond (Nat.beq j 0) (cond (Nat.blt m 1200) (fluidRadialRowAt m) (biasRow 232 150))
      (cond (Nat.beq j 1)
        (cond (Nat.beq m 0) (biasRow 232 150) (fluidRadialRowAt (m - 1)))
        (cond (Nat.blt (m + 1) 1200) (fluidRadialRowAt (m + 1)) (biasRow 232 150))))

end NavierStokes.SpectralProfile
