/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.NatLiteralPrivate
public import Mathlib.Data.Nat.Notation
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Positivity.Finset

-- Private compiled producers used by nat_literal_priv% while elaborating these tables.
import NavierStokes.Nonuniqueness.EvenResidual.DataRows -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.DataRows -- shake: keep

/-!
# Stored data rows of the even residual kernel, source 1, rows 0 to 100

The packed data rows `evenDataFast 1 m`, `0 ≤ m < 101`, (the doubled polar stencil of the 19 stored
even fields, slot `150 a + l` of 128 bits), computed during elaboration. Written by
`Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored data row `0` of the source `1`. -/
def evRow1_0 : ℕ :=
  nat_literal_priv% (evenDataFast 1 0)

/-- Stored data row `1` of the source `1`. -/
def evRow1_1 : ℕ :=
  nat_literal_priv% (evenDataFast 1 1)

/-- Stored data row `2` of the source `1`. -/
def evRow1_2 : ℕ :=
  nat_literal_priv% (evenDataFast 1 2)

/-- Stored data row `3` of the source `1`. -/
def evRow1_3 : ℕ :=
  nat_literal_priv% (evenDataFast 1 3)

/-- Stored data row `4` of the source `1`. -/
def evRow1_4 : ℕ :=
  nat_literal_priv% (evenDataFast 1 4)

/-- Stored data row `5` of the source `1`. -/
def evRow1_5 : ℕ :=
  nat_literal_priv% (evenDataFast 1 5)

/-- Stored data row `6` of the source `1`. -/
def evRow1_6 : ℕ :=
  nat_literal_priv% (evenDataFast 1 6)

/-- Stored data row `7` of the source `1`. -/
def evRow1_7 : ℕ :=
  nat_literal_priv% (evenDataFast 1 7)

/-- Stored data row `8` of the source `1`. -/
def evRow1_8 : ℕ :=
  nat_literal_priv% (evenDataFast 1 8)

/-- Stored data row `9` of the source `1`. -/
def evRow1_9 : ℕ :=
  nat_literal_priv% (evenDataFast 1 9)

/-- Stored data row `10` of the source `1`. -/
def evRow1_10 : ℕ :=
  nat_literal_priv% (evenDataFast 1 10)

/-- Stored data row `11` of the source `1`. -/
def evRow1_11 : ℕ :=
  nat_literal_priv% (evenDataFast 1 11)

/-- Stored data row `12` of the source `1`. -/
def evRow1_12 : ℕ :=
  nat_literal_priv% (evenDataFast 1 12)

/-- Stored data row `13` of the source `1`. -/
def evRow1_13 : ℕ :=
  nat_literal_priv% (evenDataFast 1 13)

/-- Stored data row `14` of the source `1`. -/
def evRow1_14 : ℕ :=
  nat_literal_priv% (evenDataFast 1 14)

/-- Stored data row `15` of the source `1`. -/
def evRow1_15 : ℕ :=
  nat_literal_priv% (evenDataFast 1 15)

/-- Stored data row `16` of the source `1`. -/
def evRow1_16 : ℕ :=
  nat_literal_priv% (evenDataFast 1 16)

/-- Stored data row `17` of the source `1`. -/
def evRow1_17 : ℕ :=
  nat_literal_priv% (evenDataFast 1 17)

/-- Stored data row `18` of the source `1`. -/
def evRow1_18 : ℕ :=
  nat_literal_priv% (evenDataFast 1 18)

/-- Stored data row `19` of the source `1`. -/
def evRow1_19 : ℕ :=
  nat_literal_priv% (evenDataFast 1 19)

/-- Stored data row `20` of the source `1`. -/
def evRow1_20 : ℕ :=
  nat_literal_priv% (evenDataFast 1 20)

/-- Stored data row `21` of the source `1`. -/
def evRow1_21 : ℕ :=
  nat_literal_priv% (evenDataFast 1 21)

/-- Stored data row `22` of the source `1`. -/
def evRow1_22 : ℕ :=
  nat_literal_priv% (evenDataFast 1 22)

/-- Stored data row `23` of the source `1`. -/
def evRow1_23 : ℕ :=
  nat_literal_priv% (evenDataFast 1 23)

/-- Stored data row `24` of the source `1`. -/
def evRow1_24 : ℕ :=
  nat_literal_priv% (evenDataFast 1 24)

/-- Stored data row `25` of the source `1`. -/
def evRow1_25 : ℕ :=
  nat_literal_priv% (evenDataFast 1 25)

/-- Stored data row `26` of the source `1`. -/
def evRow1_26 : ℕ :=
  nat_literal_priv% (evenDataFast 1 26)

/-- Stored data row `27` of the source `1`. -/
def evRow1_27 : ℕ :=
  nat_literal_priv% (evenDataFast 1 27)

/-- Stored data row `28` of the source `1`. -/
def evRow1_28 : ℕ :=
  nat_literal_priv% (evenDataFast 1 28)

/-- Stored data row `29` of the source `1`. -/
def evRow1_29 : ℕ :=
  nat_literal_priv% (evenDataFast 1 29)

/-- Stored data row `30` of the source `1`. -/
def evRow1_30 : ℕ :=
  nat_literal_priv% (evenDataFast 1 30)

/-- Stored data row `31` of the source `1`. -/
def evRow1_31 : ℕ :=
  nat_literal_priv% (evenDataFast 1 31)

/-- Stored data row `32` of the source `1`. -/
def evRow1_32 : ℕ :=
  nat_literal_priv% (evenDataFast 1 32)

/-- Stored data row `33` of the source `1`. -/
def evRow1_33 : ℕ :=
  nat_literal_priv% (evenDataFast 1 33)

/-- Stored data row `34` of the source `1`. -/
def evRow1_34 : ℕ :=
  nat_literal_priv% (evenDataFast 1 34)

/-- Stored data row `35` of the source `1`. -/
def evRow1_35 : ℕ :=
  nat_literal_priv% (evenDataFast 1 35)

/-- Stored data row `36` of the source `1`. -/
def evRow1_36 : ℕ :=
  nat_literal_priv% (evenDataFast 1 36)

/-- Stored data row `37` of the source `1`. -/
def evRow1_37 : ℕ :=
  nat_literal_priv% (evenDataFast 1 37)

/-- Stored data row `38` of the source `1`. -/
def evRow1_38 : ℕ :=
  nat_literal_priv% (evenDataFast 1 38)

/-- Stored data row `39` of the source `1`. -/
def evRow1_39 : ℕ :=
  nat_literal_priv% (evenDataFast 1 39)

/-- Stored data row `40` of the source `1`. -/
def evRow1_40 : ℕ :=
  nat_literal_priv% (evenDataFast 1 40)

/-- Stored data row `41` of the source `1`. -/
def evRow1_41 : ℕ :=
  nat_literal_priv% (evenDataFast 1 41)

/-- Stored data row `42` of the source `1`. -/
def evRow1_42 : ℕ :=
  nat_literal_priv% (evenDataFast 1 42)

/-- Stored data row `43` of the source `1`. -/
def evRow1_43 : ℕ :=
  nat_literal_priv% (evenDataFast 1 43)

/-- Stored data row `44` of the source `1`. -/
def evRow1_44 : ℕ :=
  nat_literal_priv% (evenDataFast 1 44)

/-- Stored data row `45` of the source `1`. -/
def evRow1_45 : ℕ :=
  nat_literal_priv% (evenDataFast 1 45)

/-- Stored data row `46` of the source `1`. -/
def evRow1_46 : ℕ :=
  nat_literal_priv% (evenDataFast 1 46)

/-- Stored data row `47` of the source `1`. -/
def evRow1_47 : ℕ :=
  nat_literal_priv% (evenDataFast 1 47)

/-- Stored data row `48` of the source `1`. -/
def evRow1_48 : ℕ :=
  nat_literal_priv% (evenDataFast 1 48)

/-- Stored data row `49` of the source `1`. -/
def evRow1_49 : ℕ :=
  nat_literal_priv% (evenDataFast 1 49)

/-- Stored data row `50` of the source `1`. -/
def evRow1_50 : ℕ :=
  nat_literal_priv% (evenDataFast 1 50)

/-- Stored data row `51` of the source `1`. -/
def evRow1_51 : ℕ :=
  nat_literal_priv% (evenDataFast 1 51)

/-- Stored data row `52` of the source `1`. -/
def evRow1_52 : ℕ :=
  nat_literal_priv% (evenDataFast 1 52)

/-- Stored data row `53` of the source `1`. -/
def evRow1_53 : ℕ :=
  nat_literal_priv% (evenDataFast 1 53)

/-- Stored data row `54` of the source `1`. -/
def evRow1_54 : ℕ :=
  nat_literal_priv% (evenDataFast 1 54)

/-- Stored data row `55` of the source `1`. -/
def evRow1_55 : ℕ :=
  nat_literal_priv% (evenDataFast 1 55)

/-- Stored data row `56` of the source `1`. -/
def evRow1_56 : ℕ :=
  nat_literal_priv% (evenDataFast 1 56)

/-- Stored data row `57` of the source `1`. -/
def evRow1_57 : ℕ :=
  nat_literal_priv% (evenDataFast 1 57)

/-- Stored data row `58` of the source `1`. -/
def evRow1_58 : ℕ :=
  nat_literal_priv% (evenDataFast 1 58)

/-- Stored data row `59` of the source `1`. -/
def evRow1_59 : ℕ :=
  nat_literal_priv% (evenDataFast 1 59)

/-- Stored data row `60` of the source `1`. -/
def evRow1_60 : ℕ :=
  nat_literal_priv% (evenDataFast 1 60)

/-- Stored data row `61` of the source `1`. -/
def evRow1_61 : ℕ :=
  nat_literal_priv% (evenDataFast 1 61)

/-- Stored data row `62` of the source `1`. -/
def evRow1_62 : ℕ :=
  nat_literal_priv% (evenDataFast 1 62)

/-- Stored data row `63` of the source `1`. -/
def evRow1_63 : ℕ :=
  nat_literal_priv% (evenDataFast 1 63)

/-- Stored data row `64` of the source `1`. -/
def evRow1_64 : ℕ :=
  nat_literal_priv% (evenDataFast 1 64)

/-- Stored data row `65` of the source `1`. -/
def evRow1_65 : ℕ :=
  nat_literal_priv% (evenDataFast 1 65)

/-- Stored data row `66` of the source `1`. -/
def evRow1_66 : ℕ :=
  nat_literal_priv% (evenDataFast 1 66)

/-- Stored data row `67` of the source `1`. -/
def evRow1_67 : ℕ :=
  nat_literal_priv% (evenDataFast 1 67)

/-- Stored data row `68` of the source `1`. -/
def evRow1_68 : ℕ :=
  nat_literal_priv% (evenDataFast 1 68)

/-- Stored data row `69` of the source `1`. -/
def evRow1_69 : ℕ :=
  nat_literal_priv% (evenDataFast 1 69)

/-- Stored data row `70` of the source `1`. -/
def evRow1_70 : ℕ :=
  nat_literal_priv% (evenDataFast 1 70)

/-- Stored data row `71` of the source `1`. -/
def evRow1_71 : ℕ :=
  nat_literal_priv% (evenDataFast 1 71)

/-- Stored data row `72` of the source `1`. -/
def evRow1_72 : ℕ :=
  nat_literal_priv% (evenDataFast 1 72)

/-- Stored data row `73` of the source `1`. -/
def evRow1_73 : ℕ :=
  nat_literal_priv% (evenDataFast 1 73)

/-- Stored data row `74` of the source `1`. -/
def evRow1_74 : ℕ :=
  nat_literal_priv% (evenDataFast 1 74)

/-- Stored data row `75` of the source `1`. -/
def evRow1_75 : ℕ :=
  nat_literal_priv% (evenDataFast 1 75)

/-- Stored data row `76` of the source `1`. -/
def evRow1_76 : ℕ :=
  nat_literal_priv% (evenDataFast 1 76)

/-- Stored data row `77` of the source `1`. -/
def evRow1_77 : ℕ :=
  nat_literal_priv% (evenDataFast 1 77)

/-- Stored data row `78` of the source `1`. -/
def evRow1_78 : ℕ :=
  nat_literal_priv% (evenDataFast 1 78)

/-- Stored data row `79` of the source `1`. -/
def evRow1_79 : ℕ :=
  nat_literal_priv% (evenDataFast 1 79)

/-- Stored data row `80` of the source `1`. -/
def evRow1_80 : ℕ :=
  nat_literal_priv% (evenDataFast 1 80)

/-- Stored data row `81` of the source `1`. -/
def evRow1_81 : ℕ :=
  nat_literal_priv% (evenDataFast 1 81)

/-- Stored data row `82` of the source `1`. -/
def evRow1_82 : ℕ :=
  nat_literal_priv% (evenDataFast 1 82)

/-- Stored data row `83` of the source `1`. -/
def evRow1_83 : ℕ :=
  nat_literal_priv% (evenDataFast 1 83)

/-- Stored data row `84` of the source `1`. -/
def evRow1_84 : ℕ :=
  nat_literal_priv% (evenDataFast 1 84)

/-- Stored data row `85` of the source `1`. -/
def evRow1_85 : ℕ :=
  nat_literal_priv% (evenDataFast 1 85)

/-- Stored data row `86` of the source `1`. -/
def evRow1_86 : ℕ :=
  nat_literal_priv% (evenDataFast 1 86)

/-- Stored data row `87` of the source `1`. -/
def evRow1_87 : ℕ :=
  nat_literal_priv% (evenDataFast 1 87)

/-- Stored data row `88` of the source `1`. -/
def evRow1_88 : ℕ :=
  nat_literal_priv% (evenDataFast 1 88)

/-- Stored data row `89` of the source `1`. -/
def evRow1_89 : ℕ :=
  nat_literal_priv% (evenDataFast 1 89)

/-- Stored data row `90` of the source `1`. -/
def evRow1_90 : ℕ :=
  nat_literal_priv% (evenDataFast 1 90)

/-- Stored data row `91` of the source `1`. -/
def evRow1_91 : ℕ :=
  nat_literal_priv% (evenDataFast 1 91)

/-- Stored data row `92` of the source `1`. -/
def evRow1_92 : ℕ :=
  nat_literal_priv% (evenDataFast 1 92)

/-- Stored data row `93` of the source `1`. -/
def evRow1_93 : ℕ :=
  nat_literal_priv% (evenDataFast 1 93)

/-- Stored data row `94` of the source `1`. -/
def evRow1_94 : ℕ :=
  nat_literal_priv% (evenDataFast 1 94)

/-- Stored data row `95` of the source `1`. -/
def evRow1_95 : ℕ :=
  nat_literal_priv% (evenDataFast 1 95)

/-- Stored data row `96` of the source `1`. -/
def evRow1_96 : ℕ :=
  nat_literal_priv% (evenDataFast 1 96)

/-- Stored data row `97` of the source `1`. -/
def evRow1_97 : ℕ :=
  nat_literal_priv% (evenDataFast 1 97)

/-- Stored data row `98` of the source `1`. -/
def evRow1_98 : ℕ :=
  nat_literal_priv% (evenDataFast 1 98)

/-- Stored data row `99` of the source `1`. -/
def evRow1_99 : ℕ :=
  nat_literal_priv% (evenDataFast 1 99)

/-- Stored data row `100` of the source `1`. -/
def evRow1_100 : ℕ :=
  nat_literal_priv% (evenDataFast 1 100)

end NavierStokes.Nonuniqueness.EvenResidual
