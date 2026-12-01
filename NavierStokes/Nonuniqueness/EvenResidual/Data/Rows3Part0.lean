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
# Stored data rows of the even residual kernel, source 3, rows 0 to 99

The packed data rows `evenDataFast 3 m`, `0 ≤ m < 100`, (the paper pressure of the 19 stored even
fields, slot `150 a + l` of 128 bits), computed during elaboration. Written by
`Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored data row `0` of the source `3`. -/
def evRow3_0 : ℕ :=
  nat_literal_priv% (evenDataFast 3 0)

/-- Stored data row `1` of the source `3`. -/
def evRow3_1 : ℕ :=
  nat_literal_priv% (evenDataFast 3 1)

/-- Stored data row `2` of the source `3`. -/
def evRow3_2 : ℕ :=
  nat_literal_priv% (evenDataFast 3 2)

/-- Stored data row `3` of the source `3`. -/
def evRow3_3 : ℕ :=
  nat_literal_priv% (evenDataFast 3 3)

/-- Stored data row `4` of the source `3`. -/
def evRow3_4 : ℕ :=
  nat_literal_priv% (evenDataFast 3 4)

/-- Stored data row `5` of the source `3`. -/
def evRow3_5 : ℕ :=
  nat_literal_priv% (evenDataFast 3 5)

/-- Stored data row `6` of the source `3`. -/
def evRow3_6 : ℕ :=
  nat_literal_priv% (evenDataFast 3 6)

/-- Stored data row `7` of the source `3`. -/
def evRow3_7 : ℕ :=
  nat_literal_priv% (evenDataFast 3 7)

/-- Stored data row `8` of the source `3`. -/
def evRow3_8 : ℕ :=
  nat_literal_priv% (evenDataFast 3 8)

/-- Stored data row `9` of the source `3`. -/
def evRow3_9 : ℕ :=
  nat_literal_priv% (evenDataFast 3 9)

/-- Stored data row `10` of the source `3`. -/
def evRow3_10 : ℕ :=
  nat_literal_priv% (evenDataFast 3 10)

/-- Stored data row `11` of the source `3`. -/
def evRow3_11 : ℕ :=
  nat_literal_priv% (evenDataFast 3 11)

/-- Stored data row `12` of the source `3`. -/
def evRow3_12 : ℕ :=
  nat_literal_priv% (evenDataFast 3 12)

/-- Stored data row `13` of the source `3`. -/
def evRow3_13 : ℕ :=
  nat_literal_priv% (evenDataFast 3 13)

/-- Stored data row `14` of the source `3`. -/
def evRow3_14 : ℕ :=
  nat_literal_priv% (evenDataFast 3 14)

/-- Stored data row `15` of the source `3`. -/
def evRow3_15 : ℕ :=
  nat_literal_priv% (evenDataFast 3 15)

/-- Stored data row `16` of the source `3`. -/
def evRow3_16 : ℕ :=
  nat_literal_priv% (evenDataFast 3 16)

/-- Stored data row `17` of the source `3`. -/
def evRow3_17 : ℕ :=
  nat_literal_priv% (evenDataFast 3 17)

/-- Stored data row `18` of the source `3`. -/
def evRow3_18 : ℕ :=
  nat_literal_priv% (evenDataFast 3 18)

/-- Stored data row `19` of the source `3`. -/
def evRow3_19 : ℕ :=
  nat_literal_priv% (evenDataFast 3 19)

/-- Stored data row `20` of the source `3`. -/
def evRow3_20 : ℕ :=
  nat_literal_priv% (evenDataFast 3 20)

/-- Stored data row `21` of the source `3`. -/
def evRow3_21 : ℕ :=
  nat_literal_priv% (evenDataFast 3 21)

/-- Stored data row `22` of the source `3`. -/
def evRow3_22 : ℕ :=
  nat_literal_priv% (evenDataFast 3 22)

/-- Stored data row `23` of the source `3`. -/
def evRow3_23 : ℕ :=
  nat_literal_priv% (evenDataFast 3 23)

/-- Stored data row `24` of the source `3`. -/
def evRow3_24 : ℕ :=
  nat_literal_priv% (evenDataFast 3 24)

/-- Stored data row `25` of the source `3`. -/
def evRow3_25 : ℕ :=
  nat_literal_priv% (evenDataFast 3 25)

/-- Stored data row `26` of the source `3`. -/
def evRow3_26 : ℕ :=
  nat_literal_priv% (evenDataFast 3 26)

/-- Stored data row `27` of the source `3`. -/
def evRow3_27 : ℕ :=
  nat_literal_priv% (evenDataFast 3 27)

/-- Stored data row `28` of the source `3`. -/
def evRow3_28 : ℕ :=
  nat_literal_priv% (evenDataFast 3 28)

/-- Stored data row `29` of the source `3`. -/
def evRow3_29 : ℕ :=
  nat_literal_priv% (evenDataFast 3 29)

/-- Stored data row `30` of the source `3`. -/
def evRow3_30 : ℕ :=
  nat_literal_priv% (evenDataFast 3 30)

/-- Stored data row `31` of the source `3`. -/
def evRow3_31 : ℕ :=
  nat_literal_priv% (evenDataFast 3 31)

/-- Stored data row `32` of the source `3`. -/
def evRow3_32 : ℕ :=
  nat_literal_priv% (evenDataFast 3 32)

/-- Stored data row `33` of the source `3`. -/
def evRow3_33 : ℕ :=
  nat_literal_priv% (evenDataFast 3 33)

/-- Stored data row `34` of the source `3`. -/
def evRow3_34 : ℕ :=
  nat_literal_priv% (evenDataFast 3 34)

/-- Stored data row `35` of the source `3`. -/
def evRow3_35 : ℕ :=
  nat_literal_priv% (evenDataFast 3 35)

/-- Stored data row `36` of the source `3`. -/
def evRow3_36 : ℕ :=
  nat_literal_priv% (evenDataFast 3 36)

/-- Stored data row `37` of the source `3`. -/
def evRow3_37 : ℕ :=
  nat_literal_priv% (evenDataFast 3 37)

/-- Stored data row `38` of the source `3`. -/
def evRow3_38 : ℕ :=
  nat_literal_priv% (evenDataFast 3 38)

/-- Stored data row `39` of the source `3`. -/
def evRow3_39 : ℕ :=
  nat_literal_priv% (evenDataFast 3 39)

/-- Stored data row `40` of the source `3`. -/
def evRow3_40 : ℕ :=
  nat_literal_priv% (evenDataFast 3 40)

/-- Stored data row `41` of the source `3`. -/
def evRow3_41 : ℕ :=
  nat_literal_priv% (evenDataFast 3 41)

/-- Stored data row `42` of the source `3`. -/
def evRow3_42 : ℕ :=
  nat_literal_priv% (evenDataFast 3 42)

/-- Stored data row `43` of the source `3`. -/
def evRow3_43 : ℕ :=
  nat_literal_priv% (evenDataFast 3 43)

/-- Stored data row `44` of the source `3`. -/
def evRow3_44 : ℕ :=
  nat_literal_priv% (evenDataFast 3 44)

/-- Stored data row `45` of the source `3`. -/
def evRow3_45 : ℕ :=
  nat_literal_priv% (evenDataFast 3 45)

/-- Stored data row `46` of the source `3`. -/
def evRow3_46 : ℕ :=
  nat_literal_priv% (evenDataFast 3 46)

/-- Stored data row `47` of the source `3`. -/
def evRow3_47 : ℕ :=
  nat_literal_priv% (evenDataFast 3 47)

/-- Stored data row `48` of the source `3`. -/
def evRow3_48 : ℕ :=
  nat_literal_priv% (evenDataFast 3 48)

/-- Stored data row `49` of the source `3`. -/
def evRow3_49 : ℕ :=
  nat_literal_priv% (evenDataFast 3 49)

/-- Stored data row `50` of the source `3`. -/
def evRow3_50 : ℕ :=
  nat_literal_priv% (evenDataFast 3 50)

/-- Stored data row `51` of the source `3`. -/
def evRow3_51 : ℕ :=
  nat_literal_priv% (evenDataFast 3 51)

/-- Stored data row `52` of the source `3`. -/
def evRow3_52 : ℕ :=
  nat_literal_priv% (evenDataFast 3 52)

/-- Stored data row `53` of the source `3`. -/
def evRow3_53 : ℕ :=
  nat_literal_priv% (evenDataFast 3 53)

/-- Stored data row `54` of the source `3`. -/
def evRow3_54 : ℕ :=
  nat_literal_priv% (evenDataFast 3 54)

/-- Stored data row `55` of the source `3`. -/
def evRow3_55 : ℕ :=
  nat_literal_priv% (evenDataFast 3 55)

/-- Stored data row `56` of the source `3`. -/
def evRow3_56 : ℕ :=
  nat_literal_priv% (evenDataFast 3 56)

/-- Stored data row `57` of the source `3`. -/
def evRow3_57 : ℕ :=
  nat_literal_priv% (evenDataFast 3 57)

/-- Stored data row `58` of the source `3`. -/
def evRow3_58 : ℕ :=
  nat_literal_priv% (evenDataFast 3 58)

/-- Stored data row `59` of the source `3`. -/
def evRow3_59 : ℕ :=
  nat_literal_priv% (evenDataFast 3 59)

/-- Stored data row `60` of the source `3`. -/
def evRow3_60 : ℕ :=
  nat_literal_priv% (evenDataFast 3 60)

/-- Stored data row `61` of the source `3`. -/
def evRow3_61 : ℕ :=
  nat_literal_priv% (evenDataFast 3 61)

/-- Stored data row `62` of the source `3`. -/
def evRow3_62 : ℕ :=
  nat_literal_priv% (evenDataFast 3 62)

/-- Stored data row `63` of the source `3`. -/
def evRow3_63 : ℕ :=
  nat_literal_priv% (evenDataFast 3 63)

/-- Stored data row `64` of the source `3`. -/
def evRow3_64 : ℕ :=
  nat_literal_priv% (evenDataFast 3 64)

/-- Stored data row `65` of the source `3`. -/
def evRow3_65 : ℕ :=
  nat_literal_priv% (evenDataFast 3 65)

/-- Stored data row `66` of the source `3`. -/
def evRow3_66 : ℕ :=
  nat_literal_priv% (evenDataFast 3 66)

/-- Stored data row `67` of the source `3`. -/
def evRow3_67 : ℕ :=
  nat_literal_priv% (evenDataFast 3 67)

/-- Stored data row `68` of the source `3`. -/
def evRow3_68 : ℕ :=
  nat_literal_priv% (evenDataFast 3 68)

/-- Stored data row `69` of the source `3`. -/
def evRow3_69 : ℕ :=
  nat_literal_priv% (evenDataFast 3 69)

/-- Stored data row `70` of the source `3`. -/
def evRow3_70 : ℕ :=
  nat_literal_priv% (evenDataFast 3 70)

/-- Stored data row `71` of the source `3`. -/
def evRow3_71 : ℕ :=
  nat_literal_priv% (evenDataFast 3 71)

/-- Stored data row `72` of the source `3`. -/
def evRow3_72 : ℕ :=
  nat_literal_priv% (evenDataFast 3 72)

/-- Stored data row `73` of the source `3`. -/
def evRow3_73 : ℕ :=
  nat_literal_priv% (evenDataFast 3 73)

/-- Stored data row `74` of the source `3`. -/
def evRow3_74 : ℕ :=
  nat_literal_priv% (evenDataFast 3 74)

/-- Stored data row `75` of the source `3`. -/
def evRow3_75 : ℕ :=
  nat_literal_priv% (evenDataFast 3 75)

/-- Stored data row `76` of the source `3`. -/
def evRow3_76 : ℕ :=
  nat_literal_priv% (evenDataFast 3 76)

/-- Stored data row `77` of the source `3`. -/
def evRow3_77 : ℕ :=
  nat_literal_priv% (evenDataFast 3 77)

/-- Stored data row `78` of the source `3`. -/
def evRow3_78 : ℕ :=
  nat_literal_priv% (evenDataFast 3 78)

/-- Stored data row `79` of the source `3`. -/
def evRow3_79 : ℕ :=
  nat_literal_priv% (evenDataFast 3 79)

/-- Stored data row `80` of the source `3`. -/
def evRow3_80 : ℕ :=
  nat_literal_priv% (evenDataFast 3 80)

/-- Stored data row `81` of the source `3`. -/
def evRow3_81 : ℕ :=
  nat_literal_priv% (evenDataFast 3 81)

/-- Stored data row `82` of the source `3`. -/
def evRow3_82 : ℕ :=
  nat_literal_priv% (evenDataFast 3 82)

/-- Stored data row `83` of the source `3`. -/
def evRow3_83 : ℕ :=
  nat_literal_priv% (evenDataFast 3 83)

/-- Stored data row `84` of the source `3`. -/
def evRow3_84 : ℕ :=
  nat_literal_priv% (evenDataFast 3 84)

/-- Stored data row `85` of the source `3`. -/
def evRow3_85 : ℕ :=
  nat_literal_priv% (evenDataFast 3 85)

/-- Stored data row `86` of the source `3`. -/
def evRow3_86 : ℕ :=
  nat_literal_priv% (evenDataFast 3 86)

/-- Stored data row `87` of the source `3`. -/
def evRow3_87 : ℕ :=
  nat_literal_priv% (evenDataFast 3 87)

/-- Stored data row `88` of the source `3`. -/
def evRow3_88 : ℕ :=
  nat_literal_priv% (evenDataFast 3 88)

/-- Stored data row `89` of the source `3`. -/
def evRow3_89 : ℕ :=
  nat_literal_priv% (evenDataFast 3 89)

/-- Stored data row `90` of the source `3`. -/
def evRow3_90 : ℕ :=
  nat_literal_priv% (evenDataFast 3 90)

/-- Stored data row `91` of the source `3`. -/
def evRow3_91 : ℕ :=
  nat_literal_priv% (evenDataFast 3 91)

/-- Stored data row `92` of the source `3`. -/
def evRow3_92 : ℕ :=
  nat_literal_priv% (evenDataFast 3 92)

/-- Stored data row `93` of the source `3`. -/
def evRow3_93 : ℕ :=
  nat_literal_priv% (evenDataFast 3 93)

/-- Stored data row `94` of the source `3`. -/
def evRow3_94 : ℕ :=
  nat_literal_priv% (evenDataFast 3 94)

/-- Stored data row `95` of the source `3`. -/
def evRow3_95 : ℕ :=
  nat_literal_priv% (evenDataFast 3 95)

/-- Stored data row `96` of the source `3`. -/
def evRow3_96 : ℕ :=
  nat_literal_priv% (evenDataFast 3 96)

/-- Stored data row `97` of the source `3`. -/
def evRow3_97 : ℕ :=
  nat_literal_priv% (evenDataFast 3 97)

/-- Stored data row `98` of the source `3`. -/
def evRow3_98 : ℕ :=
  nat_literal_priv% (evenDataFast 3 98)

/-- Stored data row `99` of the source `3`. -/
def evRow3_99 : ℕ :=
  nat_literal_priv% (evenDataFast 3 99)

end NavierStokes.Nonuniqueness.EvenResidual
