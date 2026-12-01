/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.NatLiteralPrivate
public import Mathlib.Data.Nat.Notation
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Private compiled producers used by nat_literal_priv% while elaborating these tables.
import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyData -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyData -- shake: keep
import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.Family -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.Family -- shake: keep

/-!
# Stored data rows of the residual kernel, source 2, rows 0 to 100

The packed data rows `Shifted.dataFast Shifted.Zero.family 2 m`, `0 ≤ m < 101`, of the 25 stored odd
fields (slot `150 a + l` of 128 bits), computed during elaboration. They copy the energy data rows
in modules whose consumers need no other import. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- Stored data row `0` of source `2`. -/
def resFieldRow2_0 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 0)

/-- Stored data row `1` of source `2`. -/
def resFieldRow2_1 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 1)

/-- Stored data row `2` of source `2`. -/
def resFieldRow2_2 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 2)

/-- Stored data row `3` of source `2`. -/
def resFieldRow2_3 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 3)

/-- Stored data row `4` of source `2`. -/
def resFieldRow2_4 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 4)

/-- Stored data row `5` of source `2`. -/
def resFieldRow2_5 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 5)

/-- Stored data row `6` of source `2`. -/
def resFieldRow2_6 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 6)

/-- Stored data row `7` of source `2`. -/
def resFieldRow2_7 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 7)

/-- Stored data row `8` of source `2`. -/
def resFieldRow2_8 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 8)

/-- Stored data row `9` of source `2`. -/
def resFieldRow2_9 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 9)

/-- Stored data row `10` of source `2`. -/
def resFieldRow2_10 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 10)

/-- Stored data row `11` of source `2`. -/
def resFieldRow2_11 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 11)

/-- Stored data row `12` of source `2`. -/
def resFieldRow2_12 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 12)

/-- Stored data row `13` of source `2`. -/
def resFieldRow2_13 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 13)

/-- Stored data row `14` of source `2`. -/
def resFieldRow2_14 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 14)

/-- Stored data row `15` of source `2`. -/
def resFieldRow2_15 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 15)

/-- Stored data row `16` of source `2`. -/
def resFieldRow2_16 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 16)

/-- Stored data row `17` of source `2`. -/
def resFieldRow2_17 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 17)

/-- Stored data row `18` of source `2`. -/
def resFieldRow2_18 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 18)

/-- Stored data row `19` of source `2`. -/
def resFieldRow2_19 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 19)

/-- Stored data row `20` of source `2`. -/
def resFieldRow2_20 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 20)

/-- Stored data row `21` of source `2`. -/
def resFieldRow2_21 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 21)

/-- Stored data row `22` of source `2`. -/
def resFieldRow2_22 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 22)

/-- Stored data row `23` of source `2`. -/
def resFieldRow2_23 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 23)

/-- Stored data row `24` of source `2`. -/
def resFieldRow2_24 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 24)

/-- Stored data row `25` of source `2`. -/
def resFieldRow2_25 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 25)

/-- Stored data row `26` of source `2`. -/
def resFieldRow2_26 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 26)

/-- Stored data row `27` of source `2`. -/
def resFieldRow2_27 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 27)

/-- Stored data row `28` of source `2`. -/
def resFieldRow2_28 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 28)

/-- Stored data row `29` of source `2`. -/
def resFieldRow2_29 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 29)

/-- Stored data row `30` of source `2`. -/
def resFieldRow2_30 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 30)

/-- Stored data row `31` of source `2`. -/
def resFieldRow2_31 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 31)

/-- Stored data row `32` of source `2`. -/
def resFieldRow2_32 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 32)

/-- Stored data row `33` of source `2`. -/
def resFieldRow2_33 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 33)

/-- Stored data row `34` of source `2`. -/
def resFieldRow2_34 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 34)

/-- Stored data row `35` of source `2`. -/
def resFieldRow2_35 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 35)

/-- Stored data row `36` of source `2`. -/
def resFieldRow2_36 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 36)

/-- Stored data row `37` of source `2`. -/
def resFieldRow2_37 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 37)

/-- Stored data row `38` of source `2`. -/
def resFieldRow2_38 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 38)

/-- Stored data row `39` of source `2`. -/
def resFieldRow2_39 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 39)

/-- Stored data row `40` of source `2`. -/
def resFieldRow2_40 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 40)

/-- Stored data row `41` of source `2`. -/
def resFieldRow2_41 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 41)

/-- Stored data row `42` of source `2`. -/
def resFieldRow2_42 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 42)

/-- Stored data row `43` of source `2`. -/
def resFieldRow2_43 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 43)

/-- Stored data row `44` of source `2`. -/
def resFieldRow2_44 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 44)

/-- Stored data row `45` of source `2`. -/
def resFieldRow2_45 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 45)

/-- Stored data row `46` of source `2`. -/
def resFieldRow2_46 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 46)

/-- Stored data row `47` of source `2`. -/
def resFieldRow2_47 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 47)

/-- Stored data row `48` of source `2`. -/
def resFieldRow2_48 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 48)

/-- Stored data row `49` of source `2`. -/
def resFieldRow2_49 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 49)

/-- Stored data row `50` of source `2`. -/
def resFieldRow2_50 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 50)

/-- Stored data row `51` of source `2`. -/
def resFieldRow2_51 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 51)

/-- Stored data row `52` of source `2`. -/
def resFieldRow2_52 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 52)

/-- Stored data row `53` of source `2`. -/
def resFieldRow2_53 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 53)

/-- Stored data row `54` of source `2`. -/
def resFieldRow2_54 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 54)

/-- Stored data row `55` of source `2`. -/
def resFieldRow2_55 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 55)

/-- Stored data row `56` of source `2`. -/
def resFieldRow2_56 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 56)

/-- Stored data row `57` of source `2`. -/
def resFieldRow2_57 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 57)

/-- Stored data row `58` of source `2`. -/
def resFieldRow2_58 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 58)

/-- Stored data row `59` of source `2`. -/
def resFieldRow2_59 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 59)

/-- Stored data row `60` of source `2`. -/
def resFieldRow2_60 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 60)

/-- Stored data row `61` of source `2`. -/
def resFieldRow2_61 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 61)

/-- Stored data row `62` of source `2`. -/
def resFieldRow2_62 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 62)

/-- Stored data row `63` of source `2`. -/
def resFieldRow2_63 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 63)

/-- Stored data row `64` of source `2`. -/
def resFieldRow2_64 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 64)

/-- Stored data row `65` of source `2`. -/
def resFieldRow2_65 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 65)

/-- Stored data row `66` of source `2`. -/
def resFieldRow2_66 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 66)

/-- Stored data row `67` of source `2`. -/
def resFieldRow2_67 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 67)

/-- Stored data row `68` of source `2`. -/
def resFieldRow2_68 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 68)

/-- Stored data row `69` of source `2`. -/
def resFieldRow2_69 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 69)

/-- Stored data row `70` of source `2`. -/
def resFieldRow2_70 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 70)

/-- Stored data row `71` of source `2`. -/
def resFieldRow2_71 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 71)

/-- Stored data row `72` of source `2`. -/
def resFieldRow2_72 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 72)

/-- Stored data row `73` of source `2`. -/
def resFieldRow2_73 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 73)

/-- Stored data row `74` of source `2`. -/
def resFieldRow2_74 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 74)

/-- Stored data row `75` of source `2`. -/
def resFieldRow2_75 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 75)

/-- Stored data row `76` of source `2`. -/
def resFieldRow2_76 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 76)

/-- Stored data row `77` of source `2`. -/
def resFieldRow2_77 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 77)

/-- Stored data row `78` of source `2`. -/
def resFieldRow2_78 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 78)

/-- Stored data row `79` of source `2`. -/
def resFieldRow2_79 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 79)

/-- Stored data row `80` of source `2`. -/
def resFieldRow2_80 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 80)

/-- Stored data row `81` of source `2`. -/
def resFieldRow2_81 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 81)

/-- Stored data row `82` of source `2`. -/
def resFieldRow2_82 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 82)

/-- Stored data row `83` of source `2`. -/
def resFieldRow2_83 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 83)

/-- Stored data row `84` of source `2`. -/
def resFieldRow2_84 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 84)

/-- Stored data row `85` of source `2`. -/
def resFieldRow2_85 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 85)

/-- Stored data row `86` of source `2`. -/
def resFieldRow2_86 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 86)

/-- Stored data row `87` of source `2`. -/
def resFieldRow2_87 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 87)

/-- Stored data row `88` of source `2`. -/
def resFieldRow2_88 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 88)

/-- Stored data row `89` of source `2`. -/
def resFieldRow2_89 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 89)

/-- Stored data row `90` of source `2`. -/
def resFieldRow2_90 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 90)

/-- Stored data row `91` of source `2`. -/
def resFieldRow2_91 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 91)

/-- Stored data row `92` of source `2`. -/
def resFieldRow2_92 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 92)

/-- Stored data row `93` of source `2`. -/
def resFieldRow2_93 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 93)

/-- Stored data row `94` of source `2`. -/
def resFieldRow2_94 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 94)

/-- Stored data row `95` of source `2`. -/
def resFieldRow2_95 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 95)

/-- Stored data row `96` of source `2`. -/
def resFieldRow2_96 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 96)

/-- Stored data row `97` of source `2`. -/
def resFieldRow2_97 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 97)

/-- Stored data row `98` of source `2`. -/
def resFieldRow2_98 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 98)

/-- Stored data row `99` of source `2`. -/
def resFieldRow2_99 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 99)

/-- Stored data row `100` of source `2`. -/
def resFieldRow2_100 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 2 100)

end NavierStokes.Nonuniqueness.Determinant
