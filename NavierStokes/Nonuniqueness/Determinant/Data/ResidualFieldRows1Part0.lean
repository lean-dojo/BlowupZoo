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
# Stored data rows of the residual kernel, source 1, rows 0 to 100

The packed data rows `Shifted.dataFast Shifted.Zero.family 1 m`, `0 ≤ m < 101`, of the 25 stored odd
fields (slot `150 a + l` of 128 bits), computed during elaboration. They copy the energy data rows
in modules whose consumers need no other import. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- Stored data row `0` of source `1`. -/
def resFieldRow1_0 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 0)

/-- Stored data row `1` of source `1`. -/
def resFieldRow1_1 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 1)

/-- Stored data row `2` of source `1`. -/
def resFieldRow1_2 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 2)

/-- Stored data row `3` of source `1`. -/
def resFieldRow1_3 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 3)

/-- Stored data row `4` of source `1`. -/
def resFieldRow1_4 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 4)

/-- Stored data row `5` of source `1`. -/
def resFieldRow1_5 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 5)

/-- Stored data row `6` of source `1`. -/
def resFieldRow1_6 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 6)

/-- Stored data row `7` of source `1`. -/
def resFieldRow1_7 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 7)

/-- Stored data row `8` of source `1`. -/
def resFieldRow1_8 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 8)

/-- Stored data row `9` of source `1`. -/
def resFieldRow1_9 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 9)

/-- Stored data row `10` of source `1`. -/
def resFieldRow1_10 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 10)

/-- Stored data row `11` of source `1`. -/
def resFieldRow1_11 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 11)

/-- Stored data row `12` of source `1`. -/
def resFieldRow1_12 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 12)

/-- Stored data row `13` of source `1`. -/
def resFieldRow1_13 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 13)

/-- Stored data row `14` of source `1`. -/
def resFieldRow1_14 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 14)

/-- Stored data row `15` of source `1`. -/
def resFieldRow1_15 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 15)

/-- Stored data row `16` of source `1`. -/
def resFieldRow1_16 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 16)

/-- Stored data row `17` of source `1`. -/
def resFieldRow1_17 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 17)

/-- Stored data row `18` of source `1`. -/
def resFieldRow1_18 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 18)

/-- Stored data row `19` of source `1`. -/
def resFieldRow1_19 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 19)

/-- Stored data row `20` of source `1`. -/
def resFieldRow1_20 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 20)

/-- Stored data row `21` of source `1`. -/
def resFieldRow1_21 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 21)

/-- Stored data row `22` of source `1`. -/
def resFieldRow1_22 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 22)

/-- Stored data row `23` of source `1`. -/
def resFieldRow1_23 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 23)

/-- Stored data row `24` of source `1`. -/
def resFieldRow1_24 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 24)

/-- Stored data row `25` of source `1`. -/
def resFieldRow1_25 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 25)

/-- Stored data row `26` of source `1`. -/
def resFieldRow1_26 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 26)

/-- Stored data row `27` of source `1`. -/
def resFieldRow1_27 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 27)

/-- Stored data row `28` of source `1`. -/
def resFieldRow1_28 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 28)

/-- Stored data row `29` of source `1`. -/
def resFieldRow1_29 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 29)

/-- Stored data row `30` of source `1`. -/
def resFieldRow1_30 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 30)

/-- Stored data row `31` of source `1`. -/
def resFieldRow1_31 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 31)

/-- Stored data row `32` of source `1`. -/
def resFieldRow1_32 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 32)

/-- Stored data row `33` of source `1`. -/
def resFieldRow1_33 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 33)

/-- Stored data row `34` of source `1`. -/
def resFieldRow1_34 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 34)

/-- Stored data row `35` of source `1`. -/
def resFieldRow1_35 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 35)

/-- Stored data row `36` of source `1`. -/
def resFieldRow1_36 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 36)

/-- Stored data row `37` of source `1`. -/
def resFieldRow1_37 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 37)

/-- Stored data row `38` of source `1`. -/
def resFieldRow1_38 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 38)

/-- Stored data row `39` of source `1`. -/
def resFieldRow1_39 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 39)

/-- Stored data row `40` of source `1`. -/
def resFieldRow1_40 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 40)

/-- Stored data row `41` of source `1`. -/
def resFieldRow1_41 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 41)

/-- Stored data row `42` of source `1`. -/
def resFieldRow1_42 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 42)

/-- Stored data row `43` of source `1`. -/
def resFieldRow1_43 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 43)

/-- Stored data row `44` of source `1`. -/
def resFieldRow1_44 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 44)

/-- Stored data row `45` of source `1`. -/
def resFieldRow1_45 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 45)

/-- Stored data row `46` of source `1`. -/
def resFieldRow1_46 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 46)

/-- Stored data row `47` of source `1`. -/
def resFieldRow1_47 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 47)

/-- Stored data row `48` of source `1`. -/
def resFieldRow1_48 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 48)

/-- Stored data row `49` of source `1`. -/
def resFieldRow1_49 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 49)

/-- Stored data row `50` of source `1`. -/
def resFieldRow1_50 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 50)

/-- Stored data row `51` of source `1`. -/
def resFieldRow1_51 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 51)

/-- Stored data row `52` of source `1`. -/
def resFieldRow1_52 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 52)

/-- Stored data row `53` of source `1`. -/
def resFieldRow1_53 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 53)

/-- Stored data row `54` of source `1`. -/
def resFieldRow1_54 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 54)

/-- Stored data row `55` of source `1`. -/
def resFieldRow1_55 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 55)

/-- Stored data row `56` of source `1`. -/
def resFieldRow1_56 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 56)

/-- Stored data row `57` of source `1`. -/
def resFieldRow1_57 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 57)

/-- Stored data row `58` of source `1`. -/
def resFieldRow1_58 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 58)

/-- Stored data row `59` of source `1`. -/
def resFieldRow1_59 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 59)

/-- Stored data row `60` of source `1`. -/
def resFieldRow1_60 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 60)

/-- Stored data row `61` of source `1`. -/
def resFieldRow1_61 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 61)

/-- Stored data row `62` of source `1`. -/
def resFieldRow1_62 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 62)

/-- Stored data row `63` of source `1`. -/
def resFieldRow1_63 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 63)

/-- Stored data row `64` of source `1`. -/
def resFieldRow1_64 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 64)

/-- Stored data row `65` of source `1`. -/
def resFieldRow1_65 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 65)

/-- Stored data row `66` of source `1`. -/
def resFieldRow1_66 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 66)

/-- Stored data row `67` of source `1`. -/
def resFieldRow1_67 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 67)

/-- Stored data row `68` of source `1`. -/
def resFieldRow1_68 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 68)

/-- Stored data row `69` of source `1`. -/
def resFieldRow1_69 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 69)

/-- Stored data row `70` of source `1`. -/
def resFieldRow1_70 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 70)

/-- Stored data row `71` of source `1`. -/
def resFieldRow1_71 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 71)

/-- Stored data row `72` of source `1`. -/
def resFieldRow1_72 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 72)

/-- Stored data row `73` of source `1`. -/
def resFieldRow1_73 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 73)

/-- Stored data row `74` of source `1`. -/
def resFieldRow1_74 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 74)

/-- Stored data row `75` of source `1`. -/
def resFieldRow1_75 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 75)

/-- Stored data row `76` of source `1`. -/
def resFieldRow1_76 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 76)

/-- Stored data row `77` of source `1`. -/
def resFieldRow1_77 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 77)

/-- Stored data row `78` of source `1`. -/
def resFieldRow1_78 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 78)

/-- Stored data row `79` of source `1`. -/
def resFieldRow1_79 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 79)

/-- Stored data row `80` of source `1`. -/
def resFieldRow1_80 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 80)

/-- Stored data row `81` of source `1`. -/
def resFieldRow1_81 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 81)

/-- Stored data row `82` of source `1`. -/
def resFieldRow1_82 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 82)

/-- Stored data row `83` of source `1`. -/
def resFieldRow1_83 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 83)

/-- Stored data row `84` of source `1`. -/
def resFieldRow1_84 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 84)

/-- Stored data row `85` of source `1`. -/
def resFieldRow1_85 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 85)

/-- Stored data row `86` of source `1`. -/
def resFieldRow1_86 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 86)

/-- Stored data row `87` of source `1`. -/
def resFieldRow1_87 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 87)

/-- Stored data row `88` of source `1`. -/
def resFieldRow1_88 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 88)

/-- Stored data row `89` of source `1`. -/
def resFieldRow1_89 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 89)

/-- Stored data row `90` of source `1`. -/
def resFieldRow1_90 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 90)

/-- Stored data row `91` of source `1`. -/
def resFieldRow1_91 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 91)

/-- Stored data row `92` of source `1`. -/
def resFieldRow1_92 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 92)

/-- Stored data row `93` of source `1`. -/
def resFieldRow1_93 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 93)

/-- Stored data row `94` of source `1`. -/
def resFieldRow1_94 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 94)

/-- Stored data row `95` of source `1`. -/
def resFieldRow1_95 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 95)

/-- Stored data row `96` of source `1`. -/
def resFieldRow1_96 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 96)

/-- Stored data row `97` of source `1`. -/
def resFieldRow1_97 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 97)

/-- Stored data row `98` of source `1`. -/
def resFieldRow1_98 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 98)

/-- Stored data row `99` of source `1`. -/
def resFieldRow1_99 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 99)

/-- Stored data row `100` of source `1`. -/
def resFieldRow1_100 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 1 100)

end NavierStokes.Nonuniqueness.Determinant
