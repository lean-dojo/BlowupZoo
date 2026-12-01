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
# Stored data rows of the residual kernel, source 0, rows 0 to 100

The packed data rows `Shifted.dataFast Shifted.Zero.family 0 m`, `0 ≤ m < 101`, of the 25 stored odd
fields (slot `150 a + l` of 128 bits), computed during elaboration. They copy the energy data rows
in modules whose consumers need no other import. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- Stored data row `0` of source `0`. -/
def resFieldRow0_0 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 0)

/-- Stored data row `1` of source `0`. -/
def resFieldRow0_1 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 1)

/-- Stored data row `2` of source `0`. -/
def resFieldRow0_2 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 2)

/-- Stored data row `3` of source `0`. -/
def resFieldRow0_3 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 3)

/-- Stored data row `4` of source `0`. -/
def resFieldRow0_4 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 4)

/-- Stored data row `5` of source `0`. -/
def resFieldRow0_5 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 5)

/-- Stored data row `6` of source `0`. -/
def resFieldRow0_6 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 6)

/-- Stored data row `7` of source `0`. -/
def resFieldRow0_7 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 7)

/-- Stored data row `8` of source `0`. -/
def resFieldRow0_8 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 8)

/-- Stored data row `9` of source `0`. -/
def resFieldRow0_9 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 9)

/-- Stored data row `10` of source `0`. -/
def resFieldRow0_10 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 10)

/-- Stored data row `11` of source `0`. -/
def resFieldRow0_11 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 11)

/-- Stored data row `12` of source `0`. -/
def resFieldRow0_12 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 12)

/-- Stored data row `13` of source `0`. -/
def resFieldRow0_13 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 13)

/-- Stored data row `14` of source `0`. -/
def resFieldRow0_14 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 14)

/-- Stored data row `15` of source `0`. -/
def resFieldRow0_15 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 15)

/-- Stored data row `16` of source `0`. -/
def resFieldRow0_16 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 16)

/-- Stored data row `17` of source `0`. -/
def resFieldRow0_17 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 17)

/-- Stored data row `18` of source `0`. -/
def resFieldRow0_18 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 18)

/-- Stored data row `19` of source `0`. -/
def resFieldRow0_19 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 19)

/-- Stored data row `20` of source `0`. -/
def resFieldRow0_20 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 20)

/-- Stored data row `21` of source `0`. -/
def resFieldRow0_21 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 21)

/-- Stored data row `22` of source `0`. -/
def resFieldRow0_22 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 22)

/-- Stored data row `23` of source `0`. -/
def resFieldRow0_23 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 23)

/-- Stored data row `24` of source `0`. -/
def resFieldRow0_24 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 24)

/-- Stored data row `25` of source `0`. -/
def resFieldRow0_25 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 25)

/-- Stored data row `26` of source `0`. -/
def resFieldRow0_26 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 26)

/-- Stored data row `27` of source `0`. -/
def resFieldRow0_27 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 27)

/-- Stored data row `28` of source `0`. -/
def resFieldRow0_28 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 28)

/-- Stored data row `29` of source `0`. -/
def resFieldRow0_29 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 29)

/-- Stored data row `30` of source `0`. -/
def resFieldRow0_30 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 30)

/-- Stored data row `31` of source `0`. -/
def resFieldRow0_31 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 31)

/-- Stored data row `32` of source `0`. -/
def resFieldRow0_32 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 32)

/-- Stored data row `33` of source `0`. -/
def resFieldRow0_33 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 33)

/-- Stored data row `34` of source `0`. -/
def resFieldRow0_34 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 34)

/-- Stored data row `35` of source `0`. -/
def resFieldRow0_35 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 35)

/-- Stored data row `36` of source `0`. -/
def resFieldRow0_36 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 36)

/-- Stored data row `37` of source `0`. -/
def resFieldRow0_37 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 37)

/-- Stored data row `38` of source `0`. -/
def resFieldRow0_38 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 38)

/-- Stored data row `39` of source `0`. -/
def resFieldRow0_39 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 39)

/-- Stored data row `40` of source `0`. -/
def resFieldRow0_40 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 40)

/-- Stored data row `41` of source `0`. -/
def resFieldRow0_41 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 41)

/-- Stored data row `42` of source `0`. -/
def resFieldRow0_42 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 42)

/-- Stored data row `43` of source `0`. -/
def resFieldRow0_43 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 43)

/-- Stored data row `44` of source `0`. -/
def resFieldRow0_44 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 44)

/-- Stored data row `45` of source `0`. -/
def resFieldRow0_45 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 45)

/-- Stored data row `46` of source `0`. -/
def resFieldRow0_46 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 46)

/-- Stored data row `47` of source `0`. -/
def resFieldRow0_47 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 47)

/-- Stored data row `48` of source `0`. -/
def resFieldRow0_48 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 48)

/-- Stored data row `49` of source `0`. -/
def resFieldRow0_49 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 49)

/-- Stored data row `50` of source `0`. -/
def resFieldRow0_50 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 50)

/-- Stored data row `51` of source `0`. -/
def resFieldRow0_51 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 51)

/-- Stored data row `52` of source `0`. -/
def resFieldRow0_52 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 52)

/-- Stored data row `53` of source `0`. -/
def resFieldRow0_53 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 53)

/-- Stored data row `54` of source `0`. -/
def resFieldRow0_54 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 54)

/-- Stored data row `55` of source `0`. -/
def resFieldRow0_55 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 55)

/-- Stored data row `56` of source `0`. -/
def resFieldRow0_56 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 56)

/-- Stored data row `57` of source `0`. -/
def resFieldRow0_57 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 57)

/-- Stored data row `58` of source `0`. -/
def resFieldRow0_58 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 58)

/-- Stored data row `59` of source `0`. -/
def resFieldRow0_59 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 59)

/-- Stored data row `60` of source `0`. -/
def resFieldRow0_60 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 60)

/-- Stored data row `61` of source `0`. -/
def resFieldRow0_61 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 61)

/-- Stored data row `62` of source `0`. -/
def resFieldRow0_62 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 62)

/-- Stored data row `63` of source `0`. -/
def resFieldRow0_63 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 63)

/-- Stored data row `64` of source `0`. -/
def resFieldRow0_64 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 64)

/-- Stored data row `65` of source `0`. -/
def resFieldRow0_65 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 65)

/-- Stored data row `66` of source `0`. -/
def resFieldRow0_66 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 66)

/-- Stored data row `67` of source `0`. -/
def resFieldRow0_67 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 67)

/-- Stored data row `68` of source `0`. -/
def resFieldRow0_68 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 68)

/-- Stored data row `69` of source `0`. -/
def resFieldRow0_69 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 69)

/-- Stored data row `70` of source `0`. -/
def resFieldRow0_70 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 70)

/-- Stored data row `71` of source `0`. -/
def resFieldRow0_71 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 71)

/-- Stored data row `72` of source `0`. -/
def resFieldRow0_72 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 72)

/-- Stored data row `73` of source `0`. -/
def resFieldRow0_73 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 73)

/-- Stored data row `74` of source `0`. -/
def resFieldRow0_74 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 74)

/-- Stored data row `75` of source `0`. -/
def resFieldRow0_75 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 75)

/-- Stored data row `76` of source `0`. -/
def resFieldRow0_76 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 76)

/-- Stored data row `77` of source `0`. -/
def resFieldRow0_77 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 77)

/-- Stored data row `78` of source `0`. -/
def resFieldRow0_78 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 78)

/-- Stored data row `79` of source `0`. -/
def resFieldRow0_79 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 79)

/-- Stored data row `80` of source `0`. -/
def resFieldRow0_80 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 80)

/-- Stored data row `81` of source `0`. -/
def resFieldRow0_81 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 81)

/-- Stored data row `82` of source `0`. -/
def resFieldRow0_82 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 82)

/-- Stored data row `83` of source `0`. -/
def resFieldRow0_83 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 83)

/-- Stored data row `84` of source `0`. -/
def resFieldRow0_84 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 84)

/-- Stored data row `85` of source `0`. -/
def resFieldRow0_85 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 85)

/-- Stored data row `86` of source `0`. -/
def resFieldRow0_86 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 86)

/-- Stored data row `87` of source `0`. -/
def resFieldRow0_87 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 87)

/-- Stored data row `88` of source `0`. -/
def resFieldRow0_88 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 88)

/-- Stored data row `89` of source `0`. -/
def resFieldRow0_89 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 89)

/-- Stored data row `90` of source `0`. -/
def resFieldRow0_90 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 90)

/-- Stored data row `91` of source `0`. -/
def resFieldRow0_91 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 91)

/-- Stored data row `92` of source `0`. -/
def resFieldRow0_92 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 92)

/-- Stored data row `93` of source `0`. -/
def resFieldRow0_93 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 93)

/-- Stored data row `94` of source `0`. -/
def resFieldRow0_94 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 94)

/-- Stored data row `95` of source `0`. -/
def resFieldRow0_95 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 95)

/-- Stored data row `96` of source `0`. -/
def resFieldRow0_96 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 96)

/-- Stored data row `97` of source `0`. -/
def resFieldRow0_97 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 97)

/-- Stored data row `98` of source `0`. -/
def resFieldRow0_98 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 98)

/-- Stored data row `99` of source `0`. -/
def resFieldRow0_99 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 99)

/-- Stored data row `100` of source `0`. -/
def resFieldRow0_100 : ℕ :=
  nat_literal_priv% (Shifted.dataFast Shifted.Zero.family 0 100)

end NavierStokes.Nonuniqueness.Determinant
