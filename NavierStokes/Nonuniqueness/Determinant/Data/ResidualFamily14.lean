/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.NatLiteralPrivate
public import Mathlib.Data.Nat.Notation
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

-- Private compiled producers used by nat_literal_priv% while elaborating these tables.
import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies -- shake: keep
import CAS.Numerics.PackedListComb -- shake: keep
meta import CAS.Numerics.PackedListComb -- shake: keep

/-!
# Stored angular rows of the residual kernel, family 14

The 150 packed rows `resFamRow 14 l`, `l < 150`, of family `14` (the profile polar derivative rows),
computed during elaboration, their list from the first and its sum. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `14`. -/
def resFam14_0 : ℕ :=
  nat_literal_priv% (resFamRow 14 0)

/-- Stored row `1` of family `14`. -/
def resFam14_1 : ℕ :=
  nat_literal_priv% (resFamRow 14 1)

/-- Stored row `2` of family `14`. -/
def resFam14_2 : ℕ :=
  nat_literal_priv% (resFamRow 14 2)

/-- Stored row `3` of family `14`. -/
def resFam14_3 : ℕ :=
  nat_literal_priv% (resFamRow 14 3)

/-- Stored row `4` of family `14`. -/
def resFam14_4 : ℕ :=
  nat_literal_priv% (resFamRow 14 4)

/-- Stored row `5` of family `14`. -/
def resFam14_5 : ℕ :=
  nat_literal_priv% (resFamRow 14 5)

/-- Stored row `6` of family `14`. -/
def resFam14_6 : ℕ :=
  nat_literal_priv% (resFamRow 14 6)

/-- Stored row `7` of family `14`. -/
def resFam14_7 : ℕ :=
  nat_literal_priv% (resFamRow 14 7)

/-- Stored row `8` of family `14`. -/
def resFam14_8 : ℕ :=
  nat_literal_priv% (resFamRow 14 8)

/-- Stored row `9` of family `14`. -/
def resFam14_9 : ℕ :=
  nat_literal_priv% (resFamRow 14 9)

/-- Stored row `10` of family `14`. -/
def resFam14_10 : ℕ :=
  nat_literal_priv% (resFamRow 14 10)

/-- Stored row `11` of family `14`. -/
def resFam14_11 : ℕ :=
  nat_literal_priv% (resFamRow 14 11)

/-- Stored row `12` of family `14`. -/
def resFam14_12 : ℕ :=
  nat_literal_priv% (resFamRow 14 12)

/-- Stored row `13` of family `14`. -/
def resFam14_13 : ℕ :=
  nat_literal_priv% (resFamRow 14 13)

/-- Stored row `14` of family `14`. -/
def resFam14_14 : ℕ :=
  nat_literal_priv% (resFamRow 14 14)

/-- Stored row `15` of family `14`. -/
def resFam14_15 : ℕ :=
  nat_literal_priv% (resFamRow 14 15)

/-- Stored row `16` of family `14`. -/
def resFam14_16 : ℕ :=
  nat_literal_priv% (resFamRow 14 16)

/-- Stored row `17` of family `14`. -/
def resFam14_17 : ℕ :=
  nat_literal_priv% (resFamRow 14 17)

/-- Stored row `18` of family `14`. -/
def resFam14_18 : ℕ :=
  nat_literal_priv% (resFamRow 14 18)

/-- Stored row `19` of family `14`. -/
def resFam14_19 : ℕ :=
  nat_literal_priv% (resFamRow 14 19)

/-- Stored row `20` of family `14`. -/
def resFam14_20 : ℕ :=
  nat_literal_priv% (resFamRow 14 20)

/-- Stored row `21` of family `14`. -/
def resFam14_21 : ℕ :=
  nat_literal_priv% (resFamRow 14 21)

/-- Stored row `22` of family `14`. -/
def resFam14_22 : ℕ :=
  nat_literal_priv% (resFamRow 14 22)

/-- Stored row `23` of family `14`. -/
def resFam14_23 : ℕ :=
  nat_literal_priv% (resFamRow 14 23)

/-- Stored row `24` of family `14`. -/
def resFam14_24 : ℕ :=
  nat_literal_priv% (resFamRow 14 24)

/-- Stored row `25` of family `14`. -/
def resFam14_25 : ℕ :=
  nat_literal_priv% (resFamRow 14 25)

/-- Stored row `26` of family `14`. -/
def resFam14_26 : ℕ :=
  nat_literal_priv% (resFamRow 14 26)

/-- Stored row `27` of family `14`. -/
def resFam14_27 : ℕ :=
  nat_literal_priv% (resFamRow 14 27)

/-- Stored row `28` of family `14`. -/
def resFam14_28 : ℕ :=
  nat_literal_priv% (resFamRow 14 28)

/-- Stored row `29` of family `14`. -/
def resFam14_29 : ℕ :=
  nat_literal_priv% (resFamRow 14 29)

/-- Stored row `30` of family `14`. -/
def resFam14_30 : ℕ :=
  nat_literal_priv% (resFamRow 14 30)

/-- Stored row `31` of family `14`. -/
def resFam14_31 : ℕ :=
  nat_literal_priv% (resFamRow 14 31)

/-- Stored row `32` of family `14`. -/
def resFam14_32 : ℕ :=
  nat_literal_priv% (resFamRow 14 32)

/-- Stored row `33` of family `14`. -/
def resFam14_33 : ℕ :=
  nat_literal_priv% (resFamRow 14 33)

/-- Stored row `34` of family `14`. -/
def resFam14_34 : ℕ :=
  nat_literal_priv% (resFamRow 14 34)

/-- Stored row `35` of family `14`. -/
def resFam14_35 : ℕ :=
  nat_literal_priv% (resFamRow 14 35)

/-- Stored row `36` of family `14`. -/
def resFam14_36 : ℕ :=
  nat_literal_priv% (resFamRow 14 36)

/-- Stored row `37` of family `14`. -/
def resFam14_37 : ℕ :=
  nat_literal_priv% (resFamRow 14 37)

/-- Stored row `38` of family `14`. -/
def resFam14_38 : ℕ :=
  nat_literal_priv% (resFamRow 14 38)

/-- Stored row `39` of family `14`. -/
def resFam14_39 : ℕ :=
  nat_literal_priv% (resFamRow 14 39)

/-- Stored row `40` of family `14`. -/
def resFam14_40 : ℕ :=
  nat_literal_priv% (resFamRow 14 40)

/-- Stored row `41` of family `14`. -/
def resFam14_41 : ℕ :=
  nat_literal_priv% (resFamRow 14 41)

/-- Stored row `42` of family `14`. -/
def resFam14_42 : ℕ :=
  nat_literal_priv% (resFamRow 14 42)

/-- Stored row `43` of family `14`. -/
def resFam14_43 : ℕ :=
  nat_literal_priv% (resFamRow 14 43)

/-- Stored row `44` of family `14`. -/
def resFam14_44 : ℕ :=
  nat_literal_priv% (resFamRow 14 44)

/-- Stored row `45` of family `14`. -/
def resFam14_45 : ℕ :=
  nat_literal_priv% (resFamRow 14 45)

/-- Stored row `46` of family `14`. -/
def resFam14_46 : ℕ :=
  nat_literal_priv% (resFamRow 14 46)

/-- Stored row `47` of family `14`. -/
def resFam14_47 : ℕ :=
  nat_literal_priv% (resFamRow 14 47)

/-- Stored row `48` of family `14`. -/
def resFam14_48 : ℕ :=
  nat_literal_priv% (resFamRow 14 48)

/-- Stored row `49` of family `14`. -/
def resFam14_49 : ℕ :=
  nat_literal_priv% (resFamRow 14 49)

/-- Stored row `50` of family `14`. -/
def resFam14_50 : ℕ :=
  nat_literal_priv% (resFamRow 14 50)

/-- Stored row `51` of family `14`. -/
def resFam14_51 : ℕ :=
  nat_literal_priv% (resFamRow 14 51)

/-- Stored row `52` of family `14`. -/
def resFam14_52 : ℕ :=
  nat_literal_priv% (resFamRow 14 52)

/-- Stored row `53` of family `14`. -/
def resFam14_53 : ℕ :=
  nat_literal_priv% (resFamRow 14 53)

/-- Stored row `54` of family `14`. -/
def resFam14_54 : ℕ :=
  nat_literal_priv% (resFamRow 14 54)

/-- Stored row `55` of family `14`. -/
def resFam14_55 : ℕ :=
  nat_literal_priv% (resFamRow 14 55)

/-- Stored row `56` of family `14`. -/
def resFam14_56 : ℕ :=
  nat_literal_priv% (resFamRow 14 56)

/-- Stored row `57` of family `14`. -/
def resFam14_57 : ℕ :=
  nat_literal_priv% (resFamRow 14 57)

/-- Stored row `58` of family `14`. -/
def resFam14_58 : ℕ :=
  nat_literal_priv% (resFamRow 14 58)

/-- Stored row `59` of family `14`. -/
def resFam14_59 : ℕ :=
  nat_literal_priv% (resFamRow 14 59)

/-- Stored row `60` of family `14`. -/
def resFam14_60 : ℕ :=
  nat_literal_priv% (resFamRow 14 60)

/-- Stored row `61` of family `14`. -/
def resFam14_61 : ℕ :=
  nat_literal_priv% (resFamRow 14 61)

/-- Stored row `62` of family `14`. -/
def resFam14_62 : ℕ :=
  nat_literal_priv% (resFamRow 14 62)

/-- Stored row `63` of family `14`. -/
def resFam14_63 : ℕ :=
  nat_literal_priv% (resFamRow 14 63)

/-- Stored row `64` of family `14`. -/
def resFam14_64 : ℕ :=
  nat_literal_priv% (resFamRow 14 64)

/-- Stored row `65` of family `14`. -/
def resFam14_65 : ℕ :=
  nat_literal_priv% (resFamRow 14 65)

/-- Stored row `66` of family `14`. -/
def resFam14_66 : ℕ :=
  nat_literal_priv% (resFamRow 14 66)

/-- Stored row `67` of family `14`. -/
def resFam14_67 : ℕ :=
  nat_literal_priv% (resFamRow 14 67)

/-- Stored row `68` of family `14`. -/
def resFam14_68 : ℕ :=
  nat_literal_priv% (resFamRow 14 68)

/-- Stored row `69` of family `14`. -/
def resFam14_69 : ℕ :=
  nat_literal_priv% (resFamRow 14 69)

/-- Stored row `70` of family `14`. -/
def resFam14_70 : ℕ :=
  nat_literal_priv% (resFamRow 14 70)

/-- Stored row `71` of family `14`. -/
def resFam14_71 : ℕ :=
  nat_literal_priv% (resFamRow 14 71)

/-- Stored row `72` of family `14`. -/
def resFam14_72 : ℕ :=
  nat_literal_priv% (resFamRow 14 72)

/-- Stored row `73` of family `14`. -/
def resFam14_73 : ℕ :=
  nat_literal_priv% (resFamRow 14 73)

/-- Stored row `74` of family `14`. -/
def resFam14_74 : ℕ :=
  nat_literal_priv% (resFamRow 14 74)

/-- Stored row `75` of family `14`. -/
def resFam14_75 : ℕ :=
  nat_literal_priv% (resFamRow 14 75)

/-- Stored row `76` of family `14`. -/
def resFam14_76 : ℕ :=
  nat_literal_priv% (resFamRow 14 76)

/-- Stored row `77` of family `14`. -/
def resFam14_77 : ℕ :=
  nat_literal_priv% (resFamRow 14 77)

/-- Stored row `78` of family `14`. -/
def resFam14_78 : ℕ :=
  nat_literal_priv% (resFamRow 14 78)

/-- Stored row `79` of family `14`. -/
def resFam14_79 : ℕ :=
  nat_literal_priv% (resFamRow 14 79)

/-- Stored row `80` of family `14`. -/
def resFam14_80 : ℕ :=
  nat_literal_priv% (resFamRow 14 80)

/-- Stored row `81` of family `14`. -/
def resFam14_81 : ℕ :=
  nat_literal_priv% (resFamRow 14 81)

/-- Stored row `82` of family `14`. -/
def resFam14_82 : ℕ :=
  nat_literal_priv% (resFamRow 14 82)

/-- Stored row `83` of family `14`. -/
def resFam14_83 : ℕ :=
  nat_literal_priv% (resFamRow 14 83)

/-- Stored row `84` of family `14`. -/
def resFam14_84 : ℕ :=
  nat_literal_priv% (resFamRow 14 84)

/-- Stored row `85` of family `14`. -/
def resFam14_85 : ℕ :=
  nat_literal_priv% (resFamRow 14 85)

/-- Stored row `86` of family `14`. -/
def resFam14_86 : ℕ :=
  nat_literal_priv% (resFamRow 14 86)

/-- Stored row `87` of family `14`. -/
def resFam14_87 : ℕ :=
  nat_literal_priv% (resFamRow 14 87)

/-- Stored row `88` of family `14`. -/
def resFam14_88 : ℕ :=
  nat_literal_priv% (resFamRow 14 88)

/-- Stored row `89` of family `14`. -/
def resFam14_89 : ℕ :=
  nat_literal_priv% (resFamRow 14 89)

/-- Stored row `90` of family `14`. -/
def resFam14_90 : ℕ :=
  nat_literal_priv% (resFamRow 14 90)

/-- Stored row `91` of family `14`. -/
def resFam14_91 : ℕ :=
  nat_literal_priv% (resFamRow 14 91)

/-- Stored row `92` of family `14`. -/
def resFam14_92 : ℕ :=
  nat_literal_priv% (resFamRow 14 92)

/-- Stored row `93` of family `14`. -/
def resFam14_93 : ℕ :=
  nat_literal_priv% (resFamRow 14 93)

/-- Stored row `94` of family `14`. -/
def resFam14_94 : ℕ :=
  nat_literal_priv% (resFamRow 14 94)

/-- Stored row `95` of family `14`. -/
def resFam14_95 : ℕ :=
  nat_literal_priv% (resFamRow 14 95)

/-- Stored row `96` of family `14`. -/
def resFam14_96 : ℕ :=
  nat_literal_priv% (resFamRow 14 96)

/-- Stored row `97` of family `14`. -/
def resFam14_97 : ℕ :=
  nat_literal_priv% (resFamRow 14 97)

/-- Stored row `98` of family `14`. -/
def resFam14_98 : ℕ :=
  nat_literal_priv% (resFamRow 14 98)

/-- Stored row `99` of family `14`. -/
def resFam14_99 : ℕ :=
  nat_literal_priv% (resFamRow 14 99)

/-- Stored row `100` of family `14`. -/
def resFam14_100 : ℕ :=
  nat_literal_priv% (resFamRow 14 100)

/-- Stored row `101` of family `14`. -/
def resFam14_101 : ℕ :=
  nat_literal_priv% (resFamRow 14 101)

/-- Stored row `102` of family `14`. -/
def resFam14_102 : ℕ :=
  nat_literal_priv% (resFamRow 14 102)

/-- Stored row `103` of family `14`. -/
def resFam14_103 : ℕ :=
  nat_literal_priv% (resFamRow 14 103)

/-- Stored row `104` of family `14`. -/
def resFam14_104 : ℕ :=
  nat_literal_priv% (resFamRow 14 104)

/-- Stored row `105` of family `14`. -/
def resFam14_105 : ℕ :=
  nat_literal_priv% (resFamRow 14 105)

/-- Stored row `106` of family `14`. -/
def resFam14_106 : ℕ :=
  nat_literal_priv% (resFamRow 14 106)

/-- Stored row `107` of family `14`. -/
def resFam14_107 : ℕ :=
  nat_literal_priv% (resFamRow 14 107)

/-- Stored row `108` of family `14`. -/
def resFam14_108 : ℕ :=
  nat_literal_priv% (resFamRow 14 108)

/-- Stored row `109` of family `14`. -/
def resFam14_109 : ℕ :=
  nat_literal_priv% (resFamRow 14 109)

/-- Stored row `110` of family `14`. -/
def resFam14_110 : ℕ :=
  nat_literal_priv% (resFamRow 14 110)

/-- Stored row `111` of family `14`. -/
def resFam14_111 : ℕ :=
  nat_literal_priv% (resFamRow 14 111)

/-- Stored row `112` of family `14`. -/
def resFam14_112 : ℕ :=
  nat_literal_priv% (resFamRow 14 112)

/-- Stored row `113` of family `14`. -/
def resFam14_113 : ℕ :=
  nat_literal_priv% (resFamRow 14 113)

/-- Stored row `114` of family `14`. -/
def resFam14_114 : ℕ :=
  nat_literal_priv% (resFamRow 14 114)

/-- Stored row `115` of family `14`. -/
def resFam14_115 : ℕ :=
  nat_literal_priv% (resFamRow 14 115)

/-- Stored row `116` of family `14`. -/
def resFam14_116 : ℕ :=
  nat_literal_priv% (resFamRow 14 116)

/-- Stored row `117` of family `14`. -/
def resFam14_117 : ℕ :=
  nat_literal_priv% (resFamRow 14 117)

/-- Stored row `118` of family `14`. -/
def resFam14_118 : ℕ :=
  nat_literal_priv% (resFamRow 14 118)

/-- Stored row `119` of family `14`. -/
def resFam14_119 : ℕ :=
  nat_literal_priv% (resFamRow 14 119)

/-- Stored row `120` of family `14`. -/
def resFam14_120 : ℕ :=
  nat_literal_priv% (resFamRow 14 120)

/-- Stored row `121` of family `14`. -/
def resFam14_121 : ℕ :=
  nat_literal_priv% (resFamRow 14 121)

/-- Stored row `122` of family `14`. -/
def resFam14_122 : ℕ :=
  nat_literal_priv% (resFamRow 14 122)

/-- Stored row `123` of family `14`. -/
def resFam14_123 : ℕ :=
  nat_literal_priv% (resFamRow 14 123)

/-- Stored row `124` of family `14`. -/
def resFam14_124 : ℕ :=
  nat_literal_priv% (resFamRow 14 124)

/-- Stored row `125` of family `14`. -/
def resFam14_125 : ℕ :=
  nat_literal_priv% (resFamRow 14 125)

/-- Stored row `126` of family `14`. -/
def resFam14_126 : ℕ :=
  nat_literal_priv% (resFamRow 14 126)

/-- Stored row `127` of family `14`. -/
def resFam14_127 : ℕ :=
  nat_literal_priv% (resFamRow 14 127)

/-- Stored row `128` of family `14`. -/
def resFam14_128 : ℕ :=
  nat_literal_priv% (resFamRow 14 128)

/-- Stored row `129` of family `14`. -/
def resFam14_129 : ℕ :=
  nat_literal_priv% (resFamRow 14 129)

/-- Stored row `130` of family `14`. -/
def resFam14_130 : ℕ :=
  nat_literal_priv% (resFamRow 14 130)

/-- Stored row `131` of family `14`. -/
def resFam14_131 : ℕ :=
  nat_literal_priv% (resFamRow 14 131)

/-- Stored row `132` of family `14`. -/
def resFam14_132 : ℕ :=
  nat_literal_priv% (resFamRow 14 132)

/-- Stored row `133` of family `14`. -/
def resFam14_133 : ℕ :=
  nat_literal_priv% (resFamRow 14 133)

/-- Stored row `134` of family `14`. -/
def resFam14_134 : ℕ :=
  nat_literal_priv% (resFamRow 14 134)

/-- Stored row `135` of family `14`. -/
def resFam14_135 : ℕ :=
  nat_literal_priv% (resFamRow 14 135)

/-- Stored row `136` of family `14`. -/
def resFam14_136 : ℕ :=
  nat_literal_priv% (resFamRow 14 136)

/-- Stored row `137` of family `14`. -/
def resFam14_137 : ℕ :=
  nat_literal_priv% (resFamRow 14 137)

/-- Stored row `138` of family `14`. -/
def resFam14_138 : ℕ :=
  nat_literal_priv% (resFamRow 14 138)

/-- Stored row `139` of family `14`. -/
def resFam14_139 : ℕ :=
  nat_literal_priv% (resFamRow 14 139)

/-- Stored row `140` of family `14`. -/
def resFam14_140 : ℕ :=
  nat_literal_priv% (resFamRow 14 140)

/-- Stored row `141` of family `14`. -/
def resFam14_141 : ℕ :=
  nat_literal_priv% (resFamRow 14 141)

/-- Stored row `142` of family `14`. -/
def resFam14_142 : ℕ :=
  nat_literal_priv% (resFamRow 14 142)

/-- Stored row `143` of family `14`. -/
def resFam14_143 : ℕ :=
  nat_literal_priv% (resFamRow 14 143)

/-- Stored row `144` of family `14`. -/
def resFam14_144 : ℕ :=
  nat_literal_priv% (resFamRow 14 144)

/-- Stored row `145` of family `14`. -/
def resFam14_145 : ℕ :=
  nat_literal_priv% (resFamRow 14 145)

/-- Stored row `146` of family `14`. -/
def resFam14_146 : ℕ :=
  nat_literal_priv% (resFamRow 14 146)

/-- Stored row `147` of family `14`. -/
def resFam14_147 : ℕ :=
  nat_literal_priv% (resFamRow 14 147)

/-- Stored row `148` of family `14`. -/
def resFam14_148 : ℕ :=
  nat_literal_priv% (resFamRow 14 148)

/-- Stored row `149` of family `14`. -/
def resFam14_149 : ℕ :=
  nat_literal_priv% (resFamRow 14 149)

/-- The stored rows of family `14` from the first. -/
def resFamList14 : List ℕ :=
  [resFam14_0, resFam14_1, resFam14_2, resFam14_3, resFam14_4, resFam14_5, resFam14_6, resFam14_7,
    resFam14_8, resFam14_9, resFam14_10, resFam14_11, resFam14_12, resFam14_13, resFam14_14,
    resFam14_15, resFam14_16, resFam14_17, resFam14_18, resFam14_19, resFam14_20, resFam14_21,
    resFam14_22, resFam14_23, resFam14_24, resFam14_25, resFam14_26, resFam14_27, resFam14_28,
    resFam14_29, resFam14_30, resFam14_31, resFam14_32, resFam14_33, resFam14_34, resFam14_35,
    resFam14_36, resFam14_37, resFam14_38, resFam14_39, resFam14_40, resFam14_41, resFam14_42,
    resFam14_43, resFam14_44, resFam14_45, resFam14_46, resFam14_47, resFam14_48, resFam14_49,
    resFam14_50, resFam14_51, resFam14_52, resFam14_53, resFam14_54, resFam14_55, resFam14_56,
    resFam14_57, resFam14_58, resFam14_59, resFam14_60, resFam14_61, resFam14_62, resFam14_63,
    resFam14_64, resFam14_65, resFam14_66, resFam14_67, resFam14_68, resFam14_69, resFam14_70,
    resFam14_71, resFam14_72, resFam14_73, resFam14_74, resFam14_75, resFam14_76, resFam14_77,
    resFam14_78, resFam14_79, resFam14_80, resFam14_81, resFam14_82, resFam14_83, resFam14_84,
    resFam14_85, resFam14_86, resFam14_87, resFam14_88, resFam14_89, resFam14_90, resFam14_91,
    resFam14_92, resFam14_93, resFam14_94, resFam14_95, resFam14_96, resFam14_97, resFam14_98,
    resFam14_99, resFam14_100, resFam14_101, resFam14_102, resFam14_103, resFam14_104,
    resFam14_105, resFam14_106, resFam14_107, resFam14_108, resFam14_109, resFam14_110,
    resFam14_111, resFam14_112, resFam14_113, resFam14_114, resFam14_115, resFam14_116,
    resFam14_117, resFam14_118, resFam14_119, resFam14_120, resFam14_121, resFam14_122,
    resFam14_123, resFam14_124, resFam14_125, resFam14_126, resFam14_127, resFam14_128,
    resFam14_129, resFam14_130, resFam14_131, resFam14_132, resFam14_133, resFam14_134,
    resFam14_135, resFam14_136, resFam14_137, resFam14_138, resFam14_139, resFam14_140,
    resFam14_141, resFam14_142, resFam14_143, resFam14_144, resFam14_145, resFam14_146,
    resFam14_147, resFam14_148, resFam14_149]

/-- The sum of the stored rows of family `14`. -/
def resFamSum14 : ℕ :=
  nat_literal_priv% (listRowSum resFamList14)

end NavierStokes.Nonuniqueness.Determinant
