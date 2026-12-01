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
# Stored angular rows of the residual kernel, family 7

The 150 packed rows `resFamRow 7 l`, `l < 150`, of family `7` (the pressure rows), computed during
elaboration, their list from the first and its sum. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `7`. -/
def resFam7_0 : ℕ :=
  nat_literal_priv% (resFamRow 7 0)

/-- Stored row `1` of family `7`. -/
def resFam7_1 : ℕ :=
  nat_literal_priv% (resFamRow 7 1)

/-- Stored row `2` of family `7`. -/
def resFam7_2 : ℕ :=
  nat_literal_priv% (resFamRow 7 2)

/-- Stored row `3` of family `7`. -/
def resFam7_3 : ℕ :=
  nat_literal_priv% (resFamRow 7 3)

/-- Stored row `4` of family `7`. -/
def resFam7_4 : ℕ :=
  nat_literal_priv% (resFamRow 7 4)

/-- Stored row `5` of family `7`. -/
def resFam7_5 : ℕ :=
  nat_literal_priv% (resFamRow 7 5)

/-- Stored row `6` of family `7`. -/
def resFam7_6 : ℕ :=
  nat_literal_priv% (resFamRow 7 6)

/-- Stored row `7` of family `7`. -/
def resFam7_7 : ℕ :=
  nat_literal_priv% (resFamRow 7 7)

/-- Stored row `8` of family `7`. -/
def resFam7_8 : ℕ :=
  nat_literal_priv% (resFamRow 7 8)

/-- Stored row `9` of family `7`. -/
def resFam7_9 : ℕ :=
  nat_literal_priv% (resFamRow 7 9)

/-- Stored row `10` of family `7`. -/
def resFam7_10 : ℕ :=
  nat_literal_priv% (resFamRow 7 10)

/-- Stored row `11` of family `7`. -/
def resFam7_11 : ℕ :=
  nat_literal_priv% (resFamRow 7 11)

/-- Stored row `12` of family `7`. -/
def resFam7_12 : ℕ :=
  nat_literal_priv% (resFamRow 7 12)

/-- Stored row `13` of family `7`. -/
def resFam7_13 : ℕ :=
  nat_literal_priv% (resFamRow 7 13)

/-- Stored row `14` of family `7`. -/
def resFam7_14 : ℕ :=
  nat_literal_priv% (resFamRow 7 14)

/-- Stored row `15` of family `7`. -/
def resFam7_15 : ℕ :=
  nat_literal_priv% (resFamRow 7 15)

/-- Stored row `16` of family `7`. -/
def resFam7_16 : ℕ :=
  nat_literal_priv% (resFamRow 7 16)

/-- Stored row `17` of family `7`. -/
def resFam7_17 : ℕ :=
  nat_literal_priv% (resFamRow 7 17)

/-- Stored row `18` of family `7`. -/
def resFam7_18 : ℕ :=
  nat_literal_priv% (resFamRow 7 18)

/-- Stored row `19` of family `7`. -/
def resFam7_19 : ℕ :=
  nat_literal_priv% (resFamRow 7 19)

/-- Stored row `20` of family `7`. -/
def resFam7_20 : ℕ :=
  nat_literal_priv% (resFamRow 7 20)

/-- Stored row `21` of family `7`. -/
def resFam7_21 : ℕ :=
  nat_literal_priv% (resFamRow 7 21)

/-- Stored row `22` of family `7`. -/
def resFam7_22 : ℕ :=
  nat_literal_priv% (resFamRow 7 22)

/-- Stored row `23` of family `7`. -/
def resFam7_23 : ℕ :=
  nat_literal_priv% (resFamRow 7 23)

/-- Stored row `24` of family `7`. -/
def resFam7_24 : ℕ :=
  nat_literal_priv% (resFamRow 7 24)

/-- Stored row `25` of family `7`. -/
def resFam7_25 : ℕ :=
  nat_literal_priv% (resFamRow 7 25)

/-- Stored row `26` of family `7`. -/
def resFam7_26 : ℕ :=
  nat_literal_priv% (resFamRow 7 26)

/-- Stored row `27` of family `7`. -/
def resFam7_27 : ℕ :=
  nat_literal_priv% (resFamRow 7 27)

/-- Stored row `28` of family `7`. -/
def resFam7_28 : ℕ :=
  nat_literal_priv% (resFamRow 7 28)

/-- Stored row `29` of family `7`. -/
def resFam7_29 : ℕ :=
  nat_literal_priv% (resFamRow 7 29)

/-- Stored row `30` of family `7`. -/
def resFam7_30 : ℕ :=
  nat_literal_priv% (resFamRow 7 30)

/-- Stored row `31` of family `7`. -/
def resFam7_31 : ℕ :=
  nat_literal_priv% (resFamRow 7 31)

/-- Stored row `32` of family `7`. -/
def resFam7_32 : ℕ :=
  nat_literal_priv% (resFamRow 7 32)

/-- Stored row `33` of family `7`. -/
def resFam7_33 : ℕ :=
  nat_literal_priv% (resFamRow 7 33)

/-- Stored row `34` of family `7`. -/
def resFam7_34 : ℕ :=
  nat_literal_priv% (resFamRow 7 34)

/-- Stored row `35` of family `7`. -/
def resFam7_35 : ℕ :=
  nat_literal_priv% (resFamRow 7 35)

/-- Stored row `36` of family `7`. -/
def resFam7_36 : ℕ :=
  nat_literal_priv% (resFamRow 7 36)

/-- Stored row `37` of family `7`. -/
def resFam7_37 : ℕ :=
  nat_literal_priv% (resFamRow 7 37)

/-- Stored row `38` of family `7`. -/
def resFam7_38 : ℕ :=
  nat_literal_priv% (resFamRow 7 38)

/-- Stored row `39` of family `7`. -/
def resFam7_39 : ℕ :=
  nat_literal_priv% (resFamRow 7 39)

/-- Stored row `40` of family `7`. -/
def resFam7_40 : ℕ :=
  nat_literal_priv% (resFamRow 7 40)

/-- Stored row `41` of family `7`. -/
def resFam7_41 : ℕ :=
  nat_literal_priv% (resFamRow 7 41)

/-- Stored row `42` of family `7`. -/
def resFam7_42 : ℕ :=
  nat_literal_priv% (resFamRow 7 42)

/-- Stored row `43` of family `7`. -/
def resFam7_43 : ℕ :=
  nat_literal_priv% (resFamRow 7 43)

/-- Stored row `44` of family `7`. -/
def resFam7_44 : ℕ :=
  nat_literal_priv% (resFamRow 7 44)

/-- Stored row `45` of family `7`. -/
def resFam7_45 : ℕ :=
  nat_literal_priv% (resFamRow 7 45)

/-- Stored row `46` of family `7`. -/
def resFam7_46 : ℕ :=
  nat_literal_priv% (resFamRow 7 46)

/-- Stored row `47` of family `7`. -/
def resFam7_47 : ℕ :=
  nat_literal_priv% (resFamRow 7 47)

/-- Stored row `48` of family `7`. -/
def resFam7_48 : ℕ :=
  nat_literal_priv% (resFamRow 7 48)

/-- Stored row `49` of family `7`. -/
def resFam7_49 : ℕ :=
  nat_literal_priv% (resFamRow 7 49)

/-- Stored row `50` of family `7`. -/
def resFam7_50 : ℕ :=
  nat_literal_priv% (resFamRow 7 50)

/-- Stored row `51` of family `7`. -/
def resFam7_51 : ℕ :=
  nat_literal_priv% (resFamRow 7 51)

/-- Stored row `52` of family `7`. -/
def resFam7_52 : ℕ :=
  nat_literal_priv% (resFamRow 7 52)

/-- Stored row `53` of family `7`. -/
def resFam7_53 : ℕ :=
  nat_literal_priv% (resFamRow 7 53)

/-- Stored row `54` of family `7`. -/
def resFam7_54 : ℕ :=
  nat_literal_priv% (resFamRow 7 54)

/-- Stored row `55` of family `7`. -/
def resFam7_55 : ℕ :=
  nat_literal_priv% (resFamRow 7 55)

/-- Stored row `56` of family `7`. -/
def resFam7_56 : ℕ :=
  nat_literal_priv% (resFamRow 7 56)

/-- Stored row `57` of family `7`. -/
def resFam7_57 : ℕ :=
  nat_literal_priv% (resFamRow 7 57)

/-- Stored row `58` of family `7`. -/
def resFam7_58 : ℕ :=
  nat_literal_priv% (resFamRow 7 58)

/-- Stored row `59` of family `7`. -/
def resFam7_59 : ℕ :=
  nat_literal_priv% (resFamRow 7 59)

/-- Stored row `60` of family `7`. -/
def resFam7_60 : ℕ :=
  nat_literal_priv% (resFamRow 7 60)

/-- Stored row `61` of family `7`. -/
def resFam7_61 : ℕ :=
  nat_literal_priv% (resFamRow 7 61)

/-- Stored row `62` of family `7`. -/
def resFam7_62 : ℕ :=
  nat_literal_priv% (resFamRow 7 62)

/-- Stored row `63` of family `7`. -/
def resFam7_63 : ℕ :=
  nat_literal_priv% (resFamRow 7 63)

/-- Stored row `64` of family `7`. -/
def resFam7_64 : ℕ :=
  nat_literal_priv% (resFamRow 7 64)

/-- Stored row `65` of family `7`. -/
def resFam7_65 : ℕ :=
  nat_literal_priv% (resFamRow 7 65)

/-- Stored row `66` of family `7`. -/
def resFam7_66 : ℕ :=
  nat_literal_priv% (resFamRow 7 66)

/-- Stored row `67` of family `7`. -/
def resFam7_67 : ℕ :=
  nat_literal_priv% (resFamRow 7 67)

/-- Stored row `68` of family `7`. -/
def resFam7_68 : ℕ :=
  nat_literal_priv% (resFamRow 7 68)

/-- Stored row `69` of family `7`. -/
def resFam7_69 : ℕ :=
  nat_literal_priv% (resFamRow 7 69)

/-- Stored row `70` of family `7`. -/
def resFam7_70 : ℕ :=
  nat_literal_priv% (resFamRow 7 70)

/-- Stored row `71` of family `7`. -/
def resFam7_71 : ℕ :=
  nat_literal_priv% (resFamRow 7 71)

/-- Stored row `72` of family `7`. -/
def resFam7_72 : ℕ :=
  nat_literal_priv% (resFamRow 7 72)

/-- Stored row `73` of family `7`. -/
def resFam7_73 : ℕ :=
  nat_literal_priv% (resFamRow 7 73)

/-- Stored row `74` of family `7`. -/
def resFam7_74 : ℕ :=
  nat_literal_priv% (resFamRow 7 74)

/-- Stored row `75` of family `7`. -/
def resFam7_75 : ℕ :=
  nat_literal_priv% (resFamRow 7 75)

/-- Stored row `76` of family `7`. -/
def resFam7_76 : ℕ :=
  nat_literal_priv% (resFamRow 7 76)

/-- Stored row `77` of family `7`. -/
def resFam7_77 : ℕ :=
  nat_literal_priv% (resFamRow 7 77)

/-- Stored row `78` of family `7`. -/
def resFam7_78 : ℕ :=
  nat_literal_priv% (resFamRow 7 78)

/-- Stored row `79` of family `7`. -/
def resFam7_79 : ℕ :=
  nat_literal_priv% (resFamRow 7 79)

/-- Stored row `80` of family `7`. -/
def resFam7_80 : ℕ :=
  nat_literal_priv% (resFamRow 7 80)

/-- Stored row `81` of family `7`. -/
def resFam7_81 : ℕ :=
  nat_literal_priv% (resFamRow 7 81)

/-- Stored row `82` of family `7`. -/
def resFam7_82 : ℕ :=
  nat_literal_priv% (resFamRow 7 82)

/-- Stored row `83` of family `7`. -/
def resFam7_83 : ℕ :=
  nat_literal_priv% (resFamRow 7 83)

/-- Stored row `84` of family `7`. -/
def resFam7_84 : ℕ :=
  nat_literal_priv% (resFamRow 7 84)

/-- Stored row `85` of family `7`. -/
def resFam7_85 : ℕ :=
  nat_literal_priv% (resFamRow 7 85)

/-- Stored row `86` of family `7`. -/
def resFam7_86 : ℕ :=
  nat_literal_priv% (resFamRow 7 86)

/-- Stored row `87` of family `7`. -/
def resFam7_87 : ℕ :=
  nat_literal_priv% (resFamRow 7 87)

/-- Stored row `88` of family `7`. -/
def resFam7_88 : ℕ :=
  nat_literal_priv% (resFamRow 7 88)

/-- Stored row `89` of family `7`. -/
def resFam7_89 : ℕ :=
  nat_literal_priv% (resFamRow 7 89)

/-- Stored row `90` of family `7`. -/
def resFam7_90 : ℕ :=
  nat_literal_priv% (resFamRow 7 90)

/-- Stored row `91` of family `7`. -/
def resFam7_91 : ℕ :=
  nat_literal_priv% (resFamRow 7 91)

/-- Stored row `92` of family `7`. -/
def resFam7_92 : ℕ :=
  nat_literal_priv% (resFamRow 7 92)

/-- Stored row `93` of family `7`. -/
def resFam7_93 : ℕ :=
  nat_literal_priv% (resFamRow 7 93)

/-- Stored row `94` of family `7`. -/
def resFam7_94 : ℕ :=
  nat_literal_priv% (resFamRow 7 94)

/-- Stored row `95` of family `7`. -/
def resFam7_95 : ℕ :=
  nat_literal_priv% (resFamRow 7 95)

/-- Stored row `96` of family `7`. -/
def resFam7_96 : ℕ :=
  nat_literal_priv% (resFamRow 7 96)

/-- Stored row `97` of family `7`. -/
def resFam7_97 : ℕ :=
  nat_literal_priv% (resFamRow 7 97)

/-- Stored row `98` of family `7`. -/
def resFam7_98 : ℕ :=
  nat_literal_priv% (resFamRow 7 98)

/-- Stored row `99` of family `7`. -/
def resFam7_99 : ℕ :=
  nat_literal_priv% (resFamRow 7 99)

/-- Stored row `100` of family `7`. -/
def resFam7_100 : ℕ :=
  nat_literal_priv% (resFamRow 7 100)

/-- Stored row `101` of family `7`. -/
def resFam7_101 : ℕ :=
  nat_literal_priv% (resFamRow 7 101)

/-- Stored row `102` of family `7`. -/
def resFam7_102 : ℕ :=
  nat_literal_priv% (resFamRow 7 102)

/-- Stored row `103` of family `7`. -/
def resFam7_103 : ℕ :=
  nat_literal_priv% (resFamRow 7 103)

/-- Stored row `104` of family `7`. -/
def resFam7_104 : ℕ :=
  nat_literal_priv% (resFamRow 7 104)

/-- Stored row `105` of family `7`. -/
def resFam7_105 : ℕ :=
  nat_literal_priv% (resFamRow 7 105)

/-- Stored row `106` of family `7`. -/
def resFam7_106 : ℕ :=
  nat_literal_priv% (resFamRow 7 106)

/-- Stored row `107` of family `7`. -/
def resFam7_107 : ℕ :=
  nat_literal_priv% (resFamRow 7 107)

/-- Stored row `108` of family `7`. -/
def resFam7_108 : ℕ :=
  nat_literal_priv% (resFamRow 7 108)

/-- Stored row `109` of family `7`. -/
def resFam7_109 : ℕ :=
  nat_literal_priv% (resFamRow 7 109)

/-- Stored row `110` of family `7`. -/
def resFam7_110 : ℕ :=
  nat_literal_priv% (resFamRow 7 110)

/-- Stored row `111` of family `7`. -/
def resFam7_111 : ℕ :=
  nat_literal_priv% (resFamRow 7 111)

/-- Stored row `112` of family `7`. -/
def resFam7_112 : ℕ :=
  nat_literal_priv% (resFamRow 7 112)

/-- Stored row `113` of family `7`. -/
def resFam7_113 : ℕ :=
  nat_literal_priv% (resFamRow 7 113)

/-- Stored row `114` of family `7`. -/
def resFam7_114 : ℕ :=
  nat_literal_priv% (resFamRow 7 114)

/-- Stored row `115` of family `7`. -/
def resFam7_115 : ℕ :=
  nat_literal_priv% (resFamRow 7 115)

/-- Stored row `116` of family `7`. -/
def resFam7_116 : ℕ :=
  nat_literal_priv% (resFamRow 7 116)

/-- Stored row `117` of family `7`. -/
def resFam7_117 : ℕ :=
  nat_literal_priv% (resFamRow 7 117)

/-- Stored row `118` of family `7`. -/
def resFam7_118 : ℕ :=
  nat_literal_priv% (resFamRow 7 118)

/-- Stored row `119` of family `7`. -/
def resFam7_119 : ℕ :=
  nat_literal_priv% (resFamRow 7 119)

/-- Stored row `120` of family `7`. -/
def resFam7_120 : ℕ :=
  nat_literal_priv% (resFamRow 7 120)

/-- Stored row `121` of family `7`. -/
def resFam7_121 : ℕ :=
  nat_literal_priv% (resFamRow 7 121)

/-- Stored row `122` of family `7`. -/
def resFam7_122 : ℕ :=
  nat_literal_priv% (resFamRow 7 122)

/-- Stored row `123` of family `7`. -/
def resFam7_123 : ℕ :=
  nat_literal_priv% (resFamRow 7 123)

/-- Stored row `124` of family `7`. -/
def resFam7_124 : ℕ :=
  nat_literal_priv% (resFamRow 7 124)

/-- Stored row `125` of family `7`. -/
def resFam7_125 : ℕ :=
  nat_literal_priv% (resFamRow 7 125)

/-- Stored row `126` of family `7`. -/
def resFam7_126 : ℕ :=
  nat_literal_priv% (resFamRow 7 126)

/-- Stored row `127` of family `7`. -/
def resFam7_127 : ℕ :=
  nat_literal_priv% (resFamRow 7 127)

/-- Stored row `128` of family `7`. -/
def resFam7_128 : ℕ :=
  nat_literal_priv% (resFamRow 7 128)

/-- Stored row `129` of family `7`. -/
def resFam7_129 : ℕ :=
  nat_literal_priv% (resFamRow 7 129)

/-- Stored row `130` of family `7`. -/
def resFam7_130 : ℕ :=
  nat_literal_priv% (resFamRow 7 130)

/-- Stored row `131` of family `7`. -/
def resFam7_131 : ℕ :=
  nat_literal_priv% (resFamRow 7 131)

/-- Stored row `132` of family `7`. -/
def resFam7_132 : ℕ :=
  nat_literal_priv% (resFamRow 7 132)

/-- Stored row `133` of family `7`. -/
def resFam7_133 : ℕ :=
  nat_literal_priv% (resFamRow 7 133)

/-- Stored row `134` of family `7`. -/
def resFam7_134 : ℕ :=
  nat_literal_priv% (resFamRow 7 134)

/-- Stored row `135` of family `7`. -/
def resFam7_135 : ℕ :=
  nat_literal_priv% (resFamRow 7 135)

/-- Stored row `136` of family `7`. -/
def resFam7_136 : ℕ :=
  nat_literal_priv% (resFamRow 7 136)

/-- Stored row `137` of family `7`. -/
def resFam7_137 : ℕ :=
  nat_literal_priv% (resFamRow 7 137)

/-- Stored row `138` of family `7`. -/
def resFam7_138 : ℕ :=
  nat_literal_priv% (resFamRow 7 138)

/-- Stored row `139` of family `7`. -/
def resFam7_139 : ℕ :=
  nat_literal_priv% (resFamRow 7 139)

/-- Stored row `140` of family `7`. -/
def resFam7_140 : ℕ :=
  nat_literal_priv% (resFamRow 7 140)

/-- Stored row `141` of family `7`. -/
def resFam7_141 : ℕ :=
  nat_literal_priv% (resFamRow 7 141)

/-- Stored row `142` of family `7`. -/
def resFam7_142 : ℕ :=
  nat_literal_priv% (resFamRow 7 142)

/-- Stored row `143` of family `7`. -/
def resFam7_143 : ℕ :=
  nat_literal_priv% (resFamRow 7 143)

/-- Stored row `144` of family `7`. -/
def resFam7_144 : ℕ :=
  nat_literal_priv% (resFamRow 7 144)

/-- Stored row `145` of family `7`. -/
def resFam7_145 : ℕ :=
  nat_literal_priv% (resFamRow 7 145)

/-- Stored row `146` of family `7`. -/
def resFam7_146 : ℕ :=
  nat_literal_priv% (resFamRow 7 146)

/-- Stored row `147` of family `7`. -/
def resFam7_147 : ℕ :=
  nat_literal_priv% (resFamRow 7 147)

/-- Stored row `148` of family `7`. -/
def resFam7_148 : ℕ :=
  nat_literal_priv% (resFamRow 7 148)

/-- Stored row `149` of family `7`. -/
def resFam7_149 : ℕ :=
  nat_literal_priv% (resFamRow 7 149)

/-- The stored rows of family `7` from the first. -/
def resFamList7 : List ℕ :=
  [resFam7_0, resFam7_1, resFam7_2, resFam7_3, resFam7_4, resFam7_5, resFam7_6, resFam7_7,
    resFam7_8, resFam7_9, resFam7_10, resFam7_11, resFam7_12, resFam7_13, resFam7_14, resFam7_15,
    resFam7_16, resFam7_17, resFam7_18, resFam7_19, resFam7_20, resFam7_21, resFam7_22, resFam7_23,
    resFam7_24, resFam7_25, resFam7_26, resFam7_27, resFam7_28, resFam7_29, resFam7_30, resFam7_31,
    resFam7_32, resFam7_33, resFam7_34, resFam7_35, resFam7_36, resFam7_37, resFam7_38, resFam7_39,
    resFam7_40, resFam7_41, resFam7_42, resFam7_43, resFam7_44, resFam7_45, resFam7_46, resFam7_47,
    resFam7_48, resFam7_49, resFam7_50, resFam7_51, resFam7_52, resFam7_53, resFam7_54, resFam7_55,
    resFam7_56, resFam7_57, resFam7_58, resFam7_59, resFam7_60, resFam7_61, resFam7_62, resFam7_63,
    resFam7_64, resFam7_65, resFam7_66, resFam7_67, resFam7_68, resFam7_69, resFam7_70, resFam7_71,
    resFam7_72, resFam7_73, resFam7_74, resFam7_75, resFam7_76, resFam7_77, resFam7_78, resFam7_79,
    resFam7_80, resFam7_81, resFam7_82, resFam7_83, resFam7_84, resFam7_85, resFam7_86, resFam7_87,
    resFam7_88, resFam7_89, resFam7_90, resFam7_91, resFam7_92, resFam7_93, resFam7_94, resFam7_95,
    resFam7_96, resFam7_97, resFam7_98, resFam7_99, resFam7_100, resFam7_101, resFam7_102,
    resFam7_103, resFam7_104, resFam7_105, resFam7_106, resFam7_107, resFam7_108, resFam7_109,
    resFam7_110, resFam7_111, resFam7_112, resFam7_113, resFam7_114, resFam7_115, resFam7_116,
    resFam7_117, resFam7_118, resFam7_119, resFam7_120, resFam7_121, resFam7_122, resFam7_123,
    resFam7_124, resFam7_125, resFam7_126, resFam7_127, resFam7_128, resFam7_129, resFam7_130,
    resFam7_131, resFam7_132, resFam7_133, resFam7_134, resFam7_135, resFam7_136, resFam7_137,
    resFam7_138, resFam7_139, resFam7_140, resFam7_141, resFam7_142, resFam7_143, resFam7_144,
    resFam7_145, resFam7_146, resFam7_147, resFam7_148, resFam7_149]

/-- The sum of the stored rows of family `7`. -/
def resFamSum7 : ℕ :=
  nat_literal_priv% (listRowSum resFamList7)

end NavierStokes.Nonuniqueness.Determinant
