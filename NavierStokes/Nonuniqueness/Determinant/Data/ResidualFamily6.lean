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
# Stored angular rows of the residual kernel, family 6

The 150 packed rows `resFamRow 6 l`, `l < 150`, of family `6` (the swirl quotients), computed during
elaboration, their list from the first and its sum. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `6`. -/
def resFam6_0 : ℕ :=
  nat_literal_priv% (resFamRow 6 0)

/-- Stored row `1` of family `6`. -/
def resFam6_1 : ℕ :=
  nat_literal_priv% (resFamRow 6 1)

/-- Stored row `2` of family `6`. -/
def resFam6_2 : ℕ :=
  nat_literal_priv% (resFamRow 6 2)

/-- Stored row `3` of family `6`. -/
def resFam6_3 : ℕ :=
  nat_literal_priv% (resFamRow 6 3)

/-- Stored row `4` of family `6`. -/
def resFam6_4 : ℕ :=
  nat_literal_priv% (resFamRow 6 4)

/-- Stored row `5` of family `6`. -/
def resFam6_5 : ℕ :=
  nat_literal_priv% (resFamRow 6 5)

/-- Stored row `6` of family `6`. -/
def resFam6_6 : ℕ :=
  nat_literal_priv% (resFamRow 6 6)

/-- Stored row `7` of family `6`. -/
def resFam6_7 : ℕ :=
  nat_literal_priv% (resFamRow 6 7)

/-- Stored row `8` of family `6`. -/
def resFam6_8 : ℕ :=
  nat_literal_priv% (resFamRow 6 8)

/-- Stored row `9` of family `6`. -/
def resFam6_9 : ℕ :=
  nat_literal_priv% (resFamRow 6 9)

/-- Stored row `10` of family `6`. -/
def resFam6_10 : ℕ :=
  nat_literal_priv% (resFamRow 6 10)

/-- Stored row `11` of family `6`. -/
def resFam6_11 : ℕ :=
  nat_literal_priv% (resFamRow 6 11)

/-- Stored row `12` of family `6`. -/
def resFam6_12 : ℕ :=
  nat_literal_priv% (resFamRow 6 12)

/-- Stored row `13` of family `6`. -/
def resFam6_13 : ℕ :=
  nat_literal_priv% (resFamRow 6 13)

/-- Stored row `14` of family `6`. -/
def resFam6_14 : ℕ :=
  nat_literal_priv% (resFamRow 6 14)

/-- Stored row `15` of family `6`. -/
def resFam6_15 : ℕ :=
  nat_literal_priv% (resFamRow 6 15)

/-- Stored row `16` of family `6`. -/
def resFam6_16 : ℕ :=
  nat_literal_priv% (resFamRow 6 16)

/-- Stored row `17` of family `6`. -/
def resFam6_17 : ℕ :=
  nat_literal_priv% (resFamRow 6 17)

/-- Stored row `18` of family `6`. -/
def resFam6_18 : ℕ :=
  nat_literal_priv% (resFamRow 6 18)

/-- Stored row `19` of family `6`. -/
def resFam6_19 : ℕ :=
  nat_literal_priv% (resFamRow 6 19)

/-- Stored row `20` of family `6`. -/
def resFam6_20 : ℕ :=
  nat_literal_priv% (resFamRow 6 20)

/-- Stored row `21` of family `6`. -/
def resFam6_21 : ℕ :=
  nat_literal_priv% (resFamRow 6 21)

/-- Stored row `22` of family `6`. -/
def resFam6_22 : ℕ :=
  nat_literal_priv% (resFamRow 6 22)

/-- Stored row `23` of family `6`. -/
def resFam6_23 : ℕ :=
  nat_literal_priv% (resFamRow 6 23)

/-- Stored row `24` of family `6`. -/
def resFam6_24 : ℕ :=
  nat_literal_priv% (resFamRow 6 24)

/-- Stored row `25` of family `6`. -/
def resFam6_25 : ℕ :=
  nat_literal_priv% (resFamRow 6 25)

/-- Stored row `26` of family `6`. -/
def resFam6_26 : ℕ :=
  nat_literal_priv% (resFamRow 6 26)

/-- Stored row `27` of family `6`. -/
def resFam6_27 : ℕ :=
  nat_literal_priv% (resFamRow 6 27)

/-- Stored row `28` of family `6`. -/
def resFam6_28 : ℕ :=
  nat_literal_priv% (resFamRow 6 28)

/-- Stored row `29` of family `6`. -/
def resFam6_29 : ℕ :=
  nat_literal_priv% (resFamRow 6 29)

/-- Stored row `30` of family `6`. -/
def resFam6_30 : ℕ :=
  nat_literal_priv% (resFamRow 6 30)

/-- Stored row `31` of family `6`. -/
def resFam6_31 : ℕ :=
  nat_literal_priv% (resFamRow 6 31)

/-- Stored row `32` of family `6`. -/
def resFam6_32 : ℕ :=
  nat_literal_priv% (resFamRow 6 32)

/-- Stored row `33` of family `6`. -/
def resFam6_33 : ℕ :=
  nat_literal_priv% (resFamRow 6 33)

/-- Stored row `34` of family `6`. -/
def resFam6_34 : ℕ :=
  nat_literal_priv% (resFamRow 6 34)

/-- Stored row `35` of family `6`. -/
def resFam6_35 : ℕ :=
  nat_literal_priv% (resFamRow 6 35)

/-- Stored row `36` of family `6`. -/
def resFam6_36 : ℕ :=
  nat_literal_priv% (resFamRow 6 36)

/-- Stored row `37` of family `6`. -/
def resFam6_37 : ℕ :=
  nat_literal_priv% (resFamRow 6 37)

/-- Stored row `38` of family `6`. -/
def resFam6_38 : ℕ :=
  nat_literal_priv% (resFamRow 6 38)

/-- Stored row `39` of family `6`. -/
def resFam6_39 : ℕ :=
  nat_literal_priv% (resFamRow 6 39)

/-- Stored row `40` of family `6`. -/
def resFam6_40 : ℕ :=
  nat_literal_priv% (resFamRow 6 40)

/-- Stored row `41` of family `6`. -/
def resFam6_41 : ℕ :=
  nat_literal_priv% (resFamRow 6 41)

/-- Stored row `42` of family `6`. -/
def resFam6_42 : ℕ :=
  nat_literal_priv% (resFamRow 6 42)

/-- Stored row `43` of family `6`. -/
def resFam6_43 : ℕ :=
  nat_literal_priv% (resFamRow 6 43)

/-- Stored row `44` of family `6`. -/
def resFam6_44 : ℕ :=
  nat_literal_priv% (resFamRow 6 44)

/-- Stored row `45` of family `6`. -/
def resFam6_45 : ℕ :=
  nat_literal_priv% (resFamRow 6 45)

/-- Stored row `46` of family `6`. -/
def resFam6_46 : ℕ :=
  nat_literal_priv% (resFamRow 6 46)

/-- Stored row `47` of family `6`. -/
def resFam6_47 : ℕ :=
  nat_literal_priv% (resFamRow 6 47)

/-- Stored row `48` of family `6`. -/
def resFam6_48 : ℕ :=
  nat_literal_priv% (resFamRow 6 48)

/-- Stored row `49` of family `6`. -/
def resFam6_49 : ℕ :=
  nat_literal_priv% (resFamRow 6 49)

/-- Stored row `50` of family `6`. -/
def resFam6_50 : ℕ :=
  nat_literal_priv% (resFamRow 6 50)

/-- Stored row `51` of family `6`. -/
def resFam6_51 : ℕ :=
  nat_literal_priv% (resFamRow 6 51)

/-- Stored row `52` of family `6`. -/
def resFam6_52 : ℕ :=
  nat_literal_priv% (resFamRow 6 52)

/-- Stored row `53` of family `6`. -/
def resFam6_53 : ℕ :=
  nat_literal_priv% (resFamRow 6 53)

/-- Stored row `54` of family `6`. -/
def resFam6_54 : ℕ :=
  nat_literal_priv% (resFamRow 6 54)

/-- Stored row `55` of family `6`. -/
def resFam6_55 : ℕ :=
  nat_literal_priv% (resFamRow 6 55)

/-- Stored row `56` of family `6`. -/
def resFam6_56 : ℕ :=
  nat_literal_priv% (resFamRow 6 56)

/-- Stored row `57` of family `6`. -/
def resFam6_57 : ℕ :=
  nat_literal_priv% (resFamRow 6 57)

/-- Stored row `58` of family `6`. -/
def resFam6_58 : ℕ :=
  nat_literal_priv% (resFamRow 6 58)

/-- Stored row `59` of family `6`. -/
def resFam6_59 : ℕ :=
  nat_literal_priv% (resFamRow 6 59)

/-- Stored row `60` of family `6`. -/
def resFam6_60 : ℕ :=
  nat_literal_priv% (resFamRow 6 60)

/-- Stored row `61` of family `6`. -/
def resFam6_61 : ℕ :=
  nat_literal_priv% (resFamRow 6 61)

/-- Stored row `62` of family `6`. -/
def resFam6_62 : ℕ :=
  nat_literal_priv% (resFamRow 6 62)

/-- Stored row `63` of family `6`. -/
def resFam6_63 : ℕ :=
  nat_literal_priv% (resFamRow 6 63)

/-- Stored row `64` of family `6`. -/
def resFam6_64 : ℕ :=
  nat_literal_priv% (resFamRow 6 64)

/-- Stored row `65` of family `6`. -/
def resFam6_65 : ℕ :=
  nat_literal_priv% (resFamRow 6 65)

/-- Stored row `66` of family `6`. -/
def resFam6_66 : ℕ :=
  nat_literal_priv% (resFamRow 6 66)

/-- Stored row `67` of family `6`. -/
def resFam6_67 : ℕ :=
  nat_literal_priv% (resFamRow 6 67)

/-- Stored row `68` of family `6`. -/
def resFam6_68 : ℕ :=
  nat_literal_priv% (resFamRow 6 68)

/-- Stored row `69` of family `6`. -/
def resFam6_69 : ℕ :=
  nat_literal_priv% (resFamRow 6 69)

/-- Stored row `70` of family `6`. -/
def resFam6_70 : ℕ :=
  nat_literal_priv% (resFamRow 6 70)

/-- Stored row `71` of family `6`. -/
def resFam6_71 : ℕ :=
  nat_literal_priv% (resFamRow 6 71)

/-- Stored row `72` of family `6`. -/
def resFam6_72 : ℕ :=
  nat_literal_priv% (resFamRow 6 72)

/-- Stored row `73` of family `6`. -/
def resFam6_73 : ℕ :=
  nat_literal_priv% (resFamRow 6 73)

/-- Stored row `74` of family `6`. -/
def resFam6_74 : ℕ :=
  nat_literal_priv% (resFamRow 6 74)

/-- Stored row `75` of family `6`. -/
def resFam6_75 : ℕ :=
  nat_literal_priv% (resFamRow 6 75)

/-- Stored row `76` of family `6`. -/
def resFam6_76 : ℕ :=
  nat_literal_priv% (resFamRow 6 76)

/-- Stored row `77` of family `6`. -/
def resFam6_77 : ℕ :=
  nat_literal_priv% (resFamRow 6 77)

/-- Stored row `78` of family `6`. -/
def resFam6_78 : ℕ :=
  nat_literal_priv% (resFamRow 6 78)

/-- Stored row `79` of family `6`. -/
def resFam6_79 : ℕ :=
  nat_literal_priv% (resFamRow 6 79)

/-- Stored row `80` of family `6`. -/
def resFam6_80 : ℕ :=
  nat_literal_priv% (resFamRow 6 80)

/-- Stored row `81` of family `6`. -/
def resFam6_81 : ℕ :=
  nat_literal_priv% (resFamRow 6 81)

/-- Stored row `82` of family `6`. -/
def resFam6_82 : ℕ :=
  nat_literal_priv% (resFamRow 6 82)

/-- Stored row `83` of family `6`. -/
def resFam6_83 : ℕ :=
  nat_literal_priv% (resFamRow 6 83)

/-- Stored row `84` of family `6`. -/
def resFam6_84 : ℕ :=
  nat_literal_priv% (resFamRow 6 84)

/-- Stored row `85` of family `6`. -/
def resFam6_85 : ℕ :=
  nat_literal_priv% (resFamRow 6 85)

/-- Stored row `86` of family `6`. -/
def resFam6_86 : ℕ :=
  nat_literal_priv% (resFamRow 6 86)

/-- Stored row `87` of family `6`. -/
def resFam6_87 : ℕ :=
  nat_literal_priv% (resFamRow 6 87)

/-- Stored row `88` of family `6`. -/
def resFam6_88 : ℕ :=
  nat_literal_priv% (resFamRow 6 88)

/-- Stored row `89` of family `6`. -/
def resFam6_89 : ℕ :=
  nat_literal_priv% (resFamRow 6 89)

/-- Stored row `90` of family `6`. -/
def resFam6_90 : ℕ :=
  nat_literal_priv% (resFamRow 6 90)

/-- Stored row `91` of family `6`. -/
def resFam6_91 : ℕ :=
  nat_literal_priv% (resFamRow 6 91)

/-- Stored row `92` of family `6`. -/
def resFam6_92 : ℕ :=
  nat_literal_priv% (resFamRow 6 92)

/-- Stored row `93` of family `6`. -/
def resFam6_93 : ℕ :=
  nat_literal_priv% (resFamRow 6 93)

/-- Stored row `94` of family `6`. -/
def resFam6_94 : ℕ :=
  nat_literal_priv% (resFamRow 6 94)

/-- Stored row `95` of family `6`. -/
def resFam6_95 : ℕ :=
  nat_literal_priv% (resFamRow 6 95)

/-- Stored row `96` of family `6`. -/
def resFam6_96 : ℕ :=
  nat_literal_priv% (resFamRow 6 96)

/-- Stored row `97` of family `6`. -/
def resFam6_97 : ℕ :=
  nat_literal_priv% (resFamRow 6 97)

/-- Stored row `98` of family `6`. -/
def resFam6_98 : ℕ :=
  nat_literal_priv% (resFamRow 6 98)

/-- Stored row `99` of family `6`. -/
def resFam6_99 : ℕ :=
  nat_literal_priv% (resFamRow 6 99)

/-- Stored row `100` of family `6`. -/
def resFam6_100 : ℕ :=
  nat_literal_priv% (resFamRow 6 100)

/-- Stored row `101` of family `6`. -/
def resFam6_101 : ℕ :=
  nat_literal_priv% (resFamRow 6 101)

/-- Stored row `102` of family `6`. -/
def resFam6_102 : ℕ :=
  nat_literal_priv% (resFamRow 6 102)

/-- Stored row `103` of family `6`. -/
def resFam6_103 : ℕ :=
  nat_literal_priv% (resFamRow 6 103)

/-- Stored row `104` of family `6`. -/
def resFam6_104 : ℕ :=
  nat_literal_priv% (resFamRow 6 104)

/-- Stored row `105` of family `6`. -/
def resFam6_105 : ℕ :=
  nat_literal_priv% (resFamRow 6 105)

/-- Stored row `106` of family `6`. -/
def resFam6_106 : ℕ :=
  nat_literal_priv% (resFamRow 6 106)

/-- Stored row `107` of family `6`. -/
def resFam6_107 : ℕ :=
  nat_literal_priv% (resFamRow 6 107)

/-- Stored row `108` of family `6`. -/
def resFam6_108 : ℕ :=
  nat_literal_priv% (resFamRow 6 108)

/-- Stored row `109` of family `6`. -/
def resFam6_109 : ℕ :=
  nat_literal_priv% (resFamRow 6 109)

/-- Stored row `110` of family `6`. -/
def resFam6_110 : ℕ :=
  nat_literal_priv% (resFamRow 6 110)

/-- Stored row `111` of family `6`. -/
def resFam6_111 : ℕ :=
  nat_literal_priv% (resFamRow 6 111)

/-- Stored row `112` of family `6`. -/
def resFam6_112 : ℕ :=
  nat_literal_priv% (resFamRow 6 112)

/-- Stored row `113` of family `6`. -/
def resFam6_113 : ℕ :=
  nat_literal_priv% (resFamRow 6 113)

/-- Stored row `114` of family `6`. -/
def resFam6_114 : ℕ :=
  nat_literal_priv% (resFamRow 6 114)

/-- Stored row `115` of family `6`. -/
def resFam6_115 : ℕ :=
  nat_literal_priv% (resFamRow 6 115)

/-- Stored row `116` of family `6`. -/
def resFam6_116 : ℕ :=
  nat_literal_priv% (resFamRow 6 116)

/-- Stored row `117` of family `6`. -/
def resFam6_117 : ℕ :=
  nat_literal_priv% (resFamRow 6 117)

/-- Stored row `118` of family `6`. -/
def resFam6_118 : ℕ :=
  nat_literal_priv% (resFamRow 6 118)

/-- Stored row `119` of family `6`. -/
def resFam6_119 : ℕ :=
  nat_literal_priv% (resFamRow 6 119)

/-- Stored row `120` of family `6`. -/
def resFam6_120 : ℕ :=
  nat_literal_priv% (resFamRow 6 120)

/-- Stored row `121` of family `6`. -/
def resFam6_121 : ℕ :=
  nat_literal_priv% (resFamRow 6 121)

/-- Stored row `122` of family `6`. -/
def resFam6_122 : ℕ :=
  nat_literal_priv% (resFamRow 6 122)

/-- Stored row `123` of family `6`. -/
def resFam6_123 : ℕ :=
  nat_literal_priv% (resFamRow 6 123)

/-- Stored row `124` of family `6`. -/
def resFam6_124 : ℕ :=
  nat_literal_priv% (resFamRow 6 124)

/-- Stored row `125` of family `6`. -/
def resFam6_125 : ℕ :=
  nat_literal_priv% (resFamRow 6 125)

/-- Stored row `126` of family `6`. -/
def resFam6_126 : ℕ :=
  nat_literal_priv% (resFamRow 6 126)

/-- Stored row `127` of family `6`. -/
def resFam6_127 : ℕ :=
  nat_literal_priv% (resFamRow 6 127)

/-- Stored row `128` of family `6`. -/
def resFam6_128 : ℕ :=
  nat_literal_priv% (resFamRow 6 128)

/-- Stored row `129` of family `6`. -/
def resFam6_129 : ℕ :=
  nat_literal_priv% (resFamRow 6 129)

/-- Stored row `130` of family `6`. -/
def resFam6_130 : ℕ :=
  nat_literal_priv% (resFamRow 6 130)

/-- Stored row `131` of family `6`. -/
def resFam6_131 : ℕ :=
  nat_literal_priv% (resFamRow 6 131)

/-- Stored row `132` of family `6`. -/
def resFam6_132 : ℕ :=
  nat_literal_priv% (resFamRow 6 132)

/-- Stored row `133` of family `6`. -/
def resFam6_133 : ℕ :=
  nat_literal_priv% (resFamRow 6 133)

/-- Stored row `134` of family `6`. -/
def resFam6_134 : ℕ :=
  nat_literal_priv% (resFamRow 6 134)

/-- Stored row `135` of family `6`. -/
def resFam6_135 : ℕ :=
  nat_literal_priv% (resFamRow 6 135)

/-- Stored row `136` of family `6`. -/
def resFam6_136 : ℕ :=
  nat_literal_priv% (resFamRow 6 136)

/-- Stored row `137` of family `6`. -/
def resFam6_137 : ℕ :=
  nat_literal_priv% (resFamRow 6 137)

/-- Stored row `138` of family `6`. -/
def resFam6_138 : ℕ :=
  nat_literal_priv% (resFamRow 6 138)

/-- Stored row `139` of family `6`. -/
def resFam6_139 : ℕ :=
  nat_literal_priv% (resFamRow 6 139)

/-- Stored row `140` of family `6`. -/
def resFam6_140 : ℕ :=
  nat_literal_priv% (resFamRow 6 140)

/-- Stored row `141` of family `6`. -/
def resFam6_141 : ℕ :=
  nat_literal_priv% (resFamRow 6 141)

/-- Stored row `142` of family `6`. -/
def resFam6_142 : ℕ :=
  nat_literal_priv% (resFamRow 6 142)

/-- Stored row `143` of family `6`. -/
def resFam6_143 : ℕ :=
  nat_literal_priv% (resFamRow 6 143)

/-- Stored row `144` of family `6`. -/
def resFam6_144 : ℕ :=
  nat_literal_priv% (resFamRow 6 144)

/-- Stored row `145` of family `6`. -/
def resFam6_145 : ℕ :=
  nat_literal_priv% (resFamRow 6 145)

/-- Stored row `146` of family `6`. -/
def resFam6_146 : ℕ :=
  nat_literal_priv% (resFamRow 6 146)

/-- Stored row `147` of family `6`. -/
def resFam6_147 : ℕ :=
  nat_literal_priv% (resFamRow 6 147)

/-- Stored row `148` of family `6`. -/
def resFam6_148 : ℕ :=
  nat_literal_priv% (resFamRow 6 148)

/-- Stored row `149` of family `6`. -/
def resFam6_149 : ℕ :=
  nat_literal_priv% (resFamRow 6 149)

/-- The stored rows of family `6` from the first. -/
def resFamList6 : List ℕ :=
  [resFam6_0, resFam6_1, resFam6_2, resFam6_3, resFam6_4, resFam6_5, resFam6_6, resFam6_7,
    resFam6_8, resFam6_9, resFam6_10, resFam6_11, resFam6_12, resFam6_13, resFam6_14, resFam6_15,
    resFam6_16, resFam6_17, resFam6_18, resFam6_19, resFam6_20, resFam6_21, resFam6_22, resFam6_23,
    resFam6_24, resFam6_25, resFam6_26, resFam6_27, resFam6_28, resFam6_29, resFam6_30, resFam6_31,
    resFam6_32, resFam6_33, resFam6_34, resFam6_35, resFam6_36, resFam6_37, resFam6_38, resFam6_39,
    resFam6_40, resFam6_41, resFam6_42, resFam6_43, resFam6_44, resFam6_45, resFam6_46, resFam6_47,
    resFam6_48, resFam6_49, resFam6_50, resFam6_51, resFam6_52, resFam6_53, resFam6_54, resFam6_55,
    resFam6_56, resFam6_57, resFam6_58, resFam6_59, resFam6_60, resFam6_61, resFam6_62, resFam6_63,
    resFam6_64, resFam6_65, resFam6_66, resFam6_67, resFam6_68, resFam6_69, resFam6_70, resFam6_71,
    resFam6_72, resFam6_73, resFam6_74, resFam6_75, resFam6_76, resFam6_77, resFam6_78, resFam6_79,
    resFam6_80, resFam6_81, resFam6_82, resFam6_83, resFam6_84, resFam6_85, resFam6_86, resFam6_87,
    resFam6_88, resFam6_89, resFam6_90, resFam6_91, resFam6_92, resFam6_93, resFam6_94, resFam6_95,
    resFam6_96, resFam6_97, resFam6_98, resFam6_99, resFam6_100, resFam6_101, resFam6_102,
    resFam6_103, resFam6_104, resFam6_105, resFam6_106, resFam6_107, resFam6_108, resFam6_109,
    resFam6_110, resFam6_111, resFam6_112, resFam6_113, resFam6_114, resFam6_115, resFam6_116,
    resFam6_117, resFam6_118, resFam6_119, resFam6_120, resFam6_121, resFam6_122, resFam6_123,
    resFam6_124, resFam6_125, resFam6_126, resFam6_127, resFam6_128, resFam6_129, resFam6_130,
    resFam6_131, resFam6_132, resFam6_133, resFam6_134, resFam6_135, resFam6_136, resFam6_137,
    resFam6_138, resFam6_139, resFam6_140, resFam6_141, resFam6_142, resFam6_143, resFam6_144,
    resFam6_145, resFam6_146, resFam6_147, resFam6_148, resFam6_149]

/-- The sum of the stored rows of family `6`. -/
def resFamSum6 : ℕ :=
  nat_literal_priv% (listRowSum resFamList6)

end NavierStokes.Nonuniqueness.Determinant
