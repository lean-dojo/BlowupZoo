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
# Stored angular rows of the residual kernel, family 16

The 150 packed rows `resFamRow 16 l`, `l < 150`, of family `16` (the profile swirl derivative rows),
computed during elaboration, their list from the first and its sum. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `16`. -/
def resFam16_0 : ℕ :=
  nat_literal_priv% (resFamRow 16 0)

/-- Stored row `1` of family `16`. -/
def resFam16_1 : ℕ :=
  nat_literal_priv% (resFamRow 16 1)

/-- Stored row `2` of family `16`. -/
def resFam16_2 : ℕ :=
  nat_literal_priv% (resFamRow 16 2)

/-- Stored row `3` of family `16`. -/
def resFam16_3 : ℕ :=
  nat_literal_priv% (resFamRow 16 3)

/-- Stored row `4` of family `16`. -/
def resFam16_4 : ℕ :=
  nat_literal_priv% (resFamRow 16 4)

/-- Stored row `5` of family `16`. -/
def resFam16_5 : ℕ :=
  nat_literal_priv% (resFamRow 16 5)

/-- Stored row `6` of family `16`. -/
def resFam16_6 : ℕ :=
  nat_literal_priv% (resFamRow 16 6)

/-- Stored row `7` of family `16`. -/
def resFam16_7 : ℕ :=
  nat_literal_priv% (resFamRow 16 7)

/-- Stored row `8` of family `16`. -/
def resFam16_8 : ℕ :=
  nat_literal_priv% (resFamRow 16 8)

/-- Stored row `9` of family `16`. -/
def resFam16_9 : ℕ :=
  nat_literal_priv% (resFamRow 16 9)

/-- Stored row `10` of family `16`. -/
def resFam16_10 : ℕ :=
  nat_literal_priv% (resFamRow 16 10)

/-- Stored row `11` of family `16`. -/
def resFam16_11 : ℕ :=
  nat_literal_priv% (resFamRow 16 11)

/-- Stored row `12` of family `16`. -/
def resFam16_12 : ℕ :=
  nat_literal_priv% (resFamRow 16 12)

/-- Stored row `13` of family `16`. -/
def resFam16_13 : ℕ :=
  nat_literal_priv% (resFamRow 16 13)

/-- Stored row `14` of family `16`. -/
def resFam16_14 : ℕ :=
  nat_literal_priv% (resFamRow 16 14)

/-- Stored row `15` of family `16`. -/
def resFam16_15 : ℕ :=
  nat_literal_priv% (resFamRow 16 15)

/-- Stored row `16` of family `16`. -/
def resFam16_16 : ℕ :=
  nat_literal_priv% (resFamRow 16 16)

/-- Stored row `17` of family `16`. -/
def resFam16_17 : ℕ :=
  nat_literal_priv% (resFamRow 16 17)

/-- Stored row `18` of family `16`. -/
def resFam16_18 : ℕ :=
  nat_literal_priv% (resFamRow 16 18)

/-- Stored row `19` of family `16`. -/
def resFam16_19 : ℕ :=
  nat_literal_priv% (resFamRow 16 19)

/-- Stored row `20` of family `16`. -/
def resFam16_20 : ℕ :=
  nat_literal_priv% (resFamRow 16 20)

/-- Stored row `21` of family `16`. -/
def resFam16_21 : ℕ :=
  nat_literal_priv% (resFamRow 16 21)

/-- Stored row `22` of family `16`. -/
def resFam16_22 : ℕ :=
  nat_literal_priv% (resFamRow 16 22)

/-- Stored row `23` of family `16`. -/
def resFam16_23 : ℕ :=
  nat_literal_priv% (resFamRow 16 23)

/-- Stored row `24` of family `16`. -/
def resFam16_24 : ℕ :=
  nat_literal_priv% (resFamRow 16 24)

/-- Stored row `25` of family `16`. -/
def resFam16_25 : ℕ :=
  nat_literal_priv% (resFamRow 16 25)

/-- Stored row `26` of family `16`. -/
def resFam16_26 : ℕ :=
  nat_literal_priv% (resFamRow 16 26)

/-- Stored row `27` of family `16`. -/
def resFam16_27 : ℕ :=
  nat_literal_priv% (resFamRow 16 27)

/-- Stored row `28` of family `16`. -/
def resFam16_28 : ℕ :=
  nat_literal_priv% (resFamRow 16 28)

/-- Stored row `29` of family `16`. -/
def resFam16_29 : ℕ :=
  nat_literal_priv% (resFamRow 16 29)

/-- Stored row `30` of family `16`. -/
def resFam16_30 : ℕ :=
  nat_literal_priv% (resFamRow 16 30)

/-- Stored row `31` of family `16`. -/
def resFam16_31 : ℕ :=
  nat_literal_priv% (resFamRow 16 31)

/-- Stored row `32` of family `16`. -/
def resFam16_32 : ℕ :=
  nat_literal_priv% (resFamRow 16 32)

/-- Stored row `33` of family `16`. -/
def resFam16_33 : ℕ :=
  nat_literal_priv% (resFamRow 16 33)

/-- Stored row `34` of family `16`. -/
def resFam16_34 : ℕ :=
  nat_literal_priv% (resFamRow 16 34)

/-- Stored row `35` of family `16`. -/
def resFam16_35 : ℕ :=
  nat_literal_priv% (resFamRow 16 35)

/-- Stored row `36` of family `16`. -/
def resFam16_36 : ℕ :=
  nat_literal_priv% (resFamRow 16 36)

/-- Stored row `37` of family `16`. -/
def resFam16_37 : ℕ :=
  nat_literal_priv% (resFamRow 16 37)

/-- Stored row `38` of family `16`. -/
def resFam16_38 : ℕ :=
  nat_literal_priv% (resFamRow 16 38)

/-- Stored row `39` of family `16`. -/
def resFam16_39 : ℕ :=
  nat_literal_priv% (resFamRow 16 39)

/-- Stored row `40` of family `16`. -/
def resFam16_40 : ℕ :=
  nat_literal_priv% (resFamRow 16 40)

/-- Stored row `41` of family `16`. -/
def resFam16_41 : ℕ :=
  nat_literal_priv% (resFamRow 16 41)

/-- Stored row `42` of family `16`. -/
def resFam16_42 : ℕ :=
  nat_literal_priv% (resFamRow 16 42)

/-- Stored row `43` of family `16`. -/
def resFam16_43 : ℕ :=
  nat_literal_priv% (resFamRow 16 43)

/-- Stored row `44` of family `16`. -/
def resFam16_44 : ℕ :=
  nat_literal_priv% (resFamRow 16 44)

/-- Stored row `45` of family `16`. -/
def resFam16_45 : ℕ :=
  nat_literal_priv% (resFamRow 16 45)

/-- Stored row `46` of family `16`. -/
def resFam16_46 : ℕ :=
  nat_literal_priv% (resFamRow 16 46)

/-- Stored row `47` of family `16`. -/
def resFam16_47 : ℕ :=
  nat_literal_priv% (resFamRow 16 47)

/-- Stored row `48` of family `16`. -/
def resFam16_48 : ℕ :=
  nat_literal_priv% (resFamRow 16 48)

/-- Stored row `49` of family `16`. -/
def resFam16_49 : ℕ :=
  nat_literal_priv% (resFamRow 16 49)

/-- Stored row `50` of family `16`. -/
def resFam16_50 : ℕ :=
  nat_literal_priv% (resFamRow 16 50)

/-- Stored row `51` of family `16`. -/
def resFam16_51 : ℕ :=
  nat_literal_priv% (resFamRow 16 51)

/-- Stored row `52` of family `16`. -/
def resFam16_52 : ℕ :=
  nat_literal_priv% (resFamRow 16 52)

/-- Stored row `53` of family `16`. -/
def resFam16_53 : ℕ :=
  nat_literal_priv% (resFamRow 16 53)

/-- Stored row `54` of family `16`. -/
def resFam16_54 : ℕ :=
  nat_literal_priv% (resFamRow 16 54)

/-- Stored row `55` of family `16`. -/
def resFam16_55 : ℕ :=
  nat_literal_priv% (resFamRow 16 55)

/-- Stored row `56` of family `16`. -/
def resFam16_56 : ℕ :=
  nat_literal_priv% (resFamRow 16 56)

/-- Stored row `57` of family `16`. -/
def resFam16_57 : ℕ :=
  nat_literal_priv% (resFamRow 16 57)

/-- Stored row `58` of family `16`. -/
def resFam16_58 : ℕ :=
  nat_literal_priv% (resFamRow 16 58)

/-- Stored row `59` of family `16`. -/
def resFam16_59 : ℕ :=
  nat_literal_priv% (resFamRow 16 59)

/-- Stored row `60` of family `16`. -/
def resFam16_60 : ℕ :=
  nat_literal_priv% (resFamRow 16 60)

/-- Stored row `61` of family `16`. -/
def resFam16_61 : ℕ :=
  nat_literal_priv% (resFamRow 16 61)

/-- Stored row `62` of family `16`. -/
def resFam16_62 : ℕ :=
  nat_literal_priv% (resFamRow 16 62)

/-- Stored row `63` of family `16`. -/
def resFam16_63 : ℕ :=
  nat_literal_priv% (resFamRow 16 63)

/-- Stored row `64` of family `16`. -/
def resFam16_64 : ℕ :=
  nat_literal_priv% (resFamRow 16 64)

/-- Stored row `65` of family `16`. -/
def resFam16_65 : ℕ :=
  nat_literal_priv% (resFamRow 16 65)

/-- Stored row `66` of family `16`. -/
def resFam16_66 : ℕ :=
  nat_literal_priv% (resFamRow 16 66)

/-- Stored row `67` of family `16`. -/
def resFam16_67 : ℕ :=
  nat_literal_priv% (resFamRow 16 67)

/-- Stored row `68` of family `16`. -/
def resFam16_68 : ℕ :=
  nat_literal_priv% (resFamRow 16 68)

/-- Stored row `69` of family `16`. -/
def resFam16_69 : ℕ :=
  nat_literal_priv% (resFamRow 16 69)

/-- Stored row `70` of family `16`. -/
def resFam16_70 : ℕ :=
  nat_literal_priv% (resFamRow 16 70)

/-- Stored row `71` of family `16`. -/
def resFam16_71 : ℕ :=
  nat_literal_priv% (resFamRow 16 71)

/-- Stored row `72` of family `16`. -/
def resFam16_72 : ℕ :=
  nat_literal_priv% (resFamRow 16 72)

/-- Stored row `73` of family `16`. -/
def resFam16_73 : ℕ :=
  nat_literal_priv% (resFamRow 16 73)

/-- Stored row `74` of family `16`. -/
def resFam16_74 : ℕ :=
  nat_literal_priv% (resFamRow 16 74)

/-- Stored row `75` of family `16`. -/
def resFam16_75 : ℕ :=
  nat_literal_priv% (resFamRow 16 75)

/-- Stored row `76` of family `16`. -/
def resFam16_76 : ℕ :=
  nat_literal_priv% (resFamRow 16 76)

/-- Stored row `77` of family `16`. -/
def resFam16_77 : ℕ :=
  nat_literal_priv% (resFamRow 16 77)

/-- Stored row `78` of family `16`. -/
def resFam16_78 : ℕ :=
  nat_literal_priv% (resFamRow 16 78)

/-- Stored row `79` of family `16`. -/
def resFam16_79 : ℕ :=
  nat_literal_priv% (resFamRow 16 79)

/-- Stored row `80` of family `16`. -/
def resFam16_80 : ℕ :=
  nat_literal_priv% (resFamRow 16 80)

/-- Stored row `81` of family `16`. -/
def resFam16_81 : ℕ :=
  nat_literal_priv% (resFamRow 16 81)

/-- Stored row `82` of family `16`. -/
def resFam16_82 : ℕ :=
  nat_literal_priv% (resFamRow 16 82)

/-- Stored row `83` of family `16`. -/
def resFam16_83 : ℕ :=
  nat_literal_priv% (resFamRow 16 83)

/-- Stored row `84` of family `16`. -/
def resFam16_84 : ℕ :=
  nat_literal_priv% (resFamRow 16 84)

/-- Stored row `85` of family `16`. -/
def resFam16_85 : ℕ :=
  nat_literal_priv% (resFamRow 16 85)

/-- Stored row `86` of family `16`. -/
def resFam16_86 : ℕ :=
  nat_literal_priv% (resFamRow 16 86)

/-- Stored row `87` of family `16`. -/
def resFam16_87 : ℕ :=
  nat_literal_priv% (resFamRow 16 87)

/-- Stored row `88` of family `16`. -/
def resFam16_88 : ℕ :=
  nat_literal_priv% (resFamRow 16 88)

/-- Stored row `89` of family `16`. -/
def resFam16_89 : ℕ :=
  nat_literal_priv% (resFamRow 16 89)

/-- Stored row `90` of family `16`. -/
def resFam16_90 : ℕ :=
  nat_literal_priv% (resFamRow 16 90)

/-- Stored row `91` of family `16`. -/
def resFam16_91 : ℕ :=
  nat_literal_priv% (resFamRow 16 91)

/-- Stored row `92` of family `16`. -/
def resFam16_92 : ℕ :=
  nat_literal_priv% (resFamRow 16 92)

/-- Stored row `93` of family `16`. -/
def resFam16_93 : ℕ :=
  nat_literal_priv% (resFamRow 16 93)

/-- Stored row `94` of family `16`. -/
def resFam16_94 : ℕ :=
  nat_literal_priv% (resFamRow 16 94)

/-- Stored row `95` of family `16`. -/
def resFam16_95 : ℕ :=
  nat_literal_priv% (resFamRow 16 95)

/-- Stored row `96` of family `16`. -/
def resFam16_96 : ℕ :=
  nat_literal_priv% (resFamRow 16 96)

/-- Stored row `97` of family `16`. -/
def resFam16_97 : ℕ :=
  nat_literal_priv% (resFamRow 16 97)

/-- Stored row `98` of family `16`. -/
def resFam16_98 : ℕ :=
  nat_literal_priv% (resFamRow 16 98)

/-- Stored row `99` of family `16`. -/
def resFam16_99 : ℕ :=
  nat_literal_priv% (resFamRow 16 99)

/-- Stored row `100` of family `16`. -/
def resFam16_100 : ℕ :=
  nat_literal_priv% (resFamRow 16 100)

/-- Stored row `101` of family `16`. -/
def resFam16_101 : ℕ :=
  nat_literal_priv% (resFamRow 16 101)

/-- Stored row `102` of family `16`. -/
def resFam16_102 : ℕ :=
  nat_literal_priv% (resFamRow 16 102)

/-- Stored row `103` of family `16`. -/
def resFam16_103 : ℕ :=
  nat_literal_priv% (resFamRow 16 103)

/-- Stored row `104` of family `16`. -/
def resFam16_104 : ℕ :=
  nat_literal_priv% (resFamRow 16 104)

/-- Stored row `105` of family `16`. -/
def resFam16_105 : ℕ :=
  nat_literal_priv% (resFamRow 16 105)

/-- Stored row `106` of family `16`. -/
def resFam16_106 : ℕ :=
  nat_literal_priv% (resFamRow 16 106)

/-- Stored row `107` of family `16`. -/
def resFam16_107 : ℕ :=
  nat_literal_priv% (resFamRow 16 107)

/-- Stored row `108` of family `16`. -/
def resFam16_108 : ℕ :=
  nat_literal_priv% (resFamRow 16 108)

/-- Stored row `109` of family `16`. -/
def resFam16_109 : ℕ :=
  nat_literal_priv% (resFamRow 16 109)

/-- Stored row `110` of family `16`. -/
def resFam16_110 : ℕ :=
  nat_literal_priv% (resFamRow 16 110)

/-- Stored row `111` of family `16`. -/
def resFam16_111 : ℕ :=
  nat_literal_priv% (resFamRow 16 111)

/-- Stored row `112` of family `16`. -/
def resFam16_112 : ℕ :=
  nat_literal_priv% (resFamRow 16 112)

/-- Stored row `113` of family `16`. -/
def resFam16_113 : ℕ :=
  nat_literal_priv% (resFamRow 16 113)

/-- Stored row `114` of family `16`. -/
def resFam16_114 : ℕ :=
  nat_literal_priv% (resFamRow 16 114)

/-- Stored row `115` of family `16`. -/
def resFam16_115 : ℕ :=
  nat_literal_priv% (resFamRow 16 115)

/-- Stored row `116` of family `16`. -/
def resFam16_116 : ℕ :=
  nat_literal_priv% (resFamRow 16 116)

/-- Stored row `117` of family `16`. -/
def resFam16_117 : ℕ :=
  nat_literal_priv% (resFamRow 16 117)

/-- Stored row `118` of family `16`. -/
def resFam16_118 : ℕ :=
  nat_literal_priv% (resFamRow 16 118)

/-- Stored row `119` of family `16`. -/
def resFam16_119 : ℕ :=
  nat_literal_priv% (resFamRow 16 119)

/-- Stored row `120` of family `16`. -/
def resFam16_120 : ℕ :=
  nat_literal_priv% (resFamRow 16 120)

/-- Stored row `121` of family `16`. -/
def resFam16_121 : ℕ :=
  nat_literal_priv% (resFamRow 16 121)

/-- Stored row `122` of family `16`. -/
def resFam16_122 : ℕ :=
  nat_literal_priv% (resFamRow 16 122)

/-- Stored row `123` of family `16`. -/
def resFam16_123 : ℕ :=
  nat_literal_priv% (resFamRow 16 123)

/-- Stored row `124` of family `16`. -/
def resFam16_124 : ℕ :=
  nat_literal_priv% (resFamRow 16 124)

/-- Stored row `125` of family `16`. -/
def resFam16_125 : ℕ :=
  nat_literal_priv% (resFamRow 16 125)

/-- Stored row `126` of family `16`. -/
def resFam16_126 : ℕ :=
  nat_literal_priv% (resFamRow 16 126)

/-- Stored row `127` of family `16`. -/
def resFam16_127 : ℕ :=
  nat_literal_priv% (resFamRow 16 127)

/-- Stored row `128` of family `16`. -/
def resFam16_128 : ℕ :=
  nat_literal_priv% (resFamRow 16 128)

/-- Stored row `129` of family `16`. -/
def resFam16_129 : ℕ :=
  nat_literal_priv% (resFamRow 16 129)

/-- Stored row `130` of family `16`. -/
def resFam16_130 : ℕ :=
  nat_literal_priv% (resFamRow 16 130)

/-- Stored row `131` of family `16`. -/
def resFam16_131 : ℕ :=
  nat_literal_priv% (resFamRow 16 131)

/-- Stored row `132` of family `16`. -/
def resFam16_132 : ℕ :=
  nat_literal_priv% (resFamRow 16 132)

/-- Stored row `133` of family `16`. -/
def resFam16_133 : ℕ :=
  nat_literal_priv% (resFamRow 16 133)

/-- Stored row `134` of family `16`. -/
def resFam16_134 : ℕ :=
  nat_literal_priv% (resFamRow 16 134)

/-- Stored row `135` of family `16`. -/
def resFam16_135 : ℕ :=
  nat_literal_priv% (resFamRow 16 135)

/-- Stored row `136` of family `16`. -/
def resFam16_136 : ℕ :=
  nat_literal_priv% (resFamRow 16 136)

/-- Stored row `137` of family `16`. -/
def resFam16_137 : ℕ :=
  nat_literal_priv% (resFamRow 16 137)

/-- Stored row `138` of family `16`. -/
def resFam16_138 : ℕ :=
  nat_literal_priv% (resFamRow 16 138)

/-- Stored row `139` of family `16`. -/
def resFam16_139 : ℕ :=
  nat_literal_priv% (resFamRow 16 139)

/-- Stored row `140` of family `16`. -/
def resFam16_140 : ℕ :=
  nat_literal_priv% (resFamRow 16 140)

/-- Stored row `141` of family `16`. -/
def resFam16_141 : ℕ :=
  nat_literal_priv% (resFamRow 16 141)

/-- Stored row `142` of family `16`. -/
def resFam16_142 : ℕ :=
  nat_literal_priv% (resFamRow 16 142)

/-- Stored row `143` of family `16`. -/
def resFam16_143 : ℕ :=
  nat_literal_priv% (resFamRow 16 143)

/-- Stored row `144` of family `16`. -/
def resFam16_144 : ℕ :=
  nat_literal_priv% (resFamRow 16 144)

/-- Stored row `145` of family `16`. -/
def resFam16_145 : ℕ :=
  nat_literal_priv% (resFamRow 16 145)

/-- Stored row `146` of family `16`. -/
def resFam16_146 : ℕ :=
  nat_literal_priv% (resFamRow 16 146)

/-- Stored row `147` of family `16`. -/
def resFam16_147 : ℕ :=
  nat_literal_priv% (resFamRow 16 147)

/-- Stored row `148` of family `16`. -/
def resFam16_148 : ℕ :=
  nat_literal_priv% (resFamRow 16 148)

/-- Stored row `149` of family `16`. -/
def resFam16_149 : ℕ :=
  nat_literal_priv% (resFamRow 16 149)

/-- The stored rows of family `16` from the first. -/
def resFamList16 : List ℕ :=
  [resFam16_0, resFam16_1, resFam16_2, resFam16_3, resFam16_4, resFam16_5, resFam16_6, resFam16_7,
    resFam16_8, resFam16_9, resFam16_10, resFam16_11, resFam16_12, resFam16_13, resFam16_14,
    resFam16_15, resFam16_16, resFam16_17, resFam16_18, resFam16_19, resFam16_20, resFam16_21,
    resFam16_22, resFam16_23, resFam16_24, resFam16_25, resFam16_26, resFam16_27, resFam16_28,
    resFam16_29, resFam16_30, resFam16_31, resFam16_32, resFam16_33, resFam16_34, resFam16_35,
    resFam16_36, resFam16_37, resFam16_38, resFam16_39, resFam16_40, resFam16_41, resFam16_42,
    resFam16_43, resFam16_44, resFam16_45, resFam16_46, resFam16_47, resFam16_48, resFam16_49,
    resFam16_50, resFam16_51, resFam16_52, resFam16_53, resFam16_54, resFam16_55, resFam16_56,
    resFam16_57, resFam16_58, resFam16_59, resFam16_60, resFam16_61, resFam16_62, resFam16_63,
    resFam16_64, resFam16_65, resFam16_66, resFam16_67, resFam16_68, resFam16_69, resFam16_70,
    resFam16_71, resFam16_72, resFam16_73, resFam16_74, resFam16_75, resFam16_76, resFam16_77,
    resFam16_78, resFam16_79, resFam16_80, resFam16_81, resFam16_82, resFam16_83, resFam16_84,
    resFam16_85, resFam16_86, resFam16_87, resFam16_88, resFam16_89, resFam16_90, resFam16_91,
    resFam16_92, resFam16_93, resFam16_94, resFam16_95, resFam16_96, resFam16_97, resFam16_98,
    resFam16_99, resFam16_100, resFam16_101, resFam16_102, resFam16_103, resFam16_104,
    resFam16_105, resFam16_106, resFam16_107, resFam16_108, resFam16_109, resFam16_110,
    resFam16_111, resFam16_112, resFam16_113, resFam16_114, resFam16_115, resFam16_116,
    resFam16_117, resFam16_118, resFam16_119, resFam16_120, resFam16_121, resFam16_122,
    resFam16_123, resFam16_124, resFam16_125, resFam16_126, resFam16_127, resFam16_128,
    resFam16_129, resFam16_130, resFam16_131, resFam16_132, resFam16_133, resFam16_134,
    resFam16_135, resFam16_136, resFam16_137, resFam16_138, resFam16_139, resFam16_140,
    resFam16_141, resFam16_142, resFam16_143, resFam16_144, resFam16_145, resFam16_146,
    resFam16_147, resFam16_148, resFam16_149]

/-- The sum of the stored rows of family `16`. -/
def resFamSum16 : ℕ :=
  nat_literal_priv% (listRowSum resFamList16)

end NavierStokes.Nonuniqueness.Determinant
