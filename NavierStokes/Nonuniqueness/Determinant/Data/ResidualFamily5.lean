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
# Stored angular rows of the residual kernel, family 5

The 150 packed rows `resFamRow 5 l`, `l < 150`, of family `5` (the swirl derivative rows), computed
during elaboration, their list from the first and its sum. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `5`. -/
def resFam5_0 : ℕ :=
  nat_literal_priv% (resFamRow 5 0)

/-- Stored row `1` of family `5`. -/
def resFam5_1 : ℕ :=
  nat_literal_priv% (resFamRow 5 1)

/-- Stored row `2` of family `5`. -/
def resFam5_2 : ℕ :=
  nat_literal_priv% (resFamRow 5 2)

/-- Stored row `3` of family `5`. -/
def resFam5_3 : ℕ :=
  nat_literal_priv% (resFamRow 5 3)

/-- Stored row `4` of family `5`. -/
def resFam5_4 : ℕ :=
  nat_literal_priv% (resFamRow 5 4)

/-- Stored row `5` of family `5`. -/
def resFam5_5 : ℕ :=
  nat_literal_priv% (resFamRow 5 5)

/-- Stored row `6` of family `5`. -/
def resFam5_6 : ℕ :=
  nat_literal_priv% (resFamRow 5 6)

/-- Stored row `7` of family `5`. -/
def resFam5_7 : ℕ :=
  nat_literal_priv% (resFamRow 5 7)

/-- Stored row `8` of family `5`. -/
def resFam5_8 : ℕ :=
  nat_literal_priv% (resFamRow 5 8)

/-- Stored row `9` of family `5`. -/
def resFam5_9 : ℕ :=
  nat_literal_priv% (resFamRow 5 9)

/-- Stored row `10` of family `5`. -/
def resFam5_10 : ℕ :=
  nat_literal_priv% (resFamRow 5 10)

/-- Stored row `11` of family `5`. -/
def resFam5_11 : ℕ :=
  nat_literal_priv% (resFamRow 5 11)

/-- Stored row `12` of family `5`. -/
def resFam5_12 : ℕ :=
  nat_literal_priv% (resFamRow 5 12)

/-- Stored row `13` of family `5`. -/
def resFam5_13 : ℕ :=
  nat_literal_priv% (resFamRow 5 13)

/-- Stored row `14` of family `5`. -/
def resFam5_14 : ℕ :=
  nat_literal_priv% (resFamRow 5 14)

/-- Stored row `15` of family `5`. -/
def resFam5_15 : ℕ :=
  nat_literal_priv% (resFamRow 5 15)

/-- Stored row `16` of family `5`. -/
def resFam5_16 : ℕ :=
  nat_literal_priv% (resFamRow 5 16)

/-- Stored row `17` of family `5`. -/
def resFam5_17 : ℕ :=
  nat_literal_priv% (resFamRow 5 17)

/-- Stored row `18` of family `5`. -/
def resFam5_18 : ℕ :=
  nat_literal_priv% (resFamRow 5 18)

/-- Stored row `19` of family `5`. -/
def resFam5_19 : ℕ :=
  nat_literal_priv% (resFamRow 5 19)

/-- Stored row `20` of family `5`. -/
def resFam5_20 : ℕ :=
  nat_literal_priv% (resFamRow 5 20)

/-- Stored row `21` of family `5`. -/
def resFam5_21 : ℕ :=
  nat_literal_priv% (resFamRow 5 21)

/-- Stored row `22` of family `5`. -/
def resFam5_22 : ℕ :=
  nat_literal_priv% (resFamRow 5 22)

/-- Stored row `23` of family `5`. -/
def resFam5_23 : ℕ :=
  nat_literal_priv% (resFamRow 5 23)

/-- Stored row `24` of family `5`. -/
def resFam5_24 : ℕ :=
  nat_literal_priv% (resFamRow 5 24)

/-- Stored row `25` of family `5`. -/
def resFam5_25 : ℕ :=
  nat_literal_priv% (resFamRow 5 25)

/-- Stored row `26` of family `5`. -/
def resFam5_26 : ℕ :=
  nat_literal_priv% (resFamRow 5 26)

/-- Stored row `27` of family `5`. -/
def resFam5_27 : ℕ :=
  nat_literal_priv% (resFamRow 5 27)

/-- Stored row `28` of family `5`. -/
def resFam5_28 : ℕ :=
  nat_literal_priv% (resFamRow 5 28)

/-- Stored row `29` of family `5`. -/
def resFam5_29 : ℕ :=
  nat_literal_priv% (resFamRow 5 29)

/-- Stored row `30` of family `5`. -/
def resFam5_30 : ℕ :=
  nat_literal_priv% (resFamRow 5 30)

/-- Stored row `31` of family `5`. -/
def resFam5_31 : ℕ :=
  nat_literal_priv% (resFamRow 5 31)

/-- Stored row `32` of family `5`. -/
def resFam5_32 : ℕ :=
  nat_literal_priv% (resFamRow 5 32)

/-- Stored row `33` of family `5`. -/
def resFam5_33 : ℕ :=
  nat_literal_priv% (resFamRow 5 33)

/-- Stored row `34` of family `5`. -/
def resFam5_34 : ℕ :=
  nat_literal_priv% (resFamRow 5 34)

/-- Stored row `35` of family `5`. -/
def resFam5_35 : ℕ :=
  nat_literal_priv% (resFamRow 5 35)

/-- Stored row `36` of family `5`. -/
def resFam5_36 : ℕ :=
  nat_literal_priv% (resFamRow 5 36)

/-- Stored row `37` of family `5`. -/
def resFam5_37 : ℕ :=
  nat_literal_priv% (resFamRow 5 37)

/-- Stored row `38` of family `5`. -/
def resFam5_38 : ℕ :=
  nat_literal_priv% (resFamRow 5 38)

/-- Stored row `39` of family `5`. -/
def resFam5_39 : ℕ :=
  nat_literal_priv% (resFamRow 5 39)

/-- Stored row `40` of family `5`. -/
def resFam5_40 : ℕ :=
  nat_literal_priv% (resFamRow 5 40)

/-- Stored row `41` of family `5`. -/
def resFam5_41 : ℕ :=
  nat_literal_priv% (resFamRow 5 41)

/-- Stored row `42` of family `5`. -/
def resFam5_42 : ℕ :=
  nat_literal_priv% (resFamRow 5 42)

/-- Stored row `43` of family `5`. -/
def resFam5_43 : ℕ :=
  nat_literal_priv% (resFamRow 5 43)

/-- Stored row `44` of family `5`. -/
def resFam5_44 : ℕ :=
  nat_literal_priv% (resFamRow 5 44)

/-- Stored row `45` of family `5`. -/
def resFam5_45 : ℕ :=
  nat_literal_priv% (resFamRow 5 45)

/-- Stored row `46` of family `5`. -/
def resFam5_46 : ℕ :=
  nat_literal_priv% (resFamRow 5 46)

/-- Stored row `47` of family `5`. -/
def resFam5_47 : ℕ :=
  nat_literal_priv% (resFamRow 5 47)

/-- Stored row `48` of family `5`. -/
def resFam5_48 : ℕ :=
  nat_literal_priv% (resFamRow 5 48)

/-- Stored row `49` of family `5`. -/
def resFam5_49 : ℕ :=
  nat_literal_priv% (resFamRow 5 49)

/-- Stored row `50` of family `5`. -/
def resFam5_50 : ℕ :=
  nat_literal_priv% (resFamRow 5 50)

/-- Stored row `51` of family `5`. -/
def resFam5_51 : ℕ :=
  nat_literal_priv% (resFamRow 5 51)

/-- Stored row `52` of family `5`. -/
def resFam5_52 : ℕ :=
  nat_literal_priv% (resFamRow 5 52)

/-- Stored row `53` of family `5`. -/
def resFam5_53 : ℕ :=
  nat_literal_priv% (resFamRow 5 53)

/-- Stored row `54` of family `5`. -/
def resFam5_54 : ℕ :=
  nat_literal_priv% (resFamRow 5 54)

/-- Stored row `55` of family `5`. -/
def resFam5_55 : ℕ :=
  nat_literal_priv% (resFamRow 5 55)

/-- Stored row `56` of family `5`. -/
def resFam5_56 : ℕ :=
  nat_literal_priv% (resFamRow 5 56)

/-- Stored row `57` of family `5`. -/
def resFam5_57 : ℕ :=
  nat_literal_priv% (resFamRow 5 57)

/-- Stored row `58` of family `5`. -/
def resFam5_58 : ℕ :=
  nat_literal_priv% (resFamRow 5 58)

/-- Stored row `59` of family `5`. -/
def resFam5_59 : ℕ :=
  nat_literal_priv% (resFamRow 5 59)

/-- Stored row `60` of family `5`. -/
def resFam5_60 : ℕ :=
  nat_literal_priv% (resFamRow 5 60)

/-- Stored row `61` of family `5`. -/
def resFam5_61 : ℕ :=
  nat_literal_priv% (resFamRow 5 61)

/-- Stored row `62` of family `5`. -/
def resFam5_62 : ℕ :=
  nat_literal_priv% (resFamRow 5 62)

/-- Stored row `63` of family `5`. -/
def resFam5_63 : ℕ :=
  nat_literal_priv% (resFamRow 5 63)

/-- Stored row `64` of family `5`. -/
def resFam5_64 : ℕ :=
  nat_literal_priv% (resFamRow 5 64)

/-- Stored row `65` of family `5`. -/
def resFam5_65 : ℕ :=
  nat_literal_priv% (resFamRow 5 65)

/-- Stored row `66` of family `5`. -/
def resFam5_66 : ℕ :=
  nat_literal_priv% (resFamRow 5 66)

/-- Stored row `67` of family `5`. -/
def resFam5_67 : ℕ :=
  nat_literal_priv% (resFamRow 5 67)

/-- Stored row `68` of family `5`. -/
def resFam5_68 : ℕ :=
  nat_literal_priv% (resFamRow 5 68)

/-- Stored row `69` of family `5`. -/
def resFam5_69 : ℕ :=
  nat_literal_priv% (resFamRow 5 69)

/-- Stored row `70` of family `5`. -/
def resFam5_70 : ℕ :=
  nat_literal_priv% (resFamRow 5 70)

/-- Stored row `71` of family `5`. -/
def resFam5_71 : ℕ :=
  nat_literal_priv% (resFamRow 5 71)

/-- Stored row `72` of family `5`. -/
def resFam5_72 : ℕ :=
  nat_literal_priv% (resFamRow 5 72)

/-- Stored row `73` of family `5`. -/
def resFam5_73 : ℕ :=
  nat_literal_priv% (resFamRow 5 73)

/-- Stored row `74` of family `5`. -/
def resFam5_74 : ℕ :=
  nat_literal_priv% (resFamRow 5 74)

/-- Stored row `75` of family `5`. -/
def resFam5_75 : ℕ :=
  nat_literal_priv% (resFamRow 5 75)

/-- Stored row `76` of family `5`. -/
def resFam5_76 : ℕ :=
  nat_literal_priv% (resFamRow 5 76)

/-- Stored row `77` of family `5`. -/
def resFam5_77 : ℕ :=
  nat_literal_priv% (resFamRow 5 77)

/-- Stored row `78` of family `5`. -/
def resFam5_78 : ℕ :=
  nat_literal_priv% (resFamRow 5 78)

/-- Stored row `79` of family `5`. -/
def resFam5_79 : ℕ :=
  nat_literal_priv% (resFamRow 5 79)

/-- Stored row `80` of family `5`. -/
def resFam5_80 : ℕ :=
  nat_literal_priv% (resFamRow 5 80)

/-- Stored row `81` of family `5`. -/
def resFam5_81 : ℕ :=
  nat_literal_priv% (resFamRow 5 81)

/-- Stored row `82` of family `5`. -/
def resFam5_82 : ℕ :=
  nat_literal_priv% (resFamRow 5 82)

/-- Stored row `83` of family `5`. -/
def resFam5_83 : ℕ :=
  nat_literal_priv% (resFamRow 5 83)

/-- Stored row `84` of family `5`. -/
def resFam5_84 : ℕ :=
  nat_literal_priv% (resFamRow 5 84)

/-- Stored row `85` of family `5`. -/
def resFam5_85 : ℕ :=
  nat_literal_priv% (resFamRow 5 85)

/-- Stored row `86` of family `5`. -/
def resFam5_86 : ℕ :=
  nat_literal_priv% (resFamRow 5 86)

/-- Stored row `87` of family `5`. -/
def resFam5_87 : ℕ :=
  nat_literal_priv% (resFamRow 5 87)

/-- Stored row `88` of family `5`. -/
def resFam5_88 : ℕ :=
  nat_literal_priv% (resFamRow 5 88)

/-- Stored row `89` of family `5`. -/
def resFam5_89 : ℕ :=
  nat_literal_priv% (resFamRow 5 89)

/-- Stored row `90` of family `5`. -/
def resFam5_90 : ℕ :=
  nat_literal_priv% (resFamRow 5 90)

/-- Stored row `91` of family `5`. -/
def resFam5_91 : ℕ :=
  nat_literal_priv% (resFamRow 5 91)

/-- Stored row `92` of family `5`. -/
def resFam5_92 : ℕ :=
  nat_literal_priv% (resFamRow 5 92)

/-- Stored row `93` of family `5`. -/
def resFam5_93 : ℕ :=
  nat_literal_priv% (resFamRow 5 93)

/-- Stored row `94` of family `5`. -/
def resFam5_94 : ℕ :=
  nat_literal_priv% (resFamRow 5 94)

/-- Stored row `95` of family `5`. -/
def resFam5_95 : ℕ :=
  nat_literal_priv% (resFamRow 5 95)

/-- Stored row `96` of family `5`. -/
def resFam5_96 : ℕ :=
  nat_literal_priv% (resFamRow 5 96)

/-- Stored row `97` of family `5`. -/
def resFam5_97 : ℕ :=
  nat_literal_priv% (resFamRow 5 97)

/-- Stored row `98` of family `5`. -/
def resFam5_98 : ℕ :=
  nat_literal_priv% (resFamRow 5 98)

/-- Stored row `99` of family `5`. -/
def resFam5_99 : ℕ :=
  nat_literal_priv% (resFamRow 5 99)

/-- Stored row `100` of family `5`. -/
def resFam5_100 : ℕ :=
  nat_literal_priv% (resFamRow 5 100)

/-- Stored row `101` of family `5`. -/
def resFam5_101 : ℕ :=
  nat_literal_priv% (resFamRow 5 101)

/-- Stored row `102` of family `5`. -/
def resFam5_102 : ℕ :=
  nat_literal_priv% (resFamRow 5 102)

/-- Stored row `103` of family `5`. -/
def resFam5_103 : ℕ :=
  nat_literal_priv% (resFamRow 5 103)

/-- Stored row `104` of family `5`. -/
def resFam5_104 : ℕ :=
  nat_literal_priv% (resFamRow 5 104)

/-- Stored row `105` of family `5`. -/
def resFam5_105 : ℕ :=
  nat_literal_priv% (resFamRow 5 105)

/-- Stored row `106` of family `5`. -/
def resFam5_106 : ℕ :=
  nat_literal_priv% (resFamRow 5 106)

/-- Stored row `107` of family `5`. -/
def resFam5_107 : ℕ :=
  nat_literal_priv% (resFamRow 5 107)

/-- Stored row `108` of family `5`. -/
def resFam5_108 : ℕ :=
  nat_literal_priv% (resFamRow 5 108)

/-- Stored row `109` of family `5`. -/
def resFam5_109 : ℕ :=
  nat_literal_priv% (resFamRow 5 109)

/-- Stored row `110` of family `5`. -/
def resFam5_110 : ℕ :=
  nat_literal_priv% (resFamRow 5 110)

/-- Stored row `111` of family `5`. -/
def resFam5_111 : ℕ :=
  nat_literal_priv% (resFamRow 5 111)

/-- Stored row `112` of family `5`. -/
def resFam5_112 : ℕ :=
  nat_literal_priv% (resFamRow 5 112)

/-- Stored row `113` of family `5`. -/
def resFam5_113 : ℕ :=
  nat_literal_priv% (resFamRow 5 113)

/-- Stored row `114` of family `5`. -/
def resFam5_114 : ℕ :=
  nat_literal_priv% (resFamRow 5 114)

/-- Stored row `115` of family `5`. -/
def resFam5_115 : ℕ :=
  nat_literal_priv% (resFamRow 5 115)

/-- Stored row `116` of family `5`. -/
def resFam5_116 : ℕ :=
  nat_literal_priv% (resFamRow 5 116)

/-- Stored row `117` of family `5`. -/
def resFam5_117 : ℕ :=
  nat_literal_priv% (resFamRow 5 117)

/-- Stored row `118` of family `5`. -/
def resFam5_118 : ℕ :=
  nat_literal_priv% (resFamRow 5 118)

/-- Stored row `119` of family `5`. -/
def resFam5_119 : ℕ :=
  nat_literal_priv% (resFamRow 5 119)

/-- Stored row `120` of family `5`. -/
def resFam5_120 : ℕ :=
  nat_literal_priv% (resFamRow 5 120)

/-- Stored row `121` of family `5`. -/
def resFam5_121 : ℕ :=
  nat_literal_priv% (resFamRow 5 121)

/-- Stored row `122` of family `5`. -/
def resFam5_122 : ℕ :=
  nat_literal_priv% (resFamRow 5 122)

/-- Stored row `123` of family `5`. -/
def resFam5_123 : ℕ :=
  nat_literal_priv% (resFamRow 5 123)

/-- Stored row `124` of family `5`. -/
def resFam5_124 : ℕ :=
  nat_literal_priv% (resFamRow 5 124)

/-- Stored row `125` of family `5`. -/
def resFam5_125 : ℕ :=
  nat_literal_priv% (resFamRow 5 125)

/-- Stored row `126` of family `5`. -/
def resFam5_126 : ℕ :=
  nat_literal_priv% (resFamRow 5 126)

/-- Stored row `127` of family `5`. -/
def resFam5_127 : ℕ :=
  nat_literal_priv% (resFamRow 5 127)

/-- Stored row `128` of family `5`. -/
def resFam5_128 : ℕ :=
  nat_literal_priv% (resFamRow 5 128)

/-- Stored row `129` of family `5`. -/
def resFam5_129 : ℕ :=
  nat_literal_priv% (resFamRow 5 129)

/-- Stored row `130` of family `5`. -/
def resFam5_130 : ℕ :=
  nat_literal_priv% (resFamRow 5 130)

/-- Stored row `131` of family `5`. -/
def resFam5_131 : ℕ :=
  nat_literal_priv% (resFamRow 5 131)

/-- Stored row `132` of family `5`. -/
def resFam5_132 : ℕ :=
  nat_literal_priv% (resFamRow 5 132)

/-- Stored row `133` of family `5`. -/
def resFam5_133 : ℕ :=
  nat_literal_priv% (resFamRow 5 133)

/-- Stored row `134` of family `5`. -/
def resFam5_134 : ℕ :=
  nat_literal_priv% (resFamRow 5 134)

/-- Stored row `135` of family `5`. -/
def resFam5_135 : ℕ :=
  nat_literal_priv% (resFamRow 5 135)

/-- Stored row `136` of family `5`. -/
def resFam5_136 : ℕ :=
  nat_literal_priv% (resFamRow 5 136)

/-- Stored row `137` of family `5`. -/
def resFam5_137 : ℕ :=
  nat_literal_priv% (resFamRow 5 137)

/-- Stored row `138` of family `5`. -/
def resFam5_138 : ℕ :=
  nat_literal_priv% (resFamRow 5 138)

/-- Stored row `139` of family `5`. -/
def resFam5_139 : ℕ :=
  nat_literal_priv% (resFamRow 5 139)

/-- Stored row `140` of family `5`. -/
def resFam5_140 : ℕ :=
  nat_literal_priv% (resFamRow 5 140)

/-- Stored row `141` of family `5`. -/
def resFam5_141 : ℕ :=
  nat_literal_priv% (resFamRow 5 141)

/-- Stored row `142` of family `5`. -/
def resFam5_142 : ℕ :=
  nat_literal_priv% (resFamRow 5 142)

/-- Stored row `143` of family `5`. -/
def resFam5_143 : ℕ :=
  nat_literal_priv% (resFamRow 5 143)

/-- Stored row `144` of family `5`. -/
def resFam5_144 : ℕ :=
  nat_literal_priv% (resFamRow 5 144)

/-- Stored row `145` of family `5`. -/
def resFam5_145 : ℕ :=
  nat_literal_priv% (resFamRow 5 145)

/-- Stored row `146` of family `5`. -/
def resFam5_146 : ℕ :=
  nat_literal_priv% (resFamRow 5 146)

/-- Stored row `147` of family `5`. -/
def resFam5_147 : ℕ :=
  nat_literal_priv% (resFamRow 5 147)

/-- Stored row `148` of family `5`. -/
def resFam5_148 : ℕ :=
  nat_literal_priv% (resFamRow 5 148)

/-- Stored row `149` of family `5`. -/
def resFam5_149 : ℕ :=
  nat_literal_priv% (resFamRow 5 149)

/-- The stored rows of family `5` from the first. -/
def resFamList5 : List ℕ :=
  [resFam5_0, resFam5_1, resFam5_2, resFam5_3, resFam5_4, resFam5_5, resFam5_6, resFam5_7,
    resFam5_8, resFam5_9, resFam5_10, resFam5_11, resFam5_12, resFam5_13, resFam5_14, resFam5_15,
    resFam5_16, resFam5_17, resFam5_18, resFam5_19, resFam5_20, resFam5_21, resFam5_22, resFam5_23,
    resFam5_24, resFam5_25, resFam5_26, resFam5_27, resFam5_28, resFam5_29, resFam5_30, resFam5_31,
    resFam5_32, resFam5_33, resFam5_34, resFam5_35, resFam5_36, resFam5_37, resFam5_38, resFam5_39,
    resFam5_40, resFam5_41, resFam5_42, resFam5_43, resFam5_44, resFam5_45, resFam5_46, resFam5_47,
    resFam5_48, resFam5_49, resFam5_50, resFam5_51, resFam5_52, resFam5_53, resFam5_54, resFam5_55,
    resFam5_56, resFam5_57, resFam5_58, resFam5_59, resFam5_60, resFam5_61, resFam5_62, resFam5_63,
    resFam5_64, resFam5_65, resFam5_66, resFam5_67, resFam5_68, resFam5_69, resFam5_70, resFam5_71,
    resFam5_72, resFam5_73, resFam5_74, resFam5_75, resFam5_76, resFam5_77, resFam5_78, resFam5_79,
    resFam5_80, resFam5_81, resFam5_82, resFam5_83, resFam5_84, resFam5_85, resFam5_86, resFam5_87,
    resFam5_88, resFam5_89, resFam5_90, resFam5_91, resFam5_92, resFam5_93, resFam5_94, resFam5_95,
    resFam5_96, resFam5_97, resFam5_98, resFam5_99, resFam5_100, resFam5_101, resFam5_102,
    resFam5_103, resFam5_104, resFam5_105, resFam5_106, resFam5_107, resFam5_108, resFam5_109,
    resFam5_110, resFam5_111, resFam5_112, resFam5_113, resFam5_114, resFam5_115, resFam5_116,
    resFam5_117, resFam5_118, resFam5_119, resFam5_120, resFam5_121, resFam5_122, resFam5_123,
    resFam5_124, resFam5_125, resFam5_126, resFam5_127, resFam5_128, resFam5_129, resFam5_130,
    resFam5_131, resFam5_132, resFam5_133, resFam5_134, resFam5_135, resFam5_136, resFam5_137,
    resFam5_138, resFam5_139, resFam5_140, resFam5_141, resFam5_142, resFam5_143, resFam5_144,
    resFam5_145, resFam5_146, resFam5_147, resFam5_148, resFam5_149]

/-- The sum of the stored rows of family `5`. -/
def resFamSum5 : ℕ :=
  nat_literal_priv% (listRowSum resFamList5)

end NavierStokes.Nonuniqueness.Determinant
