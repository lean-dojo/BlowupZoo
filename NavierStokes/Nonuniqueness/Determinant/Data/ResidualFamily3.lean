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
# Stored angular rows of the residual kernel, family 3

The 150 packed rows `resFamRow 3 l`, `l < 150`, of family `3` (the swirl rows), computed during
elaboration, their list from the first and its sum. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `3`. -/
def resFam3_0 : ℕ :=
  nat_literal_priv% (resFamRow 3 0)

/-- Stored row `1` of family `3`. -/
def resFam3_1 : ℕ :=
  nat_literal_priv% (resFamRow 3 1)

/-- Stored row `2` of family `3`. -/
def resFam3_2 : ℕ :=
  nat_literal_priv% (resFamRow 3 2)

/-- Stored row `3` of family `3`. -/
def resFam3_3 : ℕ :=
  nat_literal_priv% (resFamRow 3 3)

/-- Stored row `4` of family `3`. -/
def resFam3_4 : ℕ :=
  nat_literal_priv% (resFamRow 3 4)

/-- Stored row `5` of family `3`. -/
def resFam3_5 : ℕ :=
  nat_literal_priv% (resFamRow 3 5)

/-- Stored row `6` of family `3`. -/
def resFam3_6 : ℕ :=
  nat_literal_priv% (resFamRow 3 6)

/-- Stored row `7` of family `3`. -/
def resFam3_7 : ℕ :=
  nat_literal_priv% (resFamRow 3 7)

/-- Stored row `8` of family `3`. -/
def resFam3_8 : ℕ :=
  nat_literal_priv% (resFamRow 3 8)

/-- Stored row `9` of family `3`. -/
def resFam3_9 : ℕ :=
  nat_literal_priv% (resFamRow 3 9)

/-- Stored row `10` of family `3`. -/
def resFam3_10 : ℕ :=
  nat_literal_priv% (resFamRow 3 10)

/-- Stored row `11` of family `3`. -/
def resFam3_11 : ℕ :=
  nat_literal_priv% (resFamRow 3 11)

/-- Stored row `12` of family `3`. -/
def resFam3_12 : ℕ :=
  nat_literal_priv% (resFamRow 3 12)

/-- Stored row `13` of family `3`. -/
def resFam3_13 : ℕ :=
  nat_literal_priv% (resFamRow 3 13)

/-- Stored row `14` of family `3`. -/
def resFam3_14 : ℕ :=
  nat_literal_priv% (resFamRow 3 14)

/-- Stored row `15` of family `3`. -/
def resFam3_15 : ℕ :=
  nat_literal_priv% (resFamRow 3 15)

/-- Stored row `16` of family `3`. -/
def resFam3_16 : ℕ :=
  nat_literal_priv% (resFamRow 3 16)

/-- Stored row `17` of family `3`. -/
def resFam3_17 : ℕ :=
  nat_literal_priv% (resFamRow 3 17)

/-- Stored row `18` of family `3`. -/
def resFam3_18 : ℕ :=
  nat_literal_priv% (resFamRow 3 18)

/-- Stored row `19` of family `3`. -/
def resFam3_19 : ℕ :=
  nat_literal_priv% (resFamRow 3 19)

/-- Stored row `20` of family `3`. -/
def resFam3_20 : ℕ :=
  nat_literal_priv% (resFamRow 3 20)

/-- Stored row `21` of family `3`. -/
def resFam3_21 : ℕ :=
  nat_literal_priv% (resFamRow 3 21)

/-- Stored row `22` of family `3`. -/
def resFam3_22 : ℕ :=
  nat_literal_priv% (resFamRow 3 22)

/-- Stored row `23` of family `3`. -/
def resFam3_23 : ℕ :=
  nat_literal_priv% (resFamRow 3 23)

/-- Stored row `24` of family `3`. -/
def resFam3_24 : ℕ :=
  nat_literal_priv% (resFamRow 3 24)

/-- Stored row `25` of family `3`. -/
def resFam3_25 : ℕ :=
  nat_literal_priv% (resFamRow 3 25)

/-- Stored row `26` of family `3`. -/
def resFam3_26 : ℕ :=
  nat_literal_priv% (resFamRow 3 26)

/-- Stored row `27` of family `3`. -/
def resFam3_27 : ℕ :=
  nat_literal_priv% (resFamRow 3 27)

/-- Stored row `28` of family `3`. -/
def resFam3_28 : ℕ :=
  nat_literal_priv% (resFamRow 3 28)

/-- Stored row `29` of family `3`. -/
def resFam3_29 : ℕ :=
  nat_literal_priv% (resFamRow 3 29)

/-- Stored row `30` of family `3`. -/
def resFam3_30 : ℕ :=
  nat_literal_priv% (resFamRow 3 30)

/-- Stored row `31` of family `3`. -/
def resFam3_31 : ℕ :=
  nat_literal_priv% (resFamRow 3 31)

/-- Stored row `32` of family `3`. -/
def resFam3_32 : ℕ :=
  nat_literal_priv% (resFamRow 3 32)

/-- Stored row `33` of family `3`. -/
def resFam3_33 : ℕ :=
  nat_literal_priv% (resFamRow 3 33)

/-- Stored row `34` of family `3`. -/
def resFam3_34 : ℕ :=
  nat_literal_priv% (resFamRow 3 34)

/-- Stored row `35` of family `3`. -/
def resFam3_35 : ℕ :=
  nat_literal_priv% (resFamRow 3 35)

/-- Stored row `36` of family `3`. -/
def resFam3_36 : ℕ :=
  nat_literal_priv% (resFamRow 3 36)

/-- Stored row `37` of family `3`. -/
def resFam3_37 : ℕ :=
  nat_literal_priv% (resFamRow 3 37)

/-- Stored row `38` of family `3`. -/
def resFam3_38 : ℕ :=
  nat_literal_priv% (resFamRow 3 38)

/-- Stored row `39` of family `3`. -/
def resFam3_39 : ℕ :=
  nat_literal_priv% (resFamRow 3 39)

/-- Stored row `40` of family `3`. -/
def resFam3_40 : ℕ :=
  nat_literal_priv% (resFamRow 3 40)

/-- Stored row `41` of family `3`. -/
def resFam3_41 : ℕ :=
  nat_literal_priv% (resFamRow 3 41)

/-- Stored row `42` of family `3`. -/
def resFam3_42 : ℕ :=
  nat_literal_priv% (resFamRow 3 42)

/-- Stored row `43` of family `3`. -/
def resFam3_43 : ℕ :=
  nat_literal_priv% (resFamRow 3 43)

/-- Stored row `44` of family `3`. -/
def resFam3_44 : ℕ :=
  nat_literal_priv% (resFamRow 3 44)

/-- Stored row `45` of family `3`. -/
def resFam3_45 : ℕ :=
  nat_literal_priv% (resFamRow 3 45)

/-- Stored row `46` of family `3`. -/
def resFam3_46 : ℕ :=
  nat_literal_priv% (resFamRow 3 46)

/-- Stored row `47` of family `3`. -/
def resFam3_47 : ℕ :=
  nat_literal_priv% (resFamRow 3 47)

/-- Stored row `48` of family `3`. -/
def resFam3_48 : ℕ :=
  nat_literal_priv% (resFamRow 3 48)

/-- Stored row `49` of family `3`. -/
def resFam3_49 : ℕ :=
  nat_literal_priv% (resFamRow 3 49)

/-- Stored row `50` of family `3`. -/
def resFam3_50 : ℕ :=
  nat_literal_priv% (resFamRow 3 50)

/-- Stored row `51` of family `3`. -/
def resFam3_51 : ℕ :=
  nat_literal_priv% (resFamRow 3 51)

/-- Stored row `52` of family `3`. -/
def resFam3_52 : ℕ :=
  nat_literal_priv% (resFamRow 3 52)

/-- Stored row `53` of family `3`. -/
def resFam3_53 : ℕ :=
  nat_literal_priv% (resFamRow 3 53)

/-- Stored row `54` of family `3`. -/
def resFam3_54 : ℕ :=
  nat_literal_priv% (resFamRow 3 54)

/-- Stored row `55` of family `3`. -/
def resFam3_55 : ℕ :=
  nat_literal_priv% (resFamRow 3 55)

/-- Stored row `56` of family `3`. -/
def resFam3_56 : ℕ :=
  nat_literal_priv% (resFamRow 3 56)

/-- Stored row `57` of family `3`. -/
def resFam3_57 : ℕ :=
  nat_literal_priv% (resFamRow 3 57)

/-- Stored row `58` of family `3`. -/
def resFam3_58 : ℕ :=
  nat_literal_priv% (resFamRow 3 58)

/-- Stored row `59` of family `3`. -/
def resFam3_59 : ℕ :=
  nat_literal_priv% (resFamRow 3 59)

/-- Stored row `60` of family `3`. -/
def resFam3_60 : ℕ :=
  nat_literal_priv% (resFamRow 3 60)

/-- Stored row `61` of family `3`. -/
def resFam3_61 : ℕ :=
  nat_literal_priv% (resFamRow 3 61)

/-- Stored row `62` of family `3`. -/
def resFam3_62 : ℕ :=
  nat_literal_priv% (resFamRow 3 62)

/-- Stored row `63` of family `3`. -/
def resFam3_63 : ℕ :=
  nat_literal_priv% (resFamRow 3 63)

/-- Stored row `64` of family `3`. -/
def resFam3_64 : ℕ :=
  nat_literal_priv% (resFamRow 3 64)

/-- Stored row `65` of family `3`. -/
def resFam3_65 : ℕ :=
  nat_literal_priv% (resFamRow 3 65)

/-- Stored row `66` of family `3`. -/
def resFam3_66 : ℕ :=
  nat_literal_priv% (resFamRow 3 66)

/-- Stored row `67` of family `3`. -/
def resFam3_67 : ℕ :=
  nat_literal_priv% (resFamRow 3 67)

/-- Stored row `68` of family `3`. -/
def resFam3_68 : ℕ :=
  nat_literal_priv% (resFamRow 3 68)

/-- Stored row `69` of family `3`. -/
def resFam3_69 : ℕ :=
  nat_literal_priv% (resFamRow 3 69)

/-- Stored row `70` of family `3`. -/
def resFam3_70 : ℕ :=
  nat_literal_priv% (resFamRow 3 70)

/-- Stored row `71` of family `3`. -/
def resFam3_71 : ℕ :=
  nat_literal_priv% (resFamRow 3 71)

/-- Stored row `72` of family `3`. -/
def resFam3_72 : ℕ :=
  nat_literal_priv% (resFamRow 3 72)

/-- Stored row `73` of family `3`. -/
def resFam3_73 : ℕ :=
  nat_literal_priv% (resFamRow 3 73)

/-- Stored row `74` of family `3`. -/
def resFam3_74 : ℕ :=
  nat_literal_priv% (resFamRow 3 74)

/-- Stored row `75` of family `3`. -/
def resFam3_75 : ℕ :=
  nat_literal_priv% (resFamRow 3 75)

/-- Stored row `76` of family `3`. -/
def resFam3_76 : ℕ :=
  nat_literal_priv% (resFamRow 3 76)

/-- Stored row `77` of family `3`. -/
def resFam3_77 : ℕ :=
  nat_literal_priv% (resFamRow 3 77)

/-- Stored row `78` of family `3`. -/
def resFam3_78 : ℕ :=
  nat_literal_priv% (resFamRow 3 78)

/-- Stored row `79` of family `3`. -/
def resFam3_79 : ℕ :=
  nat_literal_priv% (resFamRow 3 79)

/-- Stored row `80` of family `3`. -/
def resFam3_80 : ℕ :=
  nat_literal_priv% (resFamRow 3 80)

/-- Stored row `81` of family `3`. -/
def resFam3_81 : ℕ :=
  nat_literal_priv% (resFamRow 3 81)

/-- Stored row `82` of family `3`. -/
def resFam3_82 : ℕ :=
  nat_literal_priv% (resFamRow 3 82)

/-- Stored row `83` of family `3`. -/
def resFam3_83 : ℕ :=
  nat_literal_priv% (resFamRow 3 83)

/-- Stored row `84` of family `3`. -/
def resFam3_84 : ℕ :=
  nat_literal_priv% (resFamRow 3 84)

/-- Stored row `85` of family `3`. -/
def resFam3_85 : ℕ :=
  nat_literal_priv% (resFamRow 3 85)

/-- Stored row `86` of family `3`. -/
def resFam3_86 : ℕ :=
  nat_literal_priv% (resFamRow 3 86)

/-- Stored row `87` of family `3`. -/
def resFam3_87 : ℕ :=
  nat_literal_priv% (resFamRow 3 87)

/-- Stored row `88` of family `3`. -/
def resFam3_88 : ℕ :=
  nat_literal_priv% (resFamRow 3 88)

/-- Stored row `89` of family `3`. -/
def resFam3_89 : ℕ :=
  nat_literal_priv% (resFamRow 3 89)

/-- Stored row `90` of family `3`. -/
def resFam3_90 : ℕ :=
  nat_literal_priv% (resFamRow 3 90)

/-- Stored row `91` of family `3`. -/
def resFam3_91 : ℕ :=
  nat_literal_priv% (resFamRow 3 91)

/-- Stored row `92` of family `3`. -/
def resFam3_92 : ℕ :=
  nat_literal_priv% (resFamRow 3 92)

/-- Stored row `93` of family `3`. -/
def resFam3_93 : ℕ :=
  nat_literal_priv% (resFamRow 3 93)

/-- Stored row `94` of family `3`. -/
def resFam3_94 : ℕ :=
  nat_literal_priv% (resFamRow 3 94)

/-- Stored row `95` of family `3`. -/
def resFam3_95 : ℕ :=
  nat_literal_priv% (resFamRow 3 95)

/-- Stored row `96` of family `3`. -/
def resFam3_96 : ℕ :=
  nat_literal_priv% (resFamRow 3 96)

/-- Stored row `97` of family `3`. -/
def resFam3_97 : ℕ :=
  nat_literal_priv% (resFamRow 3 97)

/-- Stored row `98` of family `3`. -/
def resFam3_98 : ℕ :=
  nat_literal_priv% (resFamRow 3 98)

/-- Stored row `99` of family `3`. -/
def resFam3_99 : ℕ :=
  nat_literal_priv% (resFamRow 3 99)

/-- Stored row `100` of family `3`. -/
def resFam3_100 : ℕ :=
  nat_literal_priv% (resFamRow 3 100)

/-- Stored row `101` of family `3`. -/
def resFam3_101 : ℕ :=
  nat_literal_priv% (resFamRow 3 101)

/-- Stored row `102` of family `3`. -/
def resFam3_102 : ℕ :=
  nat_literal_priv% (resFamRow 3 102)

/-- Stored row `103` of family `3`. -/
def resFam3_103 : ℕ :=
  nat_literal_priv% (resFamRow 3 103)

/-- Stored row `104` of family `3`. -/
def resFam3_104 : ℕ :=
  nat_literal_priv% (resFamRow 3 104)

/-- Stored row `105` of family `3`. -/
def resFam3_105 : ℕ :=
  nat_literal_priv% (resFamRow 3 105)

/-- Stored row `106` of family `3`. -/
def resFam3_106 : ℕ :=
  nat_literal_priv% (resFamRow 3 106)

/-- Stored row `107` of family `3`. -/
def resFam3_107 : ℕ :=
  nat_literal_priv% (resFamRow 3 107)

/-- Stored row `108` of family `3`. -/
def resFam3_108 : ℕ :=
  nat_literal_priv% (resFamRow 3 108)

/-- Stored row `109` of family `3`. -/
def resFam3_109 : ℕ :=
  nat_literal_priv% (resFamRow 3 109)

/-- Stored row `110` of family `3`. -/
def resFam3_110 : ℕ :=
  nat_literal_priv% (resFamRow 3 110)

/-- Stored row `111` of family `3`. -/
def resFam3_111 : ℕ :=
  nat_literal_priv% (resFamRow 3 111)

/-- Stored row `112` of family `3`. -/
def resFam3_112 : ℕ :=
  nat_literal_priv% (resFamRow 3 112)

/-- Stored row `113` of family `3`. -/
def resFam3_113 : ℕ :=
  nat_literal_priv% (resFamRow 3 113)

/-- Stored row `114` of family `3`. -/
def resFam3_114 : ℕ :=
  nat_literal_priv% (resFamRow 3 114)

/-- Stored row `115` of family `3`. -/
def resFam3_115 : ℕ :=
  nat_literal_priv% (resFamRow 3 115)

/-- Stored row `116` of family `3`. -/
def resFam3_116 : ℕ :=
  nat_literal_priv% (resFamRow 3 116)

/-- Stored row `117` of family `3`. -/
def resFam3_117 : ℕ :=
  nat_literal_priv% (resFamRow 3 117)

/-- Stored row `118` of family `3`. -/
def resFam3_118 : ℕ :=
  nat_literal_priv% (resFamRow 3 118)

/-- Stored row `119` of family `3`. -/
def resFam3_119 : ℕ :=
  nat_literal_priv% (resFamRow 3 119)

/-- Stored row `120` of family `3`. -/
def resFam3_120 : ℕ :=
  nat_literal_priv% (resFamRow 3 120)

/-- Stored row `121` of family `3`. -/
def resFam3_121 : ℕ :=
  nat_literal_priv% (resFamRow 3 121)

/-- Stored row `122` of family `3`. -/
def resFam3_122 : ℕ :=
  nat_literal_priv% (resFamRow 3 122)

/-- Stored row `123` of family `3`. -/
def resFam3_123 : ℕ :=
  nat_literal_priv% (resFamRow 3 123)

/-- Stored row `124` of family `3`. -/
def resFam3_124 : ℕ :=
  nat_literal_priv% (resFamRow 3 124)

/-- Stored row `125` of family `3`. -/
def resFam3_125 : ℕ :=
  nat_literal_priv% (resFamRow 3 125)

/-- Stored row `126` of family `3`. -/
def resFam3_126 : ℕ :=
  nat_literal_priv% (resFamRow 3 126)

/-- Stored row `127` of family `3`. -/
def resFam3_127 : ℕ :=
  nat_literal_priv% (resFamRow 3 127)

/-- Stored row `128` of family `3`. -/
def resFam3_128 : ℕ :=
  nat_literal_priv% (resFamRow 3 128)

/-- Stored row `129` of family `3`. -/
def resFam3_129 : ℕ :=
  nat_literal_priv% (resFamRow 3 129)

/-- Stored row `130` of family `3`. -/
def resFam3_130 : ℕ :=
  nat_literal_priv% (resFamRow 3 130)

/-- Stored row `131` of family `3`. -/
def resFam3_131 : ℕ :=
  nat_literal_priv% (resFamRow 3 131)

/-- Stored row `132` of family `3`. -/
def resFam3_132 : ℕ :=
  nat_literal_priv% (resFamRow 3 132)

/-- Stored row `133` of family `3`. -/
def resFam3_133 : ℕ :=
  nat_literal_priv% (resFamRow 3 133)

/-- Stored row `134` of family `3`. -/
def resFam3_134 : ℕ :=
  nat_literal_priv% (resFamRow 3 134)

/-- Stored row `135` of family `3`. -/
def resFam3_135 : ℕ :=
  nat_literal_priv% (resFamRow 3 135)

/-- Stored row `136` of family `3`. -/
def resFam3_136 : ℕ :=
  nat_literal_priv% (resFamRow 3 136)

/-- Stored row `137` of family `3`. -/
def resFam3_137 : ℕ :=
  nat_literal_priv% (resFamRow 3 137)

/-- Stored row `138` of family `3`. -/
def resFam3_138 : ℕ :=
  nat_literal_priv% (resFamRow 3 138)

/-- Stored row `139` of family `3`. -/
def resFam3_139 : ℕ :=
  nat_literal_priv% (resFamRow 3 139)

/-- Stored row `140` of family `3`. -/
def resFam3_140 : ℕ :=
  nat_literal_priv% (resFamRow 3 140)

/-- Stored row `141` of family `3`. -/
def resFam3_141 : ℕ :=
  nat_literal_priv% (resFamRow 3 141)

/-- Stored row `142` of family `3`. -/
def resFam3_142 : ℕ :=
  nat_literal_priv% (resFamRow 3 142)

/-- Stored row `143` of family `3`. -/
def resFam3_143 : ℕ :=
  nat_literal_priv% (resFamRow 3 143)

/-- Stored row `144` of family `3`. -/
def resFam3_144 : ℕ :=
  nat_literal_priv% (resFamRow 3 144)

/-- Stored row `145` of family `3`. -/
def resFam3_145 : ℕ :=
  nat_literal_priv% (resFamRow 3 145)

/-- Stored row `146` of family `3`. -/
def resFam3_146 : ℕ :=
  nat_literal_priv% (resFamRow 3 146)

/-- Stored row `147` of family `3`. -/
def resFam3_147 : ℕ :=
  nat_literal_priv% (resFamRow 3 147)

/-- Stored row `148` of family `3`. -/
def resFam3_148 : ℕ :=
  nat_literal_priv% (resFamRow 3 148)

/-- Stored row `149` of family `3`. -/
def resFam3_149 : ℕ :=
  nat_literal_priv% (resFamRow 3 149)

/-- The stored rows of family `3` from the first. -/
def resFamList3 : List ℕ :=
  [resFam3_0, resFam3_1, resFam3_2, resFam3_3, resFam3_4, resFam3_5, resFam3_6, resFam3_7,
    resFam3_8, resFam3_9, resFam3_10, resFam3_11, resFam3_12, resFam3_13, resFam3_14, resFam3_15,
    resFam3_16, resFam3_17, resFam3_18, resFam3_19, resFam3_20, resFam3_21, resFam3_22, resFam3_23,
    resFam3_24, resFam3_25, resFam3_26, resFam3_27, resFam3_28, resFam3_29, resFam3_30, resFam3_31,
    resFam3_32, resFam3_33, resFam3_34, resFam3_35, resFam3_36, resFam3_37, resFam3_38, resFam3_39,
    resFam3_40, resFam3_41, resFam3_42, resFam3_43, resFam3_44, resFam3_45, resFam3_46, resFam3_47,
    resFam3_48, resFam3_49, resFam3_50, resFam3_51, resFam3_52, resFam3_53, resFam3_54, resFam3_55,
    resFam3_56, resFam3_57, resFam3_58, resFam3_59, resFam3_60, resFam3_61, resFam3_62, resFam3_63,
    resFam3_64, resFam3_65, resFam3_66, resFam3_67, resFam3_68, resFam3_69, resFam3_70, resFam3_71,
    resFam3_72, resFam3_73, resFam3_74, resFam3_75, resFam3_76, resFam3_77, resFam3_78, resFam3_79,
    resFam3_80, resFam3_81, resFam3_82, resFam3_83, resFam3_84, resFam3_85, resFam3_86, resFam3_87,
    resFam3_88, resFam3_89, resFam3_90, resFam3_91, resFam3_92, resFam3_93, resFam3_94, resFam3_95,
    resFam3_96, resFam3_97, resFam3_98, resFam3_99, resFam3_100, resFam3_101, resFam3_102,
    resFam3_103, resFam3_104, resFam3_105, resFam3_106, resFam3_107, resFam3_108, resFam3_109,
    resFam3_110, resFam3_111, resFam3_112, resFam3_113, resFam3_114, resFam3_115, resFam3_116,
    resFam3_117, resFam3_118, resFam3_119, resFam3_120, resFam3_121, resFam3_122, resFam3_123,
    resFam3_124, resFam3_125, resFam3_126, resFam3_127, resFam3_128, resFam3_129, resFam3_130,
    resFam3_131, resFam3_132, resFam3_133, resFam3_134, resFam3_135, resFam3_136, resFam3_137,
    resFam3_138, resFam3_139, resFam3_140, resFam3_141, resFam3_142, resFam3_143, resFam3_144,
    resFam3_145, resFam3_146, resFam3_147, resFam3_148, resFam3_149]

/-- The sum of the stored rows of family `3`. -/
def resFamSum3 : ℕ :=
  nat_literal_priv% (listRowSum resFamList3)

end NavierStokes.Nonuniqueness.Determinant
