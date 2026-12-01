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
# Stored angular rows of the residual kernel, family 12

The 150 packed rows `resFamRow 12 l`, `l < 150`, of family `12` (the profile scalar derivative
rows), computed during elaboration, their list from the first and its sum. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `12`. -/
def resFam12_0 : ℕ :=
  nat_literal_priv% (resFamRow 12 0)

/-- Stored row `1` of family `12`. -/
def resFam12_1 : ℕ :=
  nat_literal_priv% (resFamRow 12 1)

/-- Stored row `2` of family `12`. -/
def resFam12_2 : ℕ :=
  nat_literal_priv% (resFamRow 12 2)

/-- Stored row `3` of family `12`. -/
def resFam12_3 : ℕ :=
  nat_literal_priv% (resFamRow 12 3)

/-- Stored row `4` of family `12`. -/
def resFam12_4 : ℕ :=
  nat_literal_priv% (resFamRow 12 4)

/-- Stored row `5` of family `12`. -/
def resFam12_5 : ℕ :=
  nat_literal_priv% (resFamRow 12 5)

/-- Stored row `6` of family `12`. -/
def resFam12_6 : ℕ :=
  nat_literal_priv% (resFamRow 12 6)

/-- Stored row `7` of family `12`. -/
def resFam12_7 : ℕ :=
  nat_literal_priv% (resFamRow 12 7)

/-- Stored row `8` of family `12`. -/
def resFam12_8 : ℕ :=
  nat_literal_priv% (resFamRow 12 8)

/-- Stored row `9` of family `12`. -/
def resFam12_9 : ℕ :=
  nat_literal_priv% (resFamRow 12 9)

/-- Stored row `10` of family `12`. -/
def resFam12_10 : ℕ :=
  nat_literal_priv% (resFamRow 12 10)

/-- Stored row `11` of family `12`. -/
def resFam12_11 : ℕ :=
  nat_literal_priv% (resFamRow 12 11)

/-- Stored row `12` of family `12`. -/
def resFam12_12 : ℕ :=
  nat_literal_priv% (resFamRow 12 12)

/-- Stored row `13` of family `12`. -/
def resFam12_13 : ℕ :=
  nat_literal_priv% (resFamRow 12 13)

/-- Stored row `14` of family `12`. -/
def resFam12_14 : ℕ :=
  nat_literal_priv% (resFamRow 12 14)

/-- Stored row `15` of family `12`. -/
def resFam12_15 : ℕ :=
  nat_literal_priv% (resFamRow 12 15)

/-- Stored row `16` of family `12`. -/
def resFam12_16 : ℕ :=
  nat_literal_priv% (resFamRow 12 16)

/-- Stored row `17` of family `12`. -/
def resFam12_17 : ℕ :=
  nat_literal_priv% (resFamRow 12 17)

/-- Stored row `18` of family `12`. -/
def resFam12_18 : ℕ :=
  nat_literal_priv% (resFamRow 12 18)

/-- Stored row `19` of family `12`. -/
def resFam12_19 : ℕ :=
  nat_literal_priv% (resFamRow 12 19)

/-- Stored row `20` of family `12`. -/
def resFam12_20 : ℕ :=
  nat_literal_priv% (resFamRow 12 20)

/-- Stored row `21` of family `12`. -/
def resFam12_21 : ℕ :=
  nat_literal_priv% (resFamRow 12 21)

/-- Stored row `22` of family `12`. -/
def resFam12_22 : ℕ :=
  nat_literal_priv% (resFamRow 12 22)

/-- Stored row `23` of family `12`. -/
def resFam12_23 : ℕ :=
  nat_literal_priv% (resFamRow 12 23)

/-- Stored row `24` of family `12`. -/
def resFam12_24 : ℕ :=
  nat_literal_priv% (resFamRow 12 24)

/-- Stored row `25` of family `12`. -/
def resFam12_25 : ℕ :=
  nat_literal_priv% (resFamRow 12 25)

/-- Stored row `26` of family `12`. -/
def resFam12_26 : ℕ :=
  nat_literal_priv% (resFamRow 12 26)

/-- Stored row `27` of family `12`. -/
def resFam12_27 : ℕ :=
  nat_literal_priv% (resFamRow 12 27)

/-- Stored row `28` of family `12`. -/
def resFam12_28 : ℕ :=
  nat_literal_priv% (resFamRow 12 28)

/-- Stored row `29` of family `12`. -/
def resFam12_29 : ℕ :=
  nat_literal_priv% (resFamRow 12 29)

/-- Stored row `30` of family `12`. -/
def resFam12_30 : ℕ :=
  nat_literal_priv% (resFamRow 12 30)

/-- Stored row `31` of family `12`. -/
def resFam12_31 : ℕ :=
  nat_literal_priv% (resFamRow 12 31)

/-- Stored row `32` of family `12`. -/
def resFam12_32 : ℕ :=
  nat_literal_priv% (resFamRow 12 32)

/-- Stored row `33` of family `12`. -/
def resFam12_33 : ℕ :=
  nat_literal_priv% (resFamRow 12 33)

/-- Stored row `34` of family `12`. -/
def resFam12_34 : ℕ :=
  nat_literal_priv% (resFamRow 12 34)

/-- Stored row `35` of family `12`. -/
def resFam12_35 : ℕ :=
  nat_literal_priv% (resFamRow 12 35)

/-- Stored row `36` of family `12`. -/
def resFam12_36 : ℕ :=
  nat_literal_priv% (resFamRow 12 36)

/-- Stored row `37` of family `12`. -/
def resFam12_37 : ℕ :=
  nat_literal_priv% (resFamRow 12 37)

/-- Stored row `38` of family `12`. -/
def resFam12_38 : ℕ :=
  nat_literal_priv% (resFamRow 12 38)

/-- Stored row `39` of family `12`. -/
def resFam12_39 : ℕ :=
  nat_literal_priv% (resFamRow 12 39)

/-- Stored row `40` of family `12`. -/
def resFam12_40 : ℕ :=
  nat_literal_priv% (resFamRow 12 40)

/-- Stored row `41` of family `12`. -/
def resFam12_41 : ℕ :=
  nat_literal_priv% (resFamRow 12 41)

/-- Stored row `42` of family `12`. -/
def resFam12_42 : ℕ :=
  nat_literal_priv% (resFamRow 12 42)

/-- Stored row `43` of family `12`. -/
def resFam12_43 : ℕ :=
  nat_literal_priv% (resFamRow 12 43)

/-- Stored row `44` of family `12`. -/
def resFam12_44 : ℕ :=
  nat_literal_priv% (resFamRow 12 44)

/-- Stored row `45` of family `12`. -/
def resFam12_45 : ℕ :=
  nat_literal_priv% (resFamRow 12 45)

/-- Stored row `46` of family `12`. -/
def resFam12_46 : ℕ :=
  nat_literal_priv% (resFamRow 12 46)

/-- Stored row `47` of family `12`. -/
def resFam12_47 : ℕ :=
  nat_literal_priv% (resFamRow 12 47)

/-- Stored row `48` of family `12`. -/
def resFam12_48 : ℕ :=
  nat_literal_priv% (resFamRow 12 48)

/-- Stored row `49` of family `12`. -/
def resFam12_49 : ℕ :=
  nat_literal_priv% (resFamRow 12 49)

/-- Stored row `50` of family `12`. -/
def resFam12_50 : ℕ :=
  nat_literal_priv% (resFamRow 12 50)

/-- Stored row `51` of family `12`. -/
def resFam12_51 : ℕ :=
  nat_literal_priv% (resFamRow 12 51)

/-- Stored row `52` of family `12`. -/
def resFam12_52 : ℕ :=
  nat_literal_priv% (resFamRow 12 52)

/-- Stored row `53` of family `12`. -/
def resFam12_53 : ℕ :=
  nat_literal_priv% (resFamRow 12 53)

/-- Stored row `54` of family `12`. -/
def resFam12_54 : ℕ :=
  nat_literal_priv% (resFamRow 12 54)

/-- Stored row `55` of family `12`. -/
def resFam12_55 : ℕ :=
  nat_literal_priv% (resFamRow 12 55)

/-- Stored row `56` of family `12`. -/
def resFam12_56 : ℕ :=
  nat_literal_priv% (resFamRow 12 56)

/-- Stored row `57` of family `12`. -/
def resFam12_57 : ℕ :=
  nat_literal_priv% (resFamRow 12 57)

/-- Stored row `58` of family `12`. -/
def resFam12_58 : ℕ :=
  nat_literal_priv% (resFamRow 12 58)

/-- Stored row `59` of family `12`. -/
def resFam12_59 : ℕ :=
  nat_literal_priv% (resFamRow 12 59)

/-- Stored row `60` of family `12`. -/
def resFam12_60 : ℕ :=
  nat_literal_priv% (resFamRow 12 60)

/-- Stored row `61` of family `12`. -/
def resFam12_61 : ℕ :=
  nat_literal_priv% (resFamRow 12 61)

/-- Stored row `62` of family `12`. -/
def resFam12_62 : ℕ :=
  nat_literal_priv% (resFamRow 12 62)

/-- Stored row `63` of family `12`. -/
def resFam12_63 : ℕ :=
  nat_literal_priv% (resFamRow 12 63)

/-- Stored row `64` of family `12`. -/
def resFam12_64 : ℕ :=
  nat_literal_priv% (resFamRow 12 64)

/-- Stored row `65` of family `12`. -/
def resFam12_65 : ℕ :=
  nat_literal_priv% (resFamRow 12 65)

/-- Stored row `66` of family `12`. -/
def resFam12_66 : ℕ :=
  nat_literal_priv% (resFamRow 12 66)

/-- Stored row `67` of family `12`. -/
def resFam12_67 : ℕ :=
  nat_literal_priv% (resFamRow 12 67)

/-- Stored row `68` of family `12`. -/
def resFam12_68 : ℕ :=
  nat_literal_priv% (resFamRow 12 68)

/-- Stored row `69` of family `12`. -/
def resFam12_69 : ℕ :=
  nat_literal_priv% (resFamRow 12 69)

/-- Stored row `70` of family `12`. -/
def resFam12_70 : ℕ :=
  nat_literal_priv% (resFamRow 12 70)

/-- Stored row `71` of family `12`. -/
def resFam12_71 : ℕ :=
  nat_literal_priv% (resFamRow 12 71)

/-- Stored row `72` of family `12`. -/
def resFam12_72 : ℕ :=
  nat_literal_priv% (resFamRow 12 72)

/-- Stored row `73` of family `12`. -/
def resFam12_73 : ℕ :=
  nat_literal_priv% (resFamRow 12 73)

/-- Stored row `74` of family `12`. -/
def resFam12_74 : ℕ :=
  nat_literal_priv% (resFamRow 12 74)

/-- Stored row `75` of family `12`. -/
def resFam12_75 : ℕ :=
  nat_literal_priv% (resFamRow 12 75)

/-- Stored row `76` of family `12`. -/
def resFam12_76 : ℕ :=
  nat_literal_priv% (resFamRow 12 76)

/-- Stored row `77` of family `12`. -/
def resFam12_77 : ℕ :=
  nat_literal_priv% (resFamRow 12 77)

/-- Stored row `78` of family `12`. -/
def resFam12_78 : ℕ :=
  nat_literal_priv% (resFamRow 12 78)

/-- Stored row `79` of family `12`. -/
def resFam12_79 : ℕ :=
  nat_literal_priv% (resFamRow 12 79)

/-- Stored row `80` of family `12`. -/
def resFam12_80 : ℕ :=
  nat_literal_priv% (resFamRow 12 80)

/-- Stored row `81` of family `12`. -/
def resFam12_81 : ℕ :=
  nat_literal_priv% (resFamRow 12 81)

/-- Stored row `82` of family `12`. -/
def resFam12_82 : ℕ :=
  nat_literal_priv% (resFamRow 12 82)

/-- Stored row `83` of family `12`. -/
def resFam12_83 : ℕ :=
  nat_literal_priv% (resFamRow 12 83)

/-- Stored row `84` of family `12`. -/
def resFam12_84 : ℕ :=
  nat_literal_priv% (resFamRow 12 84)

/-- Stored row `85` of family `12`. -/
def resFam12_85 : ℕ :=
  nat_literal_priv% (resFamRow 12 85)

/-- Stored row `86` of family `12`. -/
def resFam12_86 : ℕ :=
  nat_literal_priv% (resFamRow 12 86)

/-- Stored row `87` of family `12`. -/
def resFam12_87 : ℕ :=
  nat_literal_priv% (resFamRow 12 87)

/-- Stored row `88` of family `12`. -/
def resFam12_88 : ℕ :=
  nat_literal_priv% (resFamRow 12 88)

/-- Stored row `89` of family `12`. -/
def resFam12_89 : ℕ :=
  nat_literal_priv% (resFamRow 12 89)

/-- Stored row `90` of family `12`. -/
def resFam12_90 : ℕ :=
  nat_literal_priv% (resFamRow 12 90)

/-- Stored row `91` of family `12`. -/
def resFam12_91 : ℕ :=
  nat_literal_priv% (resFamRow 12 91)

/-- Stored row `92` of family `12`. -/
def resFam12_92 : ℕ :=
  nat_literal_priv% (resFamRow 12 92)

/-- Stored row `93` of family `12`. -/
def resFam12_93 : ℕ :=
  nat_literal_priv% (resFamRow 12 93)

/-- Stored row `94` of family `12`. -/
def resFam12_94 : ℕ :=
  nat_literal_priv% (resFamRow 12 94)

/-- Stored row `95` of family `12`. -/
def resFam12_95 : ℕ :=
  nat_literal_priv% (resFamRow 12 95)

/-- Stored row `96` of family `12`. -/
def resFam12_96 : ℕ :=
  nat_literal_priv% (resFamRow 12 96)

/-- Stored row `97` of family `12`. -/
def resFam12_97 : ℕ :=
  nat_literal_priv% (resFamRow 12 97)

/-- Stored row `98` of family `12`. -/
def resFam12_98 : ℕ :=
  nat_literal_priv% (resFamRow 12 98)

/-- Stored row `99` of family `12`. -/
def resFam12_99 : ℕ :=
  nat_literal_priv% (resFamRow 12 99)

/-- Stored row `100` of family `12`. -/
def resFam12_100 : ℕ :=
  nat_literal_priv% (resFamRow 12 100)

/-- Stored row `101` of family `12`. -/
def resFam12_101 : ℕ :=
  nat_literal_priv% (resFamRow 12 101)

/-- Stored row `102` of family `12`. -/
def resFam12_102 : ℕ :=
  nat_literal_priv% (resFamRow 12 102)

/-- Stored row `103` of family `12`. -/
def resFam12_103 : ℕ :=
  nat_literal_priv% (resFamRow 12 103)

/-- Stored row `104` of family `12`. -/
def resFam12_104 : ℕ :=
  nat_literal_priv% (resFamRow 12 104)

/-- Stored row `105` of family `12`. -/
def resFam12_105 : ℕ :=
  nat_literal_priv% (resFamRow 12 105)

/-- Stored row `106` of family `12`. -/
def resFam12_106 : ℕ :=
  nat_literal_priv% (resFamRow 12 106)

/-- Stored row `107` of family `12`. -/
def resFam12_107 : ℕ :=
  nat_literal_priv% (resFamRow 12 107)

/-- Stored row `108` of family `12`. -/
def resFam12_108 : ℕ :=
  nat_literal_priv% (resFamRow 12 108)

/-- Stored row `109` of family `12`. -/
def resFam12_109 : ℕ :=
  nat_literal_priv% (resFamRow 12 109)

/-- Stored row `110` of family `12`. -/
def resFam12_110 : ℕ :=
  nat_literal_priv% (resFamRow 12 110)

/-- Stored row `111` of family `12`. -/
def resFam12_111 : ℕ :=
  nat_literal_priv% (resFamRow 12 111)

/-- Stored row `112` of family `12`. -/
def resFam12_112 : ℕ :=
  nat_literal_priv% (resFamRow 12 112)

/-- Stored row `113` of family `12`. -/
def resFam12_113 : ℕ :=
  nat_literal_priv% (resFamRow 12 113)

/-- Stored row `114` of family `12`. -/
def resFam12_114 : ℕ :=
  nat_literal_priv% (resFamRow 12 114)

/-- Stored row `115` of family `12`. -/
def resFam12_115 : ℕ :=
  nat_literal_priv% (resFamRow 12 115)

/-- Stored row `116` of family `12`. -/
def resFam12_116 : ℕ :=
  nat_literal_priv% (resFamRow 12 116)

/-- Stored row `117` of family `12`. -/
def resFam12_117 : ℕ :=
  nat_literal_priv% (resFamRow 12 117)

/-- Stored row `118` of family `12`. -/
def resFam12_118 : ℕ :=
  nat_literal_priv% (resFamRow 12 118)

/-- Stored row `119` of family `12`. -/
def resFam12_119 : ℕ :=
  nat_literal_priv% (resFamRow 12 119)

/-- Stored row `120` of family `12`. -/
def resFam12_120 : ℕ :=
  nat_literal_priv% (resFamRow 12 120)

/-- Stored row `121` of family `12`. -/
def resFam12_121 : ℕ :=
  nat_literal_priv% (resFamRow 12 121)

/-- Stored row `122` of family `12`. -/
def resFam12_122 : ℕ :=
  nat_literal_priv% (resFamRow 12 122)

/-- Stored row `123` of family `12`. -/
def resFam12_123 : ℕ :=
  nat_literal_priv% (resFamRow 12 123)

/-- Stored row `124` of family `12`. -/
def resFam12_124 : ℕ :=
  nat_literal_priv% (resFamRow 12 124)

/-- Stored row `125` of family `12`. -/
def resFam12_125 : ℕ :=
  nat_literal_priv% (resFamRow 12 125)

/-- Stored row `126` of family `12`. -/
def resFam12_126 : ℕ :=
  nat_literal_priv% (resFamRow 12 126)

/-- Stored row `127` of family `12`. -/
def resFam12_127 : ℕ :=
  nat_literal_priv% (resFamRow 12 127)

/-- Stored row `128` of family `12`. -/
def resFam12_128 : ℕ :=
  nat_literal_priv% (resFamRow 12 128)

/-- Stored row `129` of family `12`. -/
def resFam12_129 : ℕ :=
  nat_literal_priv% (resFamRow 12 129)

/-- Stored row `130` of family `12`. -/
def resFam12_130 : ℕ :=
  nat_literal_priv% (resFamRow 12 130)

/-- Stored row `131` of family `12`. -/
def resFam12_131 : ℕ :=
  nat_literal_priv% (resFamRow 12 131)

/-- Stored row `132` of family `12`. -/
def resFam12_132 : ℕ :=
  nat_literal_priv% (resFamRow 12 132)

/-- Stored row `133` of family `12`. -/
def resFam12_133 : ℕ :=
  nat_literal_priv% (resFamRow 12 133)

/-- Stored row `134` of family `12`. -/
def resFam12_134 : ℕ :=
  nat_literal_priv% (resFamRow 12 134)

/-- Stored row `135` of family `12`. -/
def resFam12_135 : ℕ :=
  nat_literal_priv% (resFamRow 12 135)

/-- Stored row `136` of family `12`. -/
def resFam12_136 : ℕ :=
  nat_literal_priv% (resFamRow 12 136)

/-- Stored row `137` of family `12`. -/
def resFam12_137 : ℕ :=
  nat_literal_priv% (resFamRow 12 137)

/-- Stored row `138` of family `12`. -/
def resFam12_138 : ℕ :=
  nat_literal_priv% (resFamRow 12 138)

/-- Stored row `139` of family `12`. -/
def resFam12_139 : ℕ :=
  nat_literal_priv% (resFamRow 12 139)

/-- Stored row `140` of family `12`. -/
def resFam12_140 : ℕ :=
  nat_literal_priv% (resFamRow 12 140)

/-- Stored row `141` of family `12`. -/
def resFam12_141 : ℕ :=
  nat_literal_priv% (resFamRow 12 141)

/-- Stored row `142` of family `12`. -/
def resFam12_142 : ℕ :=
  nat_literal_priv% (resFamRow 12 142)

/-- Stored row `143` of family `12`. -/
def resFam12_143 : ℕ :=
  nat_literal_priv% (resFamRow 12 143)

/-- Stored row `144` of family `12`. -/
def resFam12_144 : ℕ :=
  nat_literal_priv% (resFamRow 12 144)

/-- Stored row `145` of family `12`. -/
def resFam12_145 : ℕ :=
  nat_literal_priv% (resFamRow 12 145)

/-- Stored row `146` of family `12`. -/
def resFam12_146 : ℕ :=
  nat_literal_priv% (resFamRow 12 146)

/-- Stored row `147` of family `12`. -/
def resFam12_147 : ℕ :=
  nat_literal_priv% (resFamRow 12 147)

/-- Stored row `148` of family `12`. -/
def resFam12_148 : ℕ :=
  nat_literal_priv% (resFamRow 12 148)

/-- Stored row `149` of family `12`. -/
def resFam12_149 : ℕ :=
  nat_literal_priv% (resFamRow 12 149)

/-- The stored rows of family `12` from the first. -/
def resFamList12 : List ℕ :=
  [resFam12_0, resFam12_1, resFam12_2, resFam12_3, resFam12_4, resFam12_5, resFam12_6, resFam12_7,
    resFam12_8, resFam12_9, resFam12_10, resFam12_11, resFam12_12, resFam12_13, resFam12_14,
    resFam12_15, resFam12_16, resFam12_17, resFam12_18, resFam12_19, resFam12_20, resFam12_21,
    resFam12_22, resFam12_23, resFam12_24, resFam12_25, resFam12_26, resFam12_27, resFam12_28,
    resFam12_29, resFam12_30, resFam12_31, resFam12_32, resFam12_33, resFam12_34, resFam12_35,
    resFam12_36, resFam12_37, resFam12_38, resFam12_39, resFam12_40, resFam12_41, resFam12_42,
    resFam12_43, resFam12_44, resFam12_45, resFam12_46, resFam12_47, resFam12_48, resFam12_49,
    resFam12_50, resFam12_51, resFam12_52, resFam12_53, resFam12_54, resFam12_55, resFam12_56,
    resFam12_57, resFam12_58, resFam12_59, resFam12_60, resFam12_61, resFam12_62, resFam12_63,
    resFam12_64, resFam12_65, resFam12_66, resFam12_67, resFam12_68, resFam12_69, resFam12_70,
    resFam12_71, resFam12_72, resFam12_73, resFam12_74, resFam12_75, resFam12_76, resFam12_77,
    resFam12_78, resFam12_79, resFam12_80, resFam12_81, resFam12_82, resFam12_83, resFam12_84,
    resFam12_85, resFam12_86, resFam12_87, resFam12_88, resFam12_89, resFam12_90, resFam12_91,
    resFam12_92, resFam12_93, resFam12_94, resFam12_95, resFam12_96, resFam12_97, resFam12_98,
    resFam12_99, resFam12_100, resFam12_101, resFam12_102, resFam12_103, resFam12_104,
    resFam12_105, resFam12_106, resFam12_107, resFam12_108, resFam12_109, resFam12_110,
    resFam12_111, resFam12_112, resFam12_113, resFam12_114, resFam12_115, resFam12_116,
    resFam12_117, resFam12_118, resFam12_119, resFam12_120, resFam12_121, resFam12_122,
    resFam12_123, resFam12_124, resFam12_125, resFam12_126, resFam12_127, resFam12_128,
    resFam12_129, resFam12_130, resFam12_131, resFam12_132, resFam12_133, resFam12_134,
    resFam12_135, resFam12_136, resFam12_137, resFam12_138, resFam12_139, resFam12_140,
    resFam12_141, resFam12_142, resFam12_143, resFam12_144, resFam12_145, resFam12_146,
    resFam12_147, resFam12_148, resFam12_149]

/-- The sum of the stored rows of family `12`. -/
def resFamSum12 : ℕ :=
  nat_literal_priv% (listRowSum resFamList12)

end NavierStokes.Nonuniqueness.Determinant
