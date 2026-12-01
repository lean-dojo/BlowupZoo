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
# Stored angular rows of the residual kernel, family 11

The 150 packed rows `resFamRow 11 l`, `l < 150`, of family `11` (the profile scalar rows), computed
during elaboration, their list from the first and its sum. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `11`. -/
def resFam11_0 : ℕ :=
  nat_literal_priv% (resFamRow 11 0)

/-- Stored row `1` of family `11`. -/
def resFam11_1 : ℕ :=
  nat_literal_priv% (resFamRow 11 1)

/-- Stored row `2` of family `11`. -/
def resFam11_2 : ℕ :=
  nat_literal_priv% (resFamRow 11 2)

/-- Stored row `3` of family `11`. -/
def resFam11_3 : ℕ :=
  nat_literal_priv% (resFamRow 11 3)

/-- Stored row `4` of family `11`. -/
def resFam11_4 : ℕ :=
  nat_literal_priv% (resFamRow 11 4)

/-- Stored row `5` of family `11`. -/
def resFam11_5 : ℕ :=
  nat_literal_priv% (resFamRow 11 5)

/-- Stored row `6` of family `11`. -/
def resFam11_6 : ℕ :=
  nat_literal_priv% (resFamRow 11 6)

/-- Stored row `7` of family `11`. -/
def resFam11_7 : ℕ :=
  nat_literal_priv% (resFamRow 11 7)

/-- Stored row `8` of family `11`. -/
def resFam11_8 : ℕ :=
  nat_literal_priv% (resFamRow 11 8)

/-- Stored row `9` of family `11`. -/
def resFam11_9 : ℕ :=
  nat_literal_priv% (resFamRow 11 9)

/-- Stored row `10` of family `11`. -/
def resFam11_10 : ℕ :=
  nat_literal_priv% (resFamRow 11 10)

/-- Stored row `11` of family `11`. -/
def resFam11_11 : ℕ :=
  nat_literal_priv% (resFamRow 11 11)

/-- Stored row `12` of family `11`. -/
def resFam11_12 : ℕ :=
  nat_literal_priv% (resFamRow 11 12)

/-- Stored row `13` of family `11`. -/
def resFam11_13 : ℕ :=
  nat_literal_priv% (resFamRow 11 13)

/-- Stored row `14` of family `11`. -/
def resFam11_14 : ℕ :=
  nat_literal_priv% (resFamRow 11 14)

/-- Stored row `15` of family `11`. -/
def resFam11_15 : ℕ :=
  nat_literal_priv% (resFamRow 11 15)

/-- Stored row `16` of family `11`. -/
def resFam11_16 : ℕ :=
  nat_literal_priv% (resFamRow 11 16)

/-- Stored row `17` of family `11`. -/
def resFam11_17 : ℕ :=
  nat_literal_priv% (resFamRow 11 17)

/-- Stored row `18` of family `11`. -/
def resFam11_18 : ℕ :=
  nat_literal_priv% (resFamRow 11 18)

/-- Stored row `19` of family `11`. -/
def resFam11_19 : ℕ :=
  nat_literal_priv% (resFamRow 11 19)

/-- Stored row `20` of family `11`. -/
def resFam11_20 : ℕ :=
  nat_literal_priv% (resFamRow 11 20)

/-- Stored row `21` of family `11`. -/
def resFam11_21 : ℕ :=
  nat_literal_priv% (resFamRow 11 21)

/-- Stored row `22` of family `11`. -/
def resFam11_22 : ℕ :=
  nat_literal_priv% (resFamRow 11 22)

/-- Stored row `23` of family `11`. -/
def resFam11_23 : ℕ :=
  nat_literal_priv% (resFamRow 11 23)

/-- Stored row `24` of family `11`. -/
def resFam11_24 : ℕ :=
  nat_literal_priv% (resFamRow 11 24)

/-- Stored row `25` of family `11`. -/
def resFam11_25 : ℕ :=
  nat_literal_priv% (resFamRow 11 25)

/-- Stored row `26` of family `11`. -/
def resFam11_26 : ℕ :=
  nat_literal_priv% (resFamRow 11 26)

/-- Stored row `27` of family `11`. -/
def resFam11_27 : ℕ :=
  nat_literal_priv% (resFamRow 11 27)

/-- Stored row `28` of family `11`. -/
def resFam11_28 : ℕ :=
  nat_literal_priv% (resFamRow 11 28)

/-- Stored row `29` of family `11`. -/
def resFam11_29 : ℕ :=
  nat_literal_priv% (resFamRow 11 29)

/-- Stored row `30` of family `11`. -/
def resFam11_30 : ℕ :=
  nat_literal_priv% (resFamRow 11 30)

/-- Stored row `31` of family `11`. -/
def resFam11_31 : ℕ :=
  nat_literal_priv% (resFamRow 11 31)

/-- Stored row `32` of family `11`. -/
def resFam11_32 : ℕ :=
  nat_literal_priv% (resFamRow 11 32)

/-- Stored row `33` of family `11`. -/
def resFam11_33 : ℕ :=
  nat_literal_priv% (resFamRow 11 33)

/-- Stored row `34` of family `11`. -/
def resFam11_34 : ℕ :=
  nat_literal_priv% (resFamRow 11 34)

/-- Stored row `35` of family `11`. -/
def resFam11_35 : ℕ :=
  nat_literal_priv% (resFamRow 11 35)

/-- Stored row `36` of family `11`. -/
def resFam11_36 : ℕ :=
  nat_literal_priv% (resFamRow 11 36)

/-- Stored row `37` of family `11`. -/
def resFam11_37 : ℕ :=
  nat_literal_priv% (resFamRow 11 37)

/-- Stored row `38` of family `11`. -/
def resFam11_38 : ℕ :=
  nat_literal_priv% (resFamRow 11 38)

/-- Stored row `39` of family `11`. -/
def resFam11_39 : ℕ :=
  nat_literal_priv% (resFamRow 11 39)

/-- Stored row `40` of family `11`. -/
def resFam11_40 : ℕ :=
  nat_literal_priv% (resFamRow 11 40)

/-- Stored row `41` of family `11`. -/
def resFam11_41 : ℕ :=
  nat_literal_priv% (resFamRow 11 41)

/-- Stored row `42` of family `11`. -/
def resFam11_42 : ℕ :=
  nat_literal_priv% (resFamRow 11 42)

/-- Stored row `43` of family `11`. -/
def resFam11_43 : ℕ :=
  nat_literal_priv% (resFamRow 11 43)

/-- Stored row `44` of family `11`. -/
def resFam11_44 : ℕ :=
  nat_literal_priv% (resFamRow 11 44)

/-- Stored row `45` of family `11`. -/
def resFam11_45 : ℕ :=
  nat_literal_priv% (resFamRow 11 45)

/-- Stored row `46` of family `11`. -/
def resFam11_46 : ℕ :=
  nat_literal_priv% (resFamRow 11 46)

/-- Stored row `47` of family `11`. -/
def resFam11_47 : ℕ :=
  nat_literal_priv% (resFamRow 11 47)

/-- Stored row `48` of family `11`. -/
def resFam11_48 : ℕ :=
  nat_literal_priv% (resFamRow 11 48)

/-- Stored row `49` of family `11`. -/
def resFam11_49 : ℕ :=
  nat_literal_priv% (resFamRow 11 49)

/-- Stored row `50` of family `11`. -/
def resFam11_50 : ℕ :=
  nat_literal_priv% (resFamRow 11 50)

/-- Stored row `51` of family `11`. -/
def resFam11_51 : ℕ :=
  nat_literal_priv% (resFamRow 11 51)

/-- Stored row `52` of family `11`. -/
def resFam11_52 : ℕ :=
  nat_literal_priv% (resFamRow 11 52)

/-- Stored row `53` of family `11`. -/
def resFam11_53 : ℕ :=
  nat_literal_priv% (resFamRow 11 53)

/-- Stored row `54` of family `11`. -/
def resFam11_54 : ℕ :=
  nat_literal_priv% (resFamRow 11 54)

/-- Stored row `55` of family `11`. -/
def resFam11_55 : ℕ :=
  nat_literal_priv% (resFamRow 11 55)

/-- Stored row `56` of family `11`. -/
def resFam11_56 : ℕ :=
  nat_literal_priv% (resFamRow 11 56)

/-- Stored row `57` of family `11`. -/
def resFam11_57 : ℕ :=
  nat_literal_priv% (resFamRow 11 57)

/-- Stored row `58` of family `11`. -/
def resFam11_58 : ℕ :=
  nat_literal_priv% (resFamRow 11 58)

/-- Stored row `59` of family `11`. -/
def resFam11_59 : ℕ :=
  nat_literal_priv% (resFamRow 11 59)

/-- Stored row `60` of family `11`. -/
def resFam11_60 : ℕ :=
  nat_literal_priv% (resFamRow 11 60)

/-- Stored row `61` of family `11`. -/
def resFam11_61 : ℕ :=
  nat_literal_priv% (resFamRow 11 61)

/-- Stored row `62` of family `11`. -/
def resFam11_62 : ℕ :=
  nat_literal_priv% (resFamRow 11 62)

/-- Stored row `63` of family `11`. -/
def resFam11_63 : ℕ :=
  nat_literal_priv% (resFamRow 11 63)

/-- Stored row `64` of family `11`. -/
def resFam11_64 : ℕ :=
  nat_literal_priv% (resFamRow 11 64)

/-- Stored row `65` of family `11`. -/
def resFam11_65 : ℕ :=
  nat_literal_priv% (resFamRow 11 65)

/-- Stored row `66` of family `11`. -/
def resFam11_66 : ℕ :=
  nat_literal_priv% (resFamRow 11 66)

/-- Stored row `67` of family `11`. -/
def resFam11_67 : ℕ :=
  nat_literal_priv% (resFamRow 11 67)

/-- Stored row `68` of family `11`. -/
def resFam11_68 : ℕ :=
  nat_literal_priv% (resFamRow 11 68)

/-- Stored row `69` of family `11`. -/
def resFam11_69 : ℕ :=
  nat_literal_priv% (resFamRow 11 69)

/-- Stored row `70` of family `11`. -/
def resFam11_70 : ℕ :=
  nat_literal_priv% (resFamRow 11 70)

/-- Stored row `71` of family `11`. -/
def resFam11_71 : ℕ :=
  nat_literal_priv% (resFamRow 11 71)

/-- Stored row `72` of family `11`. -/
def resFam11_72 : ℕ :=
  nat_literal_priv% (resFamRow 11 72)

/-- Stored row `73` of family `11`. -/
def resFam11_73 : ℕ :=
  nat_literal_priv% (resFamRow 11 73)

/-- Stored row `74` of family `11`. -/
def resFam11_74 : ℕ :=
  nat_literal_priv% (resFamRow 11 74)

/-- Stored row `75` of family `11`. -/
def resFam11_75 : ℕ :=
  nat_literal_priv% (resFamRow 11 75)

/-- Stored row `76` of family `11`. -/
def resFam11_76 : ℕ :=
  nat_literal_priv% (resFamRow 11 76)

/-- Stored row `77` of family `11`. -/
def resFam11_77 : ℕ :=
  nat_literal_priv% (resFamRow 11 77)

/-- Stored row `78` of family `11`. -/
def resFam11_78 : ℕ :=
  nat_literal_priv% (resFamRow 11 78)

/-- Stored row `79` of family `11`. -/
def resFam11_79 : ℕ :=
  nat_literal_priv% (resFamRow 11 79)

/-- Stored row `80` of family `11`. -/
def resFam11_80 : ℕ :=
  nat_literal_priv% (resFamRow 11 80)

/-- Stored row `81` of family `11`. -/
def resFam11_81 : ℕ :=
  nat_literal_priv% (resFamRow 11 81)

/-- Stored row `82` of family `11`. -/
def resFam11_82 : ℕ :=
  nat_literal_priv% (resFamRow 11 82)

/-- Stored row `83` of family `11`. -/
def resFam11_83 : ℕ :=
  nat_literal_priv% (resFamRow 11 83)

/-- Stored row `84` of family `11`. -/
def resFam11_84 : ℕ :=
  nat_literal_priv% (resFamRow 11 84)

/-- Stored row `85` of family `11`. -/
def resFam11_85 : ℕ :=
  nat_literal_priv% (resFamRow 11 85)

/-- Stored row `86` of family `11`. -/
def resFam11_86 : ℕ :=
  nat_literal_priv% (resFamRow 11 86)

/-- Stored row `87` of family `11`. -/
def resFam11_87 : ℕ :=
  nat_literal_priv% (resFamRow 11 87)

/-- Stored row `88` of family `11`. -/
def resFam11_88 : ℕ :=
  nat_literal_priv% (resFamRow 11 88)

/-- Stored row `89` of family `11`. -/
def resFam11_89 : ℕ :=
  nat_literal_priv% (resFamRow 11 89)

/-- Stored row `90` of family `11`. -/
def resFam11_90 : ℕ :=
  nat_literal_priv% (resFamRow 11 90)

/-- Stored row `91` of family `11`. -/
def resFam11_91 : ℕ :=
  nat_literal_priv% (resFamRow 11 91)

/-- Stored row `92` of family `11`. -/
def resFam11_92 : ℕ :=
  nat_literal_priv% (resFamRow 11 92)

/-- Stored row `93` of family `11`. -/
def resFam11_93 : ℕ :=
  nat_literal_priv% (resFamRow 11 93)

/-- Stored row `94` of family `11`. -/
def resFam11_94 : ℕ :=
  nat_literal_priv% (resFamRow 11 94)

/-- Stored row `95` of family `11`. -/
def resFam11_95 : ℕ :=
  nat_literal_priv% (resFamRow 11 95)

/-- Stored row `96` of family `11`. -/
def resFam11_96 : ℕ :=
  nat_literal_priv% (resFamRow 11 96)

/-- Stored row `97` of family `11`. -/
def resFam11_97 : ℕ :=
  nat_literal_priv% (resFamRow 11 97)

/-- Stored row `98` of family `11`. -/
def resFam11_98 : ℕ :=
  nat_literal_priv% (resFamRow 11 98)

/-- Stored row `99` of family `11`. -/
def resFam11_99 : ℕ :=
  nat_literal_priv% (resFamRow 11 99)

/-- Stored row `100` of family `11`. -/
def resFam11_100 : ℕ :=
  nat_literal_priv% (resFamRow 11 100)

/-- Stored row `101` of family `11`. -/
def resFam11_101 : ℕ :=
  nat_literal_priv% (resFamRow 11 101)

/-- Stored row `102` of family `11`. -/
def resFam11_102 : ℕ :=
  nat_literal_priv% (resFamRow 11 102)

/-- Stored row `103` of family `11`. -/
def resFam11_103 : ℕ :=
  nat_literal_priv% (resFamRow 11 103)

/-- Stored row `104` of family `11`. -/
def resFam11_104 : ℕ :=
  nat_literal_priv% (resFamRow 11 104)

/-- Stored row `105` of family `11`. -/
def resFam11_105 : ℕ :=
  nat_literal_priv% (resFamRow 11 105)

/-- Stored row `106` of family `11`. -/
def resFam11_106 : ℕ :=
  nat_literal_priv% (resFamRow 11 106)

/-- Stored row `107` of family `11`. -/
def resFam11_107 : ℕ :=
  nat_literal_priv% (resFamRow 11 107)

/-- Stored row `108` of family `11`. -/
def resFam11_108 : ℕ :=
  nat_literal_priv% (resFamRow 11 108)

/-- Stored row `109` of family `11`. -/
def resFam11_109 : ℕ :=
  nat_literal_priv% (resFamRow 11 109)

/-- Stored row `110` of family `11`. -/
def resFam11_110 : ℕ :=
  nat_literal_priv% (resFamRow 11 110)

/-- Stored row `111` of family `11`. -/
def resFam11_111 : ℕ :=
  nat_literal_priv% (resFamRow 11 111)

/-- Stored row `112` of family `11`. -/
def resFam11_112 : ℕ :=
  nat_literal_priv% (resFamRow 11 112)

/-- Stored row `113` of family `11`. -/
def resFam11_113 : ℕ :=
  nat_literal_priv% (resFamRow 11 113)

/-- Stored row `114` of family `11`. -/
def resFam11_114 : ℕ :=
  nat_literal_priv% (resFamRow 11 114)

/-- Stored row `115` of family `11`. -/
def resFam11_115 : ℕ :=
  nat_literal_priv% (resFamRow 11 115)

/-- Stored row `116` of family `11`. -/
def resFam11_116 : ℕ :=
  nat_literal_priv% (resFamRow 11 116)

/-- Stored row `117` of family `11`. -/
def resFam11_117 : ℕ :=
  nat_literal_priv% (resFamRow 11 117)

/-- Stored row `118` of family `11`. -/
def resFam11_118 : ℕ :=
  nat_literal_priv% (resFamRow 11 118)

/-- Stored row `119` of family `11`. -/
def resFam11_119 : ℕ :=
  nat_literal_priv% (resFamRow 11 119)

/-- Stored row `120` of family `11`. -/
def resFam11_120 : ℕ :=
  nat_literal_priv% (resFamRow 11 120)

/-- Stored row `121` of family `11`. -/
def resFam11_121 : ℕ :=
  nat_literal_priv% (resFamRow 11 121)

/-- Stored row `122` of family `11`. -/
def resFam11_122 : ℕ :=
  nat_literal_priv% (resFamRow 11 122)

/-- Stored row `123` of family `11`. -/
def resFam11_123 : ℕ :=
  nat_literal_priv% (resFamRow 11 123)

/-- Stored row `124` of family `11`. -/
def resFam11_124 : ℕ :=
  nat_literal_priv% (resFamRow 11 124)

/-- Stored row `125` of family `11`. -/
def resFam11_125 : ℕ :=
  nat_literal_priv% (resFamRow 11 125)

/-- Stored row `126` of family `11`. -/
def resFam11_126 : ℕ :=
  nat_literal_priv% (resFamRow 11 126)

/-- Stored row `127` of family `11`. -/
def resFam11_127 : ℕ :=
  nat_literal_priv% (resFamRow 11 127)

/-- Stored row `128` of family `11`. -/
def resFam11_128 : ℕ :=
  nat_literal_priv% (resFamRow 11 128)

/-- Stored row `129` of family `11`. -/
def resFam11_129 : ℕ :=
  nat_literal_priv% (resFamRow 11 129)

/-- Stored row `130` of family `11`. -/
def resFam11_130 : ℕ :=
  nat_literal_priv% (resFamRow 11 130)

/-- Stored row `131` of family `11`. -/
def resFam11_131 : ℕ :=
  nat_literal_priv% (resFamRow 11 131)

/-- Stored row `132` of family `11`. -/
def resFam11_132 : ℕ :=
  nat_literal_priv% (resFamRow 11 132)

/-- Stored row `133` of family `11`. -/
def resFam11_133 : ℕ :=
  nat_literal_priv% (resFamRow 11 133)

/-- Stored row `134` of family `11`. -/
def resFam11_134 : ℕ :=
  nat_literal_priv% (resFamRow 11 134)

/-- Stored row `135` of family `11`. -/
def resFam11_135 : ℕ :=
  nat_literal_priv% (resFamRow 11 135)

/-- Stored row `136` of family `11`. -/
def resFam11_136 : ℕ :=
  nat_literal_priv% (resFamRow 11 136)

/-- Stored row `137` of family `11`. -/
def resFam11_137 : ℕ :=
  nat_literal_priv% (resFamRow 11 137)

/-- Stored row `138` of family `11`. -/
def resFam11_138 : ℕ :=
  nat_literal_priv% (resFamRow 11 138)

/-- Stored row `139` of family `11`. -/
def resFam11_139 : ℕ :=
  nat_literal_priv% (resFamRow 11 139)

/-- Stored row `140` of family `11`. -/
def resFam11_140 : ℕ :=
  nat_literal_priv% (resFamRow 11 140)

/-- Stored row `141` of family `11`. -/
def resFam11_141 : ℕ :=
  nat_literal_priv% (resFamRow 11 141)

/-- Stored row `142` of family `11`. -/
def resFam11_142 : ℕ :=
  nat_literal_priv% (resFamRow 11 142)

/-- Stored row `143` of family `11`. -/
def resFam11_143 : ℕ :=
  nat_literal_priv% (resFamRow 11 143)

/-- Stored row `144` of family `11`. -/
def resFam11_144 : ℕ :=
  nat_literal_priv% (resFamRow 11 144)

/-- Stored row `145` of family `11`. -/
def resFam11_145 : ℕ :=
  nat_literal_priv% (resFamRow 11 145)

/-- Stored row `146` of family `11`. -/
def resFam11_146 : ℕ :=
  nat_literal_priv% (resFamRow 11 146)

/-- Stored row `147` of family `11`. -/
def resFam11_147 : ℕ :=
  nat_literal_priv% (resFamRow 11 147)

/-- Stored row `148` of family `11`. -/
def resFam11_148 : ℕ :=
  nat_literal_priv% (resFamRow 11 148)

/-- Stored row `149` of family `11`. -/
def resFam11_149 : ℕ :=
  nat_literal_priv% (resFamRow 11 149)

/-- The stored rows of family `11` from the first. -/
def resFamList11 : List ℕ :=
  [resFam11_0, resFam11_1, resFam11_2, resFam11_3, resFam11_4, resFam11_5, resFam11_6, resFam11_7,
    resFam11_8, resFam11_9, resFam11_10, resFam11_11, resFam11_12, resFam11_13, resFam11_14,
    resFam11_15, resFam11_16, resFam11_17, resFam11_18, resFam11_19, resFam11_20, resFam11_21,
    resFam11_22, resFam11_23, resFam11_24, resFam11_25, resFam11_26, resFam11_27, resFam11_28,
    resFam11_29, resFam11_30, resFam11_31, resFam11_32, resFam11_33, resFam11_34, resFam11_35,
    resFam11_36, resFam11_37, resFam11_38, resFam11_39, resFam11_40, resFam11_41, resFam11_42,
    resFam11_43, resFam11_44, resFam11_45, resFam11_46, resFam11_47, resFam11_48, resFam11_49,
    resFam11_50, resFam11_51, resFam11_52, resFam11_53, resFam11_54, resFam11_55, resFam11_56,
    resFam11_57, resFam11_58, resFam11_59, resFam11_60, resFam11_61, resFam11_62, resFam11_63,
    resFam11_64, resFam11_65, resFam11_66, resFam11_67, resFam11_68, resFam11_69, resFam11_70,
    resFam11_71, resFam11_72, resFam11_73, resFam11_74, resFam11_75, resFam11_76, resFam11_77,
    resFam11_78, resFam11_79, resFam11_80, resFam11_81, resFam11_82, resFam11_83, resFam11_84,
    resFam11_85, resFam11_86, resFam11_87, resFam11_88, resFam11_89, resFam11_90, resFam11_91,
    resFam11_92, resFam11_93, resFam11_94, resFam11_95, resFam11_96, resFam11_97, resFam11_98,
    resFam11_99, resFam11_100, resFam11_101, resFam11_102, resFam11_103, resFam11_104,
    resFam11_105, resFam11_106, resFam11_107, resFam11_108, resFam11_109, resFam11_110,
    resFam11_111, resFam11_112, resFam11_113, resFam11_114, resFam11_115, resFam11_116,
    resFam11_117, resFam11_118, resFam11_119, resFam11_120, resFam11_121, resFam11_122,
    resFam11_123, resFam11_124, resFam11_125, resFam11_126, resFam11_127, resFam11_128,
    resFam11_129, resFam11_130, resFam11_131, resFam11_132, resFam11_133, resFam11_134,
    resFam11_135, resFam11_136, resFam11_137, resFam11_138, resFam11_139, resFam11_140,
    resFam11_141, resFam11_142, resFam11_143, resFam11_144, resFam11_145, resFam11_146,
    resFam11_147, resFam11_148, resFam11_149]

/-- The sum of the stored rows of family `11`. -/
def resFamSum11 : ℕ :=
  nat_literal_priv% (listRowSum resFamList11)

end NavierStokes.Nonuniqueness.Determinant
