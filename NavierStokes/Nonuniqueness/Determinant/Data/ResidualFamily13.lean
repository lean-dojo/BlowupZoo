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
# Stored angular rows of the residual kernel, family 13

The 150 packed rows `resFamRow 13 l`, `l < 150`, of family `13` (the profile polar rows), computed
during elaboration, their list from the first and its sum. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `13`. -/
def resFam13_0 : ℕ :=
  nat_literal_priv% (resFamRow 13 0)

/-- Stored row `1` of family `13`. -/
def resFam13_1 : ℕ :=
  nat_literal_priv% (resFamRow 13 1)

/-- Stored row `2` of family `13`. -/
def resFam13_2 : ℕ :=
  nat_literal_priv% (resFamRow 13 2)

/-- Stored row `3` of family `13`. -/
def resFam13_3 : ℕ :=
  nat_literal_priv% (resFamRow 13 3)

/-- Stored row `4` of family `13`. -/
def resFam13_4 : ℕ :=
  nat_literal_priv% (resFamRow 13 4)

/-- Stored row `5` of family `13`. -/
def resFam13_5 : ℕ :=
  nat_literal_priv% (resFamRow 13 5)

/-- Stored row `6` of family `13`. -/
def resFam13_6 : ℕ :=
  nat_literal_priv% (resFamRow 13 6)

/-- Stored row `7` of family `13`. -/
def resFam13_7 : ℕ :=
  nat_literal_priv% (resFamRow 13 7)

/-- Stored row `8` of family `13`. -/
def resFam13_8 : ℕ :=
  nat_literal_priv% (resFamRow 13 8)

/-- Stored row `9` of family `13`. -/
def resFam13_9 : ℕ :=
  nat_literal_priv% (resFamRow 13 9)

/-- Stored row `10` of family `13`. -/
def resFam13_10 : ℕ :=
  nat_literal_priv% (resFamRow 13 10)

/-- Stored row `11` of family `13`. -/
def resFam13_11 : ℕ :=
  nat_literal_priv% (resFamRow 13 11)

/-- Stored row `12` of family `13`. -/
def resFam13_12 : ℕ :=
  nat_literal_priv% (resFamRow 13 12)

/-- Stored row `13` of family `13`. -/
def resFam13_13 : ℕ :=
  nat_literal_priv% (resFamRow 13 13)

/-- Stored row `14` of family `13`. -/
def resFam13_14 : ℕ :=
  nat_literal_priv% (resFamRow 13 14)

/-- Stored row `15` of family `13`. -/
def resFam13_15 : ℕ :=
  nat_literal_priv% (resFamRow 13 15)

/-- Stored row `16` of family `13`. -/
def resFam13_16 : ℕ :=
  nat_literal_priv% (resFamRow 13 16)

/-- Stored row `17` of family `13`. -/
def resFam13_17 : ℕ :=
  nat_literal_priv% (resFamRow 13 17)

/-- Stored row `18` of family `13`. -/
def resFam13_18 : ℕ :=
  nat_literal_priv% (resFamRow 13 18)

/-- Stored row `19` of family `13`. -/
def resFam13_19 : ℕ :=
  nat_literal_priv% (resFamRow 13 19)

/-- Stored row `20` of family `13`. -/
def resFam13_20 : ℕ :=
  nat_literal_priv% (resFamRow 13 20)

/-- Stored row `21` of family `13`. -/
def resFam13_21 : ℕ :=
  nat_literal_priv% (resFamRow 13 21)

/-- Stored row `22` of family `13`. -/
def resFam13_22 : ℕ :=
  nat_literal_priv% (resFamRow 13 22)

/-- Stored row `23` of family `13`. -/
def resFam13_23 : ℕ :=
  nat_literal_priv% (resFamRow 13 23)

/-- Stored row `24` of family `13`. -/
def resFam13_24 : ℕ :=
  nat_literal_priv% (resFamRow 13 24)

/-- Stored row `25` of family `13`. -/
def resFam13_25 : ℕ :=
  nat_literal_priv% (resFamRow 13 25)

/-- Stored row `26` of family `13`. -/
def resFam13_26 : ℕ :=
  nat_literal_priv% (resFamRow 13 26)

/-- Stored row `27` of family `13`. -/
def resFam13_27 : ℕ :=
  nat_literal_priv% (resFamRow 13 27)

/-- Stored row `28` of family `13`. -/
def resFam13_28 : ℕ :=
  nat_literal_priv% (resFamRow 13 28)

/-- Stored row `29` of family `13`. -/
def resFam13_29 : ℕ :=
  nat_literal_priv% (resFamRow 13 29)

/-- Stored row `30` of family `13`. -/
def resFam13_30 : ℕ :=
  nat_literal_priv% (resFamRow 13 30)

/-- Stored row `31` of family `13`. -/
def resFam13_31 : ℕ :=
  nat_literal_priv% (resFamRow 13 31)

/-- Stored row `32` of family `13`. -/
def resFam13_32 : ℕ :=
  nat_literal_priv% (resFamRow 13 32)

/-- Stored row `33` of family `13`. -/
def resFam13_33 : ℕ :=
  nat_literal_priv% (resFamRow 13 33)

/-- Stored row `34` of family `13`. -/
def resFam13_34 : ℕ :=
  nat_literal_priv% (resFamRow 13 34)

/-- Stored row `35` of family `13`. -/
def resFam13_35 : ℕ :=
  nat_literal_priv% (resFamRow 13 35)

/-- Stored row `36` of family `13`. -/
def resFam13_36 : ℕ :=
  nat_literal_priv% (resFamRow 13 36)

/-- Stored row `37` of family `13`. -/
def resFam13_37 : ℕ :=
  nat_literal_priv% (resFamRow 13 37)

/-- Stored row `38` of family `13`. -/
def resFam13_38 : ℕ :=
  nat_literal_priv% (resFamRow 13 38)

/-- Stored row `39` of family `13`. -/
def resFam13_39 : ℕ :=
  nat_literal_priv% (resFamRow 13 39)

/-- Stored row `40` of family `13`. -/
def resFam13_40 : ℕ :=
  nat_literal_priv% (resFamRow 13 40)

/-- Stored row `41` of family `13`. -/
def resFam13_41 : ℕ :=
  nat_literal_priv% (resFamRow 13 41)

/-- Stored row `42` of family `13`. -/
def resFam13_42 : ℕ :=
  nat_literal_priv% (resFamRow 13 42)

/-- Stored row `43` of family `13`. -/
def resFam13_43 : ℕ :=
  nat_literal_priv% (resFamRow 13 43)

/-- Stored row `44` of family `13`. -/
def resFam13_44 : ℕ :=
  nat_literal_priv% (resFamRow 13 44)

/-- Stored row `45` of family `13`. -/
def resFam13_45 : ℕ :=
  nat_literal_priv% (resFamRow 13 45)

/-- Stored row `46` of family `13`. -/
def resFam13_46 : ℕ :=
  nat_literal_priv% (resFamRow 13 46)

/-- Stored row `47` of family `13`. -/
def resFam13_47 : ℕ :=
  nat_literal_priv% (resFamRow 13 47)

/-- Stored row `48` of family `13`. -/
def resFam13_48 : ℕ :=
  nat_literal_priv% (resFamRow 13 48)

/-- Stored row `49` of family `13`. -/
def resFam13_49 : ℕ :=
  nat_literal_priv% (resFamRow 13 49)

/-- Stored row `50` of family `13`. -/
def resFam13_50 : ℕ :=
  nat_literal_priv% (resFamRow 13 50)

/-- Stored row `51` of family `13`. -/
def resFam13_51 : ℕ :=
  nat_literal_priv% (resFamRow 13 51)

/-- Stored row `52` of family `13`. -/
def resFam13_52 : ℕ :=
  nat_literal_priv% (resFamRow 13 52)

/-- Stored row `53` of family `13`. -/
def resFam13_53 : ℕ :=
  nat_literal_priv% (resFamRow 13 53)

/-- Stored row `54` of family `13`. -/
def resFam13_54 : ℕ :=
  nat_literal_priv% (resFamRow 13 54)

/-- Stored row `55` of family `13`. -/
def resFam13_55 : ℕ :=
  nat_literal_priv% (resFamRow 13 55)

/-- Stored row `56` of family `13`. -/
def resFam13_56 : ℕ :=
  nat_literal_priv% (resFamRow 13 56)

/-- Stored row `57` of family `13`. -/
def resFam13_57 : ℕ :=
  nat_literal_priv% (resFamRow 13 57)

/-- Stored row `58` of family `13`. -/
def resFam13_58 : ℕ :=
  nat_literal_priv% (resFamRow 13 58)

/-- Stored row `59` of family `13`. -/
def resFam13_59 : ℕ :=
  nat_literal_priv% (resFamRow 13 59)

/-- Stored row `60` of family `13`. -/
def resFam13_60 : ℕ :=
  nat_literal_priv% (resFamRow 13 60)

/-- Stored row `61` of family `13`. -/
def resFam13_61 : ℕ :=
  nat_literal_priv% (resFamRow 13 61)

/-- Stored row `62` of family `13`. -/
def resFam13_62 : ℕ :=
  nat_literal_priv% (resFamRow 13 62)

/-- Stored row `63` of family `13`. -/
def resFam13_63 : ℕ :=
  nat_literal_priv% (resFamRow 13 63)

/-- Stored row `64` of family `13`. -/
def resFam13_64 : ℕ :=
  nat_literal_priv% (resFamRow 13 64)

/-- Stored row `65` of family `13`. -/
def resFam13_65 : ℕ :=
  nat_literal_priv% (resFamRow 13 65)

/-- Stored row `66` of family `13`. -/
def resFam13_66 : ℕ :=
  nat_literal_priv% (resFamRow 13 66)

/-- Stored row `67` of family `13`. -/
def resFam13_67 : ℕ :=
  nat_literal_priv% (resFamRow 13 67)

/-- Stored row `68` of family `13`. -/
def resFam13_68 : ℕ :=
  nat_literal_priv% (resFamRow 13 68)

/-- Stored row `69` of family `13`. -/
def resFam13_69 : ℕ :=
  nat_literal_priv% (resFamRow 13 69)

/-- Stored row `70` of family `13`. -/
def resFam13_70 : ℕ :=
  nat_literal_priv% (resFamRow 13 70)

/-- Stored row `71` of family `13`. -/
def resFam13_71 : ℕ :=
  nat_literal_priv% (resFamRow 13 71)

/-- Stored row `72` of family `13`. -/
def resFam13_72 : ℕ :=
  nat_literal_priv% (resFamRow 13 72)

/-- Stored row `73` of family `13`. -/
def resFam13_73 : ℕ :=
  nat_literal_priv% (resFamRow 13 73)

/-- Stored row `74` of family `13`. -/
def resFam13_74 : ℕ :=
  nat_literal_priv% (resFamRow 13 74)

/-- Stored row `75` of family `13`. -/
def resFam13_75 : ℕ :=
  nat_literal_priv% (resFamRow 13 75)

/-- Stored row `76` of family `13`. -/
def resFam13_76 : ℕ :=
  nat_literal_priv% (resFamRow 13 76)

/-- Stored row `77` of family `13`. -/
def resFam13_77 : ℕ :=
  nat_literal_priv% (resFamRow 13 77)

/-- Stored row `78` of family `13`. -/
def resFam13_78 : ℕ :=
  nat_literal_priv% (resFamRow 13 78)

/-- Stored row `79` of family `13`. -/
def resFam13_79 : ℕ :=
  nat_literal_priv% (resFamRow 13 79)

/-- Stored row `80` of family `13`. -/
def resFam13_80 : ℕ :=
  nat_literal_priv% (resFamRow 13 80)

/-- Stored row `81` of family `13`. -/
def resFam13_81 : ℕ :=
  nat_literal_priv% (resFamRow 13 81)

/-- Stored row `82` of family `13`. -/
def resFam13_82 : ℕ :=
  nat_literal_priv% (resFamRow 13 82)

/-- Stored row `83` of family `13`. -/
def resFam13_83 : ℕ :=
  nat_literal_priv% (resFamRow 13 83)

/-- Stored row `84` of family `13`. -/
def resFam13_84 : ℕ :=
  nat_literal_priv% (resFamRow 13 84)

/-- Stored row `85` of family `13`. -/
def resFam13_85 : ℕ :=
  nat_literal_priv% (resFamRow 13 85)

/-- Stored row `86` of family `13`. -/
def resFam13_86 : ℕ :=
  nat_literal_priv% (resFamRow 13 86)

/-- Stored row `87` of family `13`. -/
def resFam13_87 : ℕ :=
  nat_literal_priv% (resFamRow 13 87)

/-- Stored row `88` of family `13`. -/
def resFam13_88 : ℕ :=
  nat_literal_priv% (resFamRow 13 88)

/-- Stored row `89` of family `13`. -/
def resFam13_89 : ℕ :=
  nat_literal_priv% (resFamRow 13 89)

/-- Stored row `90` of family `13`. -/
def resFam13_90 : ℕ :=
  nat_literal_priv% (resFamRow 13 90)

/-- Stored row `91` of family `13`. -/
def resFam13_91 : ℕ :=
  nat_literal_priv% (resFamRow 13 91)

/-- Stored row `92` of family `13`. -/
def resFam13_92 : ℕ :=
  nat_literal_priv% (resFamRow 13 92)

/-- Stored row `93` of family `13`. -/
def resFam13_93 : ℕ :=
  nat_literal_priv% (resFamRow 13 93)

/-- Stored row `94` of family `13`. -/
def resFam13_94 : ℕ :=
  nat_literal_priv% (resFamRow 13 94)

/-- Stored row `95` of family `13`. -/
def resFam13_95 : ℕ :=
  nat_literal_priv% (resFamRow 13 95)

/-- Stored row `96` of family `13`. -/
def resFam13_96 : ℕ :=
  nat_literal_priv% (resFamRow 13 96)

/-- Stored row `97` of family `13`. -/
def resFam13_97 : ℕ :=
  nat_literal_priv% (resFamRow 13 97)

/-- Stored row `98` of family `13`. -/
def resFam13_98 : ℕ :=
  nat_literal_priv% (resFamRow 13 98)

/-- Stored row `99` of family `13`. -/
def resFam13_99 : ℕ :=
  nat_literal_priv% (resFamRow 13 99)

/-- Stored row `100` of family `13`. -/
def resFam13_100 : ℕ :=
  nat_literal_priv% (resFamRow 13 100)

/-- Stored row `101` of family `13`. -/
def resFam13_101 : ℕ :=
  nat_literal_priv% (resFamRow 13 101)

/-- Stored row `102` of family `13`. -/
def resFam13_102 : ℕ :=
  nat_literal_priv% (resFamRow 13 102)

/-- Stored row `103` of family `13`. -/
def resFam13_103 : ℕ :=
  nat_literal_priv% (resFamRow 13 103)

/-- Stored row `104` of family `13`. -/
def resFam13_104 : ℕ :=
  nat_literal_priv% (resFamRow 13 104)

/-- Stored row `105` of family `13`. -/
def resFam13_105 : ℕ :=
  nat_literal_priv% (resFamRow 13 105)

/-- Stored row `106` of family `13`. -/
def resFam13_106 : ℕ :=
  nat_literal_priv% (resFamRow 13 106)

/-- Stored row `107` of family `13`. -/
def resFam13_107 : ℕ :=
  nat_literal_priv% (resFamRow 13 107)

/-- Stored row `108` of family `13`. -/
def resFam13_108 : ℕ :=
  nat_literal_priv% (resFamRow 13 108)

/-- Stored row `109` of family `13`. -/
def resFam13_109 : ℕ :=
  nat_literal_priv% (resFamRow 13 109)

/-- Stored row `110` of family `13`. -/
def resFam13_110 : ℕ :=
  nat_literal_priv% (resFamRow 13 110)

/-- Stored row `111` of family `13`. -/
def resFam13_111 : ℕ :=
  nat_literal_priv% (resFamRow 13 111)

/-- Stored row `112` of family `13`. -/
def resFam13_112 : ℕ :=
  nat_literal_priv% (resFamRow 13 112)

/-- Stored row `113` of family `13`. -/
def resFam13_113 : ℕ :=
  nat_literal_priv% (resFamRow 13 113)

/-- Stored row `114` of family `13`. -/
def resFam13_114 : ℕ :=
  nat_literal_priv% (resFamRow 13 114)

/-- Stored row `115` of family `13`. -/
def resFam13_115 : ℕ :=
  nat_literal_priv% (resFamRow 13 115)

/-- Stored row `116` of family `13`. -/
def resFam13_116 : ℕ :=
  nat_literal_priv% (resFamRow 13 116)

/-- Stored row `117` of family `13`. -/
def resFam13_117 : ℕ :=
  nat_literal_priv% (resFamRow 13 117)

/-- Stored row `118` of family `13`. -/
def resFam13_118 : ℕ :=
  nat_literal_priv% (resFamRow 13 118)

/-- Stored row `119` of family `13`. -/
def resFam13_119 : ℕ :=
  nat_literal_priv% (resFamRow 13 119)

/-- Stored row `120` of family `13`. -/
def resFam13_120 : ℕ :=
  nat_literal_priv% (resFamRow 13 120)

/-- Stored row `121` of family `13`. -/
def resFam13_121 : ℕ :=
  nat_literal_priv% (resFamRow 13 121)

/-- Stored row `122` of family `13`. -/
def resFam13_122 : ℕ :=
  nat_literal_priv% (resFamRow 13 122)

/-- Stored row `123` of family `13`. -/
def resFam13_123 : ℕ :=
  nat_literal_priv% (resFamRow 13 123)

/-- Stored row `124` of family `13`. -/
def resFam13_124 : ℕ :=
  nat_literal_priv% (resFamRow 13 124)

/-- Stored row `125` of family `13`. -/
def resFam13_125 : ℕ :=
  nat_literal_priv% (resFamRow 13 125)

/-- Stored row `126` of family `13`. -/
def resFam13_126 : ℕ :=
  nat_literal_priv% (resFamRow 13 126)

/-- Stored row `127` of family `13`. -/
def resFam13_127 : ℕ :=
  nat_literal_priv% (resFamRow 13 127)

/-- Stored row `128` of family `13`. -/
def resFam13_128 : ℕ :=
  nat_literal_priv% (resFamRow 13 128)

/-- Stored row `129` of family `13`. -/
def resFam13_129 : ℕ :=
  nat_literal_priv% (resFamRow 13 129)

/-- Stored row `130` of family `13`. -/
def resFam13_130 : ℕ :=
  nat_literal_priv% (resFamRow 13 130)

/-- Stored row `131` of family `13`. -/
def resFam13_131 : ℕ :=
  nat_literal_priv% (resFamRow 13 131)

/-- Stored row `132` of family `13`. -/
def resFam13_132 : ℕ :=
  nat_literal_priv% (resFamRow 13 132)

/-- Stored row `133` of family `13`. -/
def resFam13_133 : ℕ :=
  nat_literal_priv% (resFamRow 13 133)

/-- Stored row `134` of family `13`. -/
def resFam13_134 : ℕ :=
  nat_literal_priv% (resFamRow 13 134)

/-- Stored row `135` of family `13`. -/
def resFam13_135 : ℕ :=
  nat_literal_priv% (resFamRow 13 135)

/-- Stored row `136` of family `13`. -/
def resFam13_136 : ℕ :=
  nat_literal_priv% (resFamRow 13 136)

/-- Stored row `137` of family `13`. -/
def resFam13_137 : ℕ :=
  nat_literal_priv% (resFamRow 13 137)

/-- Stored row `138` of family `13`. -/
def resFam13_138 : ℕ :=
  nat_literal_priv% (resFamRow 13 138)

/-- Stored row `139` of family `13`. -/
def resFam13_139 : ℕ :=
  nat_literal_priv% (resFamRow 13 139)

/-- Stored row `140` of family `13`. -/
def resFam13_140 : ℕ :=
  nat_literal_priv% (resFamRow 13 140)

/-- Stored row `141` of family `13`. -/
def resFam13_141 : ℕ :=
  nat_literal_priv% (resFamRow 13 141)

/-- Stored row `142` of family `13`. -/
def resFam13_142 : ℕ :=
  nat_literal_priv% (resFamRow 13 142)

/-- Stored row `143` of family `13`. -/
def resFam13_143 : ℕ :=
  nat_literal_priv% (resFamRow 13 143)

/-- Stored row `144` of family `13`. -/
def resFam13_144 : ℕ :=
  nat_literal_priv% (resFamRow 13 144)

/-- Stored row `145` of family `13`. -/
def resFam13_145 : ℕ :=
  nat_literal_priv% (resFamRow 13 145)

/-- Stored row `146` of family `13`. -/
def resFam13_146 : ℕ :=
  nat_literal_priv% (resFamRow 13 146)

/-- Stored row `147` of family `13`. -/
def resFam13_147 : ℕ :=
  nat_literal_priv% (resFamRow 13 147)

/-- Stored row `148` of family `13`. -/
def resFam13_148 : ℕ :=
  nat_literal_priv% (resFamRow 13 148)

/-- Stored row `149` of family `13`. -/
def resFam13_149 : ℕ :=
  nat_literal_priv% (resFamRow 13 149)

/-- The stored rows of family `13` from the first. -/
def resFamList13 : List ℕ :=
  [resFam13_0, resFam13_1, resFam13_2, resFam13_3, resFam13_4, resFam13_5, resFam13_6, resFam13_7,
    resFam13_8, resFam13_9, resFam13_10, resFam13_11, resFam13_12, resFam13_13, resFam13_14,
    resFam13_15, resFam13_16, resFam13_17, resFam13_18, resFam13_19, resFam13_20, resFam13_21,
    resFam13_22, resFam13_23, resFam13_24, resFam13_25, resFam13_26, resFam13_27, resFam13_28,
    resFam13_29, resFam13_30, resFam13_31, resFam13_32, resFam13_33, resFam13_34, resFam13_35,
    resFam13_36, resFam13_37, resFam13_38, resFam13_39, resFam13_40, resFam13_41, resFam13_42,
    resFam13_43, resFam13_44, resFam13_45, resFam13_46, resFam13_47, resFam13_48, resFam13_49,
    resFam13_50, resFam13_51, resFam13_52, resFam13_53, resFam13_54, resFam13_55, resFam13_56,
    resFam13_57, resFam13_58, resFam13_59, resFam13_60, resFam13_61, resFam13_62, resFam13_63,
    resFam13_64, resFam13_65, resFam13_66, resFam13_67, resFam13_68, resFam13_69, resFam13_70,
    resFam13_71, resFam13_72, resFam13_73, resFam13_74, resFam13_75, resFam13_76, resFam13_77,
    resFam13_78, resFam13_79, resFam13_80, resFam13_81, resFam13_82, resFam13_83, resFam13_84,
    resFam13_85, resFam13_86, resFam13_87, resFam13_88, resFam13_89, resFam13_90, resFam13_91,
    resFam13_92, resFam13_93, resFam13_94, resFam13_95, resFam13_96, resFam13_97, resFam13_98,
    resFam13_99, resFam13_100, resFam13_101, resFam13_102, resFam13_103, resFam13_104,
    resFam13_105, resFam13_106, resFam13_107, resFam13_108, resFam13_109, resFam13_110,
    resFam13_111, resFam13_112, resFam13_113, resFam13_114, resFam13_115, resFam13_116,
    resFam13_117, resFam13_118, resFam13_119, resFam13_120, resFam13_121, resFam13_122,
    resFam13_123, resFam13_124, resFam13_125, resFam13_126, resFam13_127, resFam13_128,
    resFam13_129, resFam13_130, resFam13_131, resFam13_132, resFam13_133, resFam13_134,
    resFam13_135, resFam13_136, resFam13_137, resFam13_138, resFam13_139, resFam13_140,
    resFam13_141, resFam13_142, resFam13_143, resFam13_144, resFam13_145, resFam13_146,
    resFam13_147, resFam13_148, resFam13_149]

/-- The sum of the stored rows of family `13`. -/
def resFamSum13 : ℕ :=
  nat_literal_priv% (listRowSum resFamList13)

end NavierStokes.Nonuniqueness.Determinant
