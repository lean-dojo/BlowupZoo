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
# Stored angular rows of the residual kernel, family 15

The 150 packed rows `resFamRow 15 l`, `l < 150`, of family `15` (the profile swirl rows), computed
during elaboration, their list from the first and its sum. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `15`. -/
def resFam15_0 : ℕ :=
  nat_literal_priv% (resFamRow 15 0)

/-- Stored row `1` of family `15`. -/
def resFam15_1 : ℕ :=
  nat_literal_priv% (resFamRow 15 1)

/-- Stored row `2` of family `15`. -/
def resFam15_2 : ℕ :=
  nat_literal_priv% (resFamRow 15 2)

/-- Stored row `3` of family `15`. -/
def resFam15_3 : ℕ :=
  nat_literal_priv% (resFamRow 15 3)

/-- Stored row `4` of family `15`. -/
def resFam15_4 : ℕ :=
  nat_literal_priv% (resFamRow 15 4)

/-- Stored row `5` of family `15`. -/
def resFam15_5 : ℕ :=
  nat_literal_priv% (resFamRow 15 5)

/-- Stored row `6` of family `15`. -/
def resFam15_6 : ℕ :=
  nat_literal_priv% (resFamRow 15 6)

/-- Stored row `7` of family `15`. -/
def resFam15_7 : ℕ :=
  nat_literal_priv% (resFamRow 15 7)

/-- Stored row `8` of family `15`. -/
def resFam15_8 : ℕ :=
  nat_literal_priv% (resFamRow 15 8)

/-- Stored row `9` of family `15`. -/
def resFam15_9 : ℕ :=
  nat_literal_priv% (resFamRow 15 9)

/-- Stored row `10` of family `15`. -/
def resFam15_10 : ℕ :=
  nat_literal_priv% (resFamRow 15 10)

/-- Stored row `11` of family `15`. -/
def resFam15_11 : ℕ :=
  nat_literal_priv% (resFamRow 15 11)

/-- Stored row `12` of family `15`. -/
def resFam15_12 : ℕ :=
  nat_literal_priv% (resFamRow 15 12)

/-- Stored row `13` of family `15`. -/
def resFam15_13 : ℕ :=
  nat_literal_priv% (resFamRow 15 13)

/-- Stored row `14` of family `15`. -/
def resFam15_14 : ℕ :=
  nat_literal_priv% (resFamRow 15 14)

/-- Stored row `15` of family `15`. -/
def resFam15_15 : ℕ :=
  nat_literal_priv% (resFamRow 15 15)

/-- Stored row `16` of family `15`. -/
def resFam15_16 : ℕ :=
  nat_literal_priv% (resFamRow 15 16)

/-- Stored row `17` of family `15`. -/
def resFam15_17 : ℕ :=
  nat_literal_priv% (resFamRow 15 17)

/-- Stored row `18` of family `15`. -/
def resFam15_18 : ℕ :=
  nat_literal_priv% (resFamRow 15 18)

/-- Stored row `19` of family `15`. -/
def resFam15_19 : ℕ :=
  nat_literal_priv% (resFamRow 15 19)

/-- Stored row `20` of family `15`. -/
def resFam15_20 : ℕ :=
  nat_literal_priv% (resFamRow 15 20)

/-- Stored row `21` of family `15`. -/
def resFam15_21 : ℕ :=
  nat_literal_priv% (resFamRow 15 21)

/-- Stored row `22` of family `15`. -/
def resFam15_22 : ℕ :=
  nat_literal_priv% (resFamRow 15 22)

/-- Stored row `23` of family `15`. -/
def resFam15_23 : ℕ :=
  nat_literal_priv% (resFamRow 15 23)

/-- Stored row `24` of family `15`. -/
def resFam15_24 : ℕ :=
  nat_literal_priv% (resFamRow 15 24)

/-- Stored row `25` of family `15`. -/
def resFam15_25 : ℕ :=
  nat_literal_priv% (resFamRow 15 25)

/-- Stored row `26` of family `15`. -/
def resFam15_26 : ℕ :=
  nat_literal_priv% (resFamRow 15 26)

/-- Stored row `27` of family `15`. -/
def resFam15_27 : ℕ :=
  nat_literal_priv% (resFamRow 15 27)

/-- Stored row `28` of family `15`. -/
def resFam15_28 : ℕ :=
  nat_literal_priv% (resFamRow 15 28)

/-- Stored row `29` of family `15`. -/
def resFam15_29 : ℕ :=
  nat_literal_priv% (resFamRow 15 29)

/-- Stored row `30` of family `15`. -/
def resFam15_30 : ℕ :=
  nat_literal_priv% (resFamRow 15 30)

/-- Stored row `31` of family `15`. -/
def resFam15_31 : ℕ :=
  nat_literal_priv% (resFamRow 15 31)

/-- Stored row `32` of family `15`. -/
def resFam15_32 : ℕ :=
  nat_literal_priv% (resFamRow 15 32)

/-- Stored row `33` of family `15`. -/
def resFam15_33 : ℕ :=
  nat_literal_priv% (resFamRow 15 33)

/-- Stored row `34` of family `15`. -/
def resFam15_34 : ℕ :=
  nat_literal_priv% (resFamRow 15 34)

/-- Stored row `35` of family `15`. -/
def resFam15_35 : ℕ :=
  nat_literal_priv% (resFamRow 15 35)

/-- Stored row `36` of family `15`. -/
def resFam15_36 : ℕ :=
  nat_literal_priv% (resFamRow 15 36)

/-- Stored row `37` of family `15`. -/
def resFam15_37 : ℕ :=
  nat_literal_priv% (resFamRow 15 37)

/-- Stored row `38` of family `15`. -/
def resFam15_38 : ℕ :=
  nat_literal_priv% (resFamRow 15 38)

/-- Stored row `39` of family `15`. -/
def resFam15_39 : ℕ :=
  nat_literal_priv% (resFamRow 15 39)

/-- Stored row `40` of family `15`. -/
def resFam15_40 : ℕ :=
  nat_literal_priv% (resFamRow 15 40)

/-- Stored row `41` of family `15`. -/
def resFam15_41 : ℕ :=
  nat_literal_priv% (resFamRow 15 41)

/-- Stored row `42` of family `15`. -/
def resFam15_42 : ℕ :=
  nat_literal_priv% (resFamRow 15 42)

/-- Stored row `43` of family `15`. -/
def resFam15_43 : ℕ :=
  nat_literal_priv% (resFamRow 15 43)

/-- Stored row `44` of family `15`. -/
def resFam15_44 : ℕ :=
  nat_literal_priv% (resFamRow 15 44)

/-- Stored row `45` of family `15`. -/
def resFam15_45 : ℕ :=
  nat_literal_priv% (resFamRow 15 45)

/-- Stored row `46` of family `15`. -/
def resFam15_46 : ℕ :=
  nat_literal_priv% (resFamRow 15 46)

/-- Stored row `47` of family `15`. -/
def resFam15_47 : ℕ :=
  nat_literal_priv% (resFamRow 15 47)

/-- Stored row `48` of family `15`. -/
def resFam15_48 : ℕ :=
  nat_literal_priv% (resFamRow 15 48)

/-- Stored row `49` of family `15`. -/
def resFam15_49 : ℕ :=
  nat_literal_priv% (resFamRow 15 49)

/-- Stored row `50` of family `15`. -/
def resFam15_50 : ℕ :=
  nat_literal_priv% (resFamRow 15 50)

/-- Stored row `51` of family `15`. -/
def resFam15_51 : ℕ :=
  nat_literal_priv% (resFamRow 15 51)

/-- Stored row `52` of family `15`. -/
def resFam15_52 : ℕ :=
  nat_literal_priv% (resFamRow 15 52)

/-- Stored row `53` of family `15`. -/
def resFam15_53 : ℕ :=
  nat_literal_priv% (resFamRow 15 53)

/-- Stored row `54` of family `15`. -/
def resFam15_54 : ℕ :=
  nat_literal_priv% (resFamRow 15 54)

/-- Stored row `55` of family `15`. -/
def resFam15_55 : ℕ :=
  nat_literal_priv% (resFamRow 15 55)

/-- Stored row `56` of family `15`. -/
def resFam15_56 : ℕ :=
  nat_literal_priv% (resFamRow 15 56)

/-- Stored row `57` of family `15`. -/
def resFam15_57 : ℕ :=
  nat_literal_priv% (resFamRow 15 57)

/-- Stored row `58` of family `15`. -/
def resFam15_58 : ℕ :=
  nat_literal_priv% (resFamRow 15 58)

/-- Stored row `59` of family `15`. -/
def resFam15_59 : ℕ :=
  nat_literal_priv% (resFamRow 15 59)

/-- Stored row `60` of family `15`. -/
def resFam15_60 : ℕ :=
  nat_literal_priv% (resFamRow 15 60)

/-- Stored row `61` of family `15`. -/
def resFam15_61 : ℕ :=
  nat_literal_priv% (resFamRow 15 61)

/-- Stored row `62` of family `15`. -/
def resFam15_62 : ℕ :=
  nat_literal_priv% (resFamRow 15 62)

/-- Stored row `63` of family `15`. -/
def resFam15_63 : ℕ :=
  nat_literal_priv% (resFamRow 15 63)

/-- Stored row `64` of family `15`. -/
def resFam15_64 : ℕ :=
  nat_literal_priv% (resFamRow 15 64)

/-- Stored row `65` of family `15`. -/
def resFam15_65 : ℕ :=
  nat_literal_priv% (resFamRow 15 65)

/-- Stored row `66` of family `15`. -/
def resFam15_66 : ℕ :=
  nat_literal_priv% (resFamRow 15 66)

/-- Stored row `67` of family `15`. -/
def resFam15_67 : ℕ :=
  nat_literal_priv% (resFamRow 15 67)

/-- Stored row `68` of family `15`. -/
def resFam15_68 : ℕ :=
  nat_literal_priv% (resFamRow 15 68)

/-- Stored row `69` of family `15`. -/
def resFam15_69 : ℕ :=
  nat_literal_priv% (resFamRow 15 69)

/-- Stored row `70` of family `15`. -/
def resFam15_70 : ℕ :=
  nat_literal_priv% (resFamRow 15 70)

/-- Stored row `71` of family `15`. -/
def resFam15_71 : ℕ :=
  nat_literal_priv% (resFamRow 15 71)

/-- Stored row `72` of family `15`. -/
def resFam15_72 : ℕ :=
  nat_literal_priv% (resFamRow 15 72)

/-- Stored row `73` of family `15`. -/
def resFam15_73 : ℕ :=
  nat_literal_priv% (resFamRow 15 73)

/-- Stored row `74` of family `15`. -/
def resFam15_74 : ℕ :=
  nat_literal_priv% (resFamRow 15 74)

/-- Stored row `75` of family `15`. -/
def resFam15_75 : ℕ :=
  nat_literal_priv% (resFamRow 15 75)

/-- Stored row `76` of family `15`. -/
def resFam15_76 : ℕ :=
  nat_literal_priv% (resFamRow 15 76)

/-- Stored row `77` of family `15`. -/
def resFam15_77 : ℕ :=
  nat_literal_priv% (resFamRow 15 77)

/-- Stored row `78` of family `15`. -/
def resFam15_78 : ℕ :=
  nat_literal_priv% (resFamRow 15 78)

/-- Stored row `79` of family `15`. -/
def resFam15_79 : ℕ :=
  nat_literal_priv% (resFamRow 15 79)

/-- Stored row `80` of family `15`. -/
def resFam15_80 : ℕ :=
  nat_literal_priv% (resFamRow 15 80)

/-- Stored row `81` of family `15`. -/
def resFam15_81 : ℕ :=
  nat_literal_priv% (resFamRow 15 81)

/-- Stored row `82` of family `15`. -/
def resFam15_82 : ℕ :=
  nat_literal_priv% (resFamRow 15 82)

/-- Stored row `83` of family `15`. -/
def resFam15_83 : ℕ :=
  nat_literal_priv% (resFamRow 15 83)

/-- Stored row `84` of family `15`. -/
def resFam15_84 : ℕ :=
  nat_literal_priv% (resFamRow 15 84)

/-- Stored row `85` of family `15`. -/
def resFam15_85 : ℕ :=
  nat_literal_priv% (resFamRow 15 85)

/-- Stored row `86` of family `15`. -/
def resFam15_86 : ℕ :=
  nat_literal_priv% (resFamRow 15 86)

/-- Stored row `87` of family `15`. -/
def resFam15_87 : ℕ :=
  nat_literal_priv% (resFamRow 15 87)

/-- Stored row `88` of family `15`. -/
def resFam15_88 : ℕ :=
  nat_literal_priv% (resFamRow 15 88)

/-- Stored row `89` of family `15`. -/
def resFam15_89 : ℕ :=
  nat_literal_priv% (resFamRow 15 89)

/-- Stored row `90` of family `15`. -/
def resFam15_90 : ℕ :=
  nat_literal_priv% (resFamRow 15 90)

/-- Stored row `91` of family `15`. -/
def resFam15_91 : ℕ :=
  nat_literal_priv% (resFamRow 15 91)

/-- Stored row `92` of family `15`. -/
def resFam15_92 : ℕ :=
  nat_literal_priv% (resFamRow 15 92)

/-- Stored row `93` of family `15`. -/
def resFam15_93 : ℕ :=
  nat_literal_priv% (resFamRow 15 93)

/-- Stored row `94` of family `15`. -/
def resFam15_94 : ℕ :=
  nat_literal_priv% (resFamRow 15 94)

/-- Stored row `95` of family `15`. -/
def resFam15_95 : ℕ :=
  nat_literal_priv% (resFamRow 15 95)

/-- Stored row `96` of family `15`. -/
def resFam15_96 : ℕ :=
  nat_literal_priv% (resFamRow 15 96)

/-- Stored row `97` of family `15`. -/
def resFam15_97 : ℕ :=
  nat_literal_priv% (resFamRow 15 97)

/-- Stored row `98` of family `15`. -/
def resFam15_98 : ℕ :=
  nat_literal_priv% (resFamRow 15 98)

/-- Stored row `99` of family `15`. -/
def resFam15_99 : ℕ :=
  nat_literal_priv% (resFamRow 15 99)

/-- Stored row `100` of family `15`. -/
def resFam15_100 : ℕ :=
  nat_literal_priv% (resFamRow 15 100)

/-- Stored row `101` of family `15`. -/
def resFam15_101 : ℕ :=
  nat_literal_priv% (resFamRow 15 101)

/-- Stored row `102` of family `15`. -/
def resFam15_102 : ℕ :=
  nat_literal_priv% (resFamRow 15 102)

/-- Stored row `103` of family `15`. -/
def resFam15_103 : ℕ :=
  nat_literal_priv% (resFamRow 15 103)

/-- Stored row `104` of family `15`. -/
def resFam15_104 : ℕ :=
  nat_literal_priv% (resFamRow 15 104)

/-- Stored row `105` of family `15`. -/
def resFam15_105 : ℕ :=
  nat_literal_priv% (resFamRow 15 105)

/-- Stored row `106` of family `15`. -/
def resFam15_106 : ℕ :=
  nat_literal_priv% (resFamRow 15 106)

/-- Stored row `107` of family `15`. -/
def resFam15_107 : ℕ :=
  nat_literal_priv% (resFamRow 15 107)

/-- Stored row `108` of family `15`. -/
def resFam15_108 : ℕ :=
  nat_literal_priv% (resFamRow 15 108)

/-- Stored row `109` of family `15`. -/
def resFam15_109 : ℕ :=
  nat_literal_priv% (resFamRow 15 109)

/-- Stored row `110` of family `15`. -/
def resFam15_110 : ℕ :=
  nat_literal_priv% (resFamRow 15 110)

/-- Stored row `111` of family `15`. -/
def resFam15_111 : ℕ :=
  nat_literal_priv% (resFamRow 15 111)

/-- Stored row `112` of family `15`. -/
def resFam15_112 : ℕ :=
  nat_literal_priv% (resFamRow 15 112)

/-- Stored row `113` of family `15`. -/
def resFam15_113 : ℕ :=
  nat_literal_priv% (resFamRow 15 113)

/-- Stored row `114` of family `15`. -/
def resFam15_114 : ℕ :=
  nat_literal_priv% (resFamRow 15 114)

/-- Stored row `115` of family `15`. -/
def resFam15_115 : ℕ :=
  nat_literal_priv% (resFamRow 15 115)

/-- Stored row `116` of family `15`. -/
def resFam15_116 : ℕ :=
  nat_literal_priv% (resFamRow 15 116)

/-- Stored row `117` of family `15`. -/
def resFam15_117 : ℕ :=
  nat_literal_priv% (resFamRow 15 117)

/-- Stored row `118` of family `15`. -/
def resFam15_118 : ℕ :=
  nat_literal_priv% (resFamRow 15 118)

/-- Stored row `119` of family `15`. -/
def resFam15_119 : ℕ :=
  nat_literal_priv% (resFamRow 15 119)

/-- Stored row `120` of family `15`. -/
def resFam15_120 : ℕ :=
  nat_literal_priv% (resFamRow 15 120)

/-- Stored row `121` of family `15`. -/
def resFam15_121 : ℕ :=
  nat_literal_priv% (resFamRow 15 121)

/-- Stored row `122` of family `15`. -/
def resFam15_122 : ℕ :=
  nat_literal_priv% (resFamRow 15 122)

/-- Stored row `123` of family `15`. -/
def resFam15_123 : ℕ :=
  nat_literal_priv% (resFamRow 15 123)

/-- Stored row `124` of family `15`. -/
def resFam15_124 : ℕ :=
  nat_literal_priv% (resFamRow 15 124)

/-- Stored row `125` of family `15`. -/
def resFam15_125 : ℕ :=
  nat_literal_priv% (resFamRow 15 125)

/-- Stored row `126` of family `15`. -/
def resFam15_126 : ℕ :=
  nat_literal_priv% (resFamRow 15 126)

/-- Stored row `127` of family `15`. -/
def resFam15_127 : ℕ :=
  nat_literal_priv% (resFamRow 15 127)

/-- Stored row `128` of family `15`. -/
def resFam15_128 : ℕ :=
  nat_literal_priv% (resFamRow 15 128)

/-- Stored row `129` of family `15`. -/
def resFam15_129 : ℕ :=
  nat_literal_priv% (resFamRow 15 129)

/-- Stored row `130` of family `15`. -/
def resFam15_130 : ℕ :=
  nat_literal_priv% (resFamRow 15 130)

/-- Stored row `131` of family `15`. -/
def resFam15_131 : ℕ :=
  nat_literal_priv% (resFamRow 15 131)

/-- Stored row `132` of family `15`. -/
def resFam15_132 : ℕ :=
  nat_literal_priv% (resFamRow 15 132)

/-- Stored row `133` of family `15`. -/
def resFam15_133 : ℕ :=
  nat_literal_priv% (resFamRow 15 133)

/-- Stored row `134` of family `15`. -/
def resFam15_134 : ℕ :=
  nat_literal_priv% (resFamRow 15 134)

/-- Stored row `135` of family `15`. -/
def resFam15_135 : ℕ :=
  nat_literal_priv% (resFamRow 15 135)

/-- Stored row `136` of family `15`. -/
def resFam15_136 : ℕ :=
  nat_literal_priv% (resFamRow 15 136)

/-- Stored row `137` of family `15`. -/
def resFam15_137 : ℕ :=
  nat_literal_priv% (resFamRow 15 137)

/-- Stored row `138` of family `15`. -/
def resFam15_138 : ℕ :=
  nat_literal_priv% (resFamRow 15 138)

/-- Stored row `139` of family `15`. -/
def resFam15_139 : ℕ :=
  nat_literal_priv% (resFamRow 15 139)

/-- Stored row `140` of family `15`. -/
def resFam15_140 : ℕ :=
  nat_literal_priv% (resFamRow 15 140)

/-- Stored row `141` of family `15`. -/
def resFam15_141 : ℕ :=
  nat_literal_priv% (resFamRow 15 141)

/-- Stored row `142` of family `15`. -/
def resFam15_142 : ℕ :=
  nat_literal_priv% (resFamRow 15 142)

/-- Stored row `143` of family `15`. -/
def resFam15_143 : ℕ :=
  nat_literal_priv% (resFamRow 15 143)

/-- Stored row `144` of family `15`. -/
def resFam15_144 : ℕ :=
  nat_literal_priv% (resFamRow 15 144)

/-- Stored row `145` of family `15`. -/
def resFam15_145 : ℕ :=
  nat_literal_priv% (resFamRow 15 145)

/-- Stored row `146` of family `15`. -/
def resFam15_146 : ℕ :=
  nat_literal_priv% (resFamRow 15 146)

/-- Stored row `147` of family `15`. -/
def resFam15_147 : ℕ :=
  nat_literal_priv% (resFamRow 15 147)

/-- Stored row `148` of family `15`. -/
def resFam15_148 : ℕ :=
  nat_literal_priv% (resFamRow 15 148)

/-- Stored row `149` of family `15`. -/
def resFam15_149 : ℕ :=
  nat_literal_priv% (resFamRow 15 149)

/-- The stored rows of family `15` from the first. -/
def resFamList15 : List ℕ :=
  [resFam15_0, resFam15_1, resFam15_2, resFam15_3, resFam15_4, resFam15_5, resFam15_6, resFam15_7,
    resFam15_8, resFam15_9, resFam15_10, resFam15_11, resFam15_12, resFam15_13, resFam15_14,
    resFam15_15, resFam15_16, resFam15_17, resFam15_18, resFam15_19, resFam15_20, resFam15_21,
    resFam15_22, resFam15_23, resFam15_24, resFam15_25, resFam15_26, resFam15_27, resFam15_28,
    resFam15_29, resFam15_30, resFam15_31, resFam15_32, resFam15_33, resFam15_34, resFam15_35,
    resFam15_36, resFam15_37, resFam15_38, resFam15_39, resFam15_40, resFam15_41, resFam15_42,
    resFam15_43, resFam15_44, resFam15_45, resFam15_46, resFam15_47, resFam15_48, resFam15_49,
    resFam15_50, resFam15_51, resFam15_52, resFam15_53, resFam15_54, resFam15_55, resFam15_56,
    resFam15_57, resFam15_58, resFam15_59, resFam15_60, resFam15_61, resFam15_62, resFam15_63,
    resFam15_64, resFam15_65, resFam15_66, resFam15_67, resFam15_68, resFam15_69, resFam15_70,
    resFam15_71, resFam15_72, resFam15_73, resFam15_74, resFam15_75, resFam15_76, resFam15_77,
    resFam15_78, resFam15_79, resFam15_80, resFam15_81, resFam15_82, resFam15_83, resFam15_84,
    resFam15_85, resFam15_86, resFam15_87, resFam15_88, resFam15_89, resFam15_90, resFam15_91,
    resFam15_92, resFam15_93, resFam15_94, resFam15_95, resFam15_96, resFam15_97, resFam15_98,
    resFam15_99, resFam15_100, resFam15_101, resFam15_102, resFam15_103, resFam15_104,
    resFam15_105, resFam15_106, resFam15_107, resFam15_108, resFam15_109, resFam15_110,
    resFam15_111, resFam15_112, resFam15_113, resFam15_114, resFam15_115, resFam15_116,
    resFam15_117, resFam15_118, resFam15_119, resFam15_120, resFam15_121, resFam15_122,
    resFam15_123, resFam15_124, resFam15_125, resFam15_126, resFam15_127, resFam15_128,
    resFam15_129, resFam15_130, resFam15_131, resFam15_132, resFam15_133, resFam15_134,
    resFam15_135, resFam15_136, resFam15_137, resFam15_138, resFam15_139, resFam15_140,
    resFam15_141, resFam15_142, resFam15_143, resFam15_144, resFam15_145, resFam15_146,
    resFam15_147, resFam15_148, resFam15_149]

/-- The sum of the stored rows of family `15`. -/
def resFamSum15 : ℕ :=
  nat_literal_priv% (listRowSum resFamList15)

end NavierStokes.Nonuniqueness.Determinant
