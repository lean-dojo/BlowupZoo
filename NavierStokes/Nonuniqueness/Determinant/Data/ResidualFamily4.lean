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
# Stored angular rows of the residual kernel, family 4

The 150 packed rows `resFamRow 4 l`, `l < 150`, of family `4` (the angular Laplacian rows of the
swirl), computed during elaboration, their list from the first and its sum. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `4`. -/
def resFam4_0 : ℕ :=
  nat_literal_priv% (resFamRow 4 0)

/-- Stored row `1` of family `4`. -/
def resFam4_1 : ℕ :=
  nat_literal_priv% (resFamRow 4 1)

/-- Stored row `2` of family `4`. -/
def resFam4_2 : ℕ :=
  nat_literal_priv% (resFamRow 4 2)

/-- Stored row `3` of family `4`. -/
def resFam4_3 : ℕ :=
  nat_literal_priv% (resFamRow 4 3)

/-- Stored row `4` of family `4`. -/
def resFam4_4 : ℕ :=
  nat_literal_priv% (resFamRow 4 4)

/-- Stored row `5` of family `4`. -/
def resFam4_5 : ℕ :=
  nat_literal_priv% (resFamRow 4 5)

/-- Stored row `6` of family `4`. -/
def resFam4_6 : ℕ :=
  nat_literal_priv% (resFamRow 4 6)

/-- Stored row `7` of family `4`. -/
def resFam4_7 : ℕ :=
  nat_literal_priv% (resFamRow 4 7)

/-- Stored row `8` of family `4`. -/
def resFam4_8 : ℕ :=
  nat_literal_priv% (resFamRow 4 8)

/-- Stored row `9` of family `4`. -/
def resFam4_9 : ℕ :=
  nat_literal_priv% (resFamRow 4 9)

/-- Stored row `10` of family `4`. -/
def resFam4_10 : ℕ :=
  nat_literal_priv% (resFamRow 4 10)

/-- Stored row `11` of family `4`. -/
def resFam4_11 : ℕ :=
  nat_literal_priv% (resFamRow 4 11)

/-- Stored row `12` of family `4`. -/
def resFam4_12 : ℕ :=
  nat_literal_priv% (resFamRow 4 12)

/-- Stored row `13` of family `4`. -/
def resFam4_13 : ℕ :=
  nat_literal_priv% (resFamRow 4 13)

/-- Stored row `14` of family `4`. -/
def resFam4_14 : ℕ :=
  nat_literal_priv% (resFamRow 4 14)

/-- Stored row `15` of family `4`. -/
def resFam4_15 : ℕ :=
  nat_literal_priv% (resFamRow 4 15)

/-- Stored row `16` of family `4`. -/
def resFam4_16 : ℕ :=
  nat_literal_priv% (resFamRow 4 16)

/-- Stored row `17` of family `4`. -/
def resFam4_17 : ℕ :=
  nat_literal_priv% (resFamRow 4 17)

/-- Stored row `18` of family `4`. -/
def resFam4_18 : ℕ :=
  nat_literal_priv% (resFamRow 4 18)

/-- Stored row `19` of family `4`. -/
def resFam4_19 : ℕ :=
  nat_literal_priv% (resFamRow 4 19)

/-- Stored row `20` of family `4`. -/
def resFam4_20 : ℕ :=
  nat_literal_priv% (resFamRow 4 20)

/-- Stored row `21` of family `4`. -/
def resFam4_21 : ℕ :=
  nat_literal_priv% (resFamRow 4 21)

/-- Stored row `22` of family `4`. -/
def resFam4_22 : ℕ :=
  nat_literal_priv% (resFamRow 4 22)

/-- Stored row `23` of family `4`. -/
def resFam4_23 : ℕ :=
  nat_literal_priv% (resFamRow 4 23)

/-- Stored row `24` of family `4`. -/
def resFam4_24 : ℕ :=
  nat_literal_priv% (resFamRow 4 24)

/-- Stored row `25` of family `4`. -/
def resFam4_25 : ℕ :=
  nat_literal_priv% (resFamRow 4 25)

/-- Stored row `26` of family `4`. -/
def resFam4_26 : ℕ :=
  nat_literal_priv% (resFamRow 4 26)

/-- Stored row `27` of family `4`. -/
def resFam4_27 : ℕ :=
  nat_literal_priv% (resFamRow 4 27)

/-- Stored row `28` of family `4`. -/
def resFam4_28 : ℕ :=
  nat_literal_priv% (resFamRow 4 28)

/-- Stored row `29` of family `4`. -/
def resFam4_29 : ℕ :=
  nat_literal_priv% (resFamRow 4 29)

/-- Stored row `30` of family `4`. -/
def resFam4_30 : ℕ :=
  nat_literal_priv% (resFamRow 4 30)

/-- Stored row `31` of family `4`. -/
def resFam4_31 : ℕ :=
  nat_literal_priv% (resFamRow 4 31)

/-- Stored row `32` of family `4`. -/
def resFam4_32 : ℕ :=
  nat_literal_priv% (resFamRow 4 32)

/-- Stored row `33` of family `4`. -/
def resFam4_33 : ℕ :=
  nat_literal_priv% (resFamRow 4 33)

/-- Stored row `34` of family `4`. -/
def resFam4_34 : ℕ :=
  nat_literal_priv% (resFamRow 4 34)

/-- Stored row `35` of family `4`. -/
def resFam4_35 : ℕ :=
  nat_literal_priv% (resFamRow 4 35)

/-- Stored row `36` of family `4`. -/
def resFam4_36 : ℕ :=
  nat_literal_priv% (resFamRow 4 36)

/-- Stored row `37` of family `4`. -/
def resFam4_37 : ℕ :=
  nat_literal_priv% (resFamRow 4 37)

/-- Stored row `38` of family `4`. -/
def resFam4_38 : ℕ :=
  nat_literal_priv% (resFamRow 4 38)

/-- Stored row `39` of family `4`. -/
def resFam4_39 : ℕ :=
  nat_literal_priv% (resFamRow 4 39)

/-- Stored row `40` of family `4`. -/
def resFam4_40 : ℕ :=
  nat_literal_priv% (resFamRow 4 40)

/-- Stored row `41` of family `4`. -/
def resFam4_41 : ℕ :=
  nat_literal_priv% (resFamRow 4 41)

/-- Stored row `42` of family `4`. -/
def resFam4_42 : ℕ :=
  nat_literal_priv% (resFamRow 4 42)

/-- Stored row `43` of family `4`. -/
def resFam4_43 : ℕ :=
  nat_literal_priv% (resFamRow 4 43)

/-- Stored row `44` of family `4`. -/
def resFam4_44 : ℕ :=
  nat_literal_priv% (resFamRow 4 44)

/-- Stored row `45` of family `4`. -/
def resFam4_45 : ℕ :=
  nat_literal_priv% (resFamRow 4 45)

/-- Stored row `46` of family `4`. -/
def resFam4_46 : ℕ :=
  nat_literal_priv% (resFamRow 4 46)

/-- Stored row `47` of family `4`. -/
def resFam4_47 : ℕ :=
  nat_literal_priv% (resFamRow 4 47)

/-- Stored row `48` of family `4`. -/
def resFam4_48 : ℕ :=
  nat_literal_priv% (resFamRow 4 48)

/-- Stored row `49` of family `4`. -/
def resFam4_49 : ℕ :=
  nat_literal_priv% (resFamRow 4 49)

/-- Stored row `50` of family `4`. -/
def resFam4_50 : ℕ :=
  nat_literal_priv% (resFamRow 4 50)

/-- Stored row `51` of family `4`. -/
def resFam4_51 : ℕ :=
  nat_literal_priv% (resFamRow 4 51)

/-- Stored row `52` of family `4`. -/
def resFam4_52 : ℕ :=
  nat_literal_priv% (resFamRow 4 52)

/-- Stored row `53` of family `4`. -/
def resFam4_53 : ℕ :=
  nat_literal_priv% (resFamRow 4 53)

/-- Stored row `54` of family `4`. -/
def resFam4_54 : ℕ :=
  nat_literal_priv% (resFamRow 4 54)

/-- Stored row `55` of family `4`. -/
def resFam4_55 : ℕ :=
  nat_literal_priv% (resFamRow 4 55)

/-- Stored row `56` of family `4`. -/
def resFam4_56 : ℕ :=
  nat_literal_priv% (resFamRow 4 56)

/-- Stored row `57` of family `4`. -/
def resFam4_57 : ℕ :=
  nat_literal_priv% (resFamRow 4 57)

/-- Stored row `58` of family `4`. -/
def resFam4_58 : ℕ :=
  nat_literal_priv% (resFamRow 4 58)

/-- Stored row `59` of family `4`. -/
def resFam4_59 : ℕ :=
  nat_literal_priv% (resFamRow 4 59)

/-- Stored row `60` of family `4`. -/
def resFam4_60 : ℕ :=
  nat_literal_priv% (resFamRow 4 60)

/-- Stored row `61` of family `4`. -/
def resFam4_61 : ℕ :=
  nat_literal_priv% (resFamRow 4 61)

/-- Stored row `62` of family `4`. -/
def resFam4_62 : ℕ :=
  nat_literal_priv% (resFamRow 4 62)

/-- Stored row `63` of family `4`. -/
def resFam4_63 : ℕ :=
  nat_literal_priv% (resFamRow 4 63)

/-- Stored row `64` of family `4`. -/
def resFam4_64 : ℕ :=
  nat_literal_priv% (resFamRow 4 64)

/-- Stored row `65` of family `4`. -/
def resFam4_65 : ℕ :=
  nat_literal_priv% (resFamRow 4 65)

/-- Stored row `66` of family `4`. -/
def resFam4_66 : ℕ :=
  nat_literal_priv% (resFamRow 4 66)

/-- Stored row `67` of family `4`. -/
def resFam4_67 : ℕ :=
  nat_literal_priv% (resFamRow 4 67)

/-- Stored row `68` of family `4`. -/
def resFam4_68 : ℕ :=
  nat_literal_priv% (resFamRow 4 68)

/-- Stored row `69` of family `4`. -/
def resFam4_69 : ℕ :=
  nat_literal_priv% (resFamRow 4 69)

/-- Stored row `70` of family `4`. -/
def resFam4_70 : ℕ :=
  nat_literal_priv% (resFamRow 4 70)

/-- Stored row `71` of family `4`. -/
def resFam4_71 : ℕ :=
  nat_literal_priv% (resFamRow 4 71)

/-- Stored row `72` of family `4`. -/
def resFam4_72 : ℕ :=
  nat_literal_priv% (resFamRow 4 72)

/-- Stored row `73` of family `4`. -/
def resFam4_73 : ℕ :=
  nat_literal_priv% (resFamRow 4 73)

/-- Stored row `74` of family `4`. -/
def resFam4_74 : ℕ :=
  nat_literal_priv% (resFamRow 4 74)

/-- Stored row `75` of family `4`. -/
def resFam4_75 : ℕ :=
  nat_literal_priv% (resFamRow 4 75)

/-- Stored row `76` of family `4`. -/
def resFam4_76 : ℕ :=
  nat_literal_priv% (resFamRow 4 76)

/-- Stored row `77` of family `4`. -/
def resFam4_77 : ℕ :=
  nat_literal_priv% (resFamRow 4 77)

/-- Stored row `78` of family `4`. -/
def resFam4_78 : ℕ :=
  nat_literal_priv% (resFamRow 4 78)

/-- Stored row `79` of family `4`. -/
def resFam4_79 : ℕ :=
  nat_literal_priv% (resFamRow 4 79)

/-- Stored row `80` of family `4`. -/
def resFam4_80 : ℕ :=
  nat_literal_priv% (resFamRow 4 80)

/-- Stored row `81` of family `4`. -/
def resFam4_81 : ℕ :=
  nat_literal_priv% (resFamRow 4 81)

/-- Stored row `82` of family `4`. -/
def resFam4_82 : ℕ :=
  nat_literal_priv% (resFamRow 4 82)

/-- Stored row `83` of family `4`. -/
def resFam4_83 : ℕ :=
  nat_literal_priv% (resFamRow 4 83)

/-- Stored row `84` of family `4`. -/
def resFam4_84 : ℕ :=
  nat_literal_priv% (resFamRow 4 84)

/-- Stored row `85` of family `4`. -/
def resFam4_85 : ℕ :=
  nat_literal_priv% (resFamRow 4 85)

/-- Stored row `86` of family `4`. -/
def resFam4_86 : ℕ :=
  nat_literal_priv% (resFamRow 4 86)

/-- Stored row `87` of family `4`. -/
def resFam4_87 : ℕ :=
  nat_literal_priv% (resFamRow 4 87)

/-- Stored row `88` of family `4`. -/
def resFam4_88 : ℕ :=
  nat_literal_priv% (resFamRow 4 88)

/-- Stored row `89` of family `4`. -/
def resFam4_89 : ℕ :=
  nat_literal_priv% (resFamRow 4 89)

/-- Stored row `90` of family `4`. -/
def resFam4_90 : ℕ :=
  nat_literal_priv% (resFamRow 4 90)

/-- Stored row `91` of family `4`. -/
def resFam4_91 : ℕ :=
  nat_literal_priv% (resFamRow 4 91)

/-- Stored row `92` of family `4`. -/
def resFam4_92 : ℕ :=
  nat_literal_priv% (resFamRow 4 92)

/-- Stored row `93` of family `4`. -/
def resFam4_93 : ℕ :=
  nat_literal_priv% (resFamRow 4 93)

/-- Stored row `94` of family `4`. -/
def resFam4_94 : ℕ :=
  nat_literal_priv% (resFamRow 4 94)

/-- Stored row `95` of family `4`. -/
def resFam4_95 : ℕ :=
  nat_literal_priv% (resFamRow 4 95)

/-- Stored row `96` of family `4`. -/
def resFam4_96 : ℕ :=
  nat_literal_priv% (resFamRow 4 96)

/-- Stored row `97` of family `4`. -/
def resFam4_97 : ℕ :=
  nat_literal_priv% (resFamRow 4 97)

/-- Stored row `98` of family `4`. -/
def resFam4_98 : ℕ :=
  nat_literal_priv% (resFamRow 4 98)

/-- Stored row `99` of family `4`. -/
def resFam4_99 : ℕ :=
  nat_literal_priv% (resFamRow 4 99)

/-- Stored row `100` of family `4`. -/
def resFam4_100 : ℕ :=
  nat_literal_priv% (resFamRow 4 100)

/-- Stored row `101` of family `4`. -/
def resFam4_101 : ℕ :=
  nat_literal_priv% (resFamRow 4 101)

/-- Stored row `102` of family `4`. -/
def resFam4_102 : ℕ :=
  nat_literal_priv% (resFamRow 4 102)

/-- Stored row `103` of family `4`. -/
def resFam4_103 : ℕ :=
  nat_literal_priv% (resFamRow 4 103)

/-- Stored row `104` of family `4`. -/
def resFam4_104 : ℕ :=
  nat_literal_priv% (resFamRow 4 104)

/-- Stored row `105` of family `4`. -/
def resFam4_105 : ℕ :=
  nat_literal_priv% (resFamRow 4 105)

/-- Stored row `106` of family `4`. -/
def resFam4_106 : ℕ :=
  nat_literal_priv% (resFamRow 4 106)

/-- Stored row `107` of family `4`. -/
def resFam4_107 : ℕ :=
  nat_literal_priv% (resFamRow 4 107)

/-- Stored row `108` of family `4`. -/
def resFam4_108 : ℕ :=
  nat_literal_priv% (resFamRow 4 108)

/-- Stored row `109` of family `4`. -/
def resFam4_109 : ℕ :=
  nat_literal_priv% (resFamRow 4 109)

/-- Stored row `110` of family `4`. -/
def resFam4_110 : ℕ :=
  nat_literal_priv% (resFamRow 4 110)

/-- Stored row `111` of family `4`. -/
def resFam4_111 : ℕ :=
  nat_literal_priv% (resFamRow 4 111)

/-- Stored row `112` of family `4`. -/
def resFam4_112 : ℕ :=
  nat_literal_priv% (resFamRow 4 112)

/-- Stored row `113` of family `4`. -/
def resFam4_113 : ℕ :=
  nat_literal_priv% (resFamRow 4 113)

/-- Stored row `114` of family `4`. -/
def resFam4_114 : ℕ :=
  nat_literal_priv% (resFamRow 4 114)

/-- Stored row `115` of family `4`. -/
def resFam4_115 : ℕ :=
  nat_literal_priv% (resFamRow 4 115)

/-- Stored row `116` of family `4`. -/
def resFam4_116 : ℕ :=
  nat_literal_priv% (resFamRow 4 116)

/-- Stored row `117` of family `4`. -/
def resFam4_117 : ℕ :=
  nat_literal_priv% (resFamRow 4 117)

/-- Stored row `118` of family `4`. -/
def resFam4_118 : ℕ :=
  nat_literal_priv% (resFamRow 4 118)

/-- Stored row `119` of family `4`. -/
def resFam4_119 : ℕ :=
  nat_literal_priv% (resFamRow 4 119)

/-- Stored row `120` of family `4`. -/
def resFam4_120 : ℕ :=
  nat_literal_priv% (resFamRow 4 120)

/-- Stored row `121` of family `4`. -/
def resFam4_121 : ℕ :=
  nat_literal_priv% (resFamRow 4 121)

/-- Stored row `122` of family `4`. -/
def resFam4_122 : ℕ :=
  nat_literal_priv% (resFamRow 4 122)

/-- Stored row `123` of family `4`. -/
def resFam4_123 : ℕ :=
  nat_literal_priv% (resFamRow 4 123)

/-- Stored row `124` of family `4`. -/
def resFam4_124 : ℕ :=
  nat_literal_priv% (resFamRow 4 124)

/-- Stored row `125` of family `4`. -/
def resFam4_125 : ℕ :=
  nat_literal_priv% (resFamRow 4 125)

/-- Stored row `126` of family `4`. -/
def resFam4_126 : ℕ :=
  nat_literal_priv% (resFamRow 4 126)

/-- Stored row `127` of family `4`. -/
def resFam4_127 : ℕ :=
  nat_literal_priv% (resFamRow 4 127)

/-- Stored row `128` of family `4`. -/
def resFam4_128 : ℕ :=
  nat_literal_priv% (resFamRow 4 128)

/-- Stored row `129` of family `4`. -/
def resFam4_129 : ℕ :=
  nat_literal_priv% (resFamRow 4 129)

/-- Stored row `130` of family `4`. -/
def resFam4_130 : ℕ :=
  nat_literal_priv% (resFamRow 4 130)

/-- Stored row `131` of family `4`. -/
def resFam4_131 : ℕ :=
  nat_literal_priv% (resFamRow 4 131)

/-- Stored row `132` of family `4`. -/
def resFam4_132 : ℕ :=
  nat_literal_priv% (resFamRow 4 132)

/-- Stored row `133` of family `4`. -/
def resFam4_133 : ℕ :=
  nat_literal_priv% (resFamRow 4 133)

/-- Stored row `134` of family `4`. -/
def resFam4_134 : ℕ :=
  nat_literal_priv% (resFamRow 4 134)

/-- Stored row `135` of family `4`. -/
def resFam4_135 : ℕ :=
  nat_literal_priv% (resFamRow 4 135)

/-- Stored row `136` of family `4`. -/
def resFam4_136 : ℕ :=
  nat_literal_priv% (resFamRow 4 136)

/-- Stored row `137` of family `4`. -/
def resFam4_137 : ℕ :=
  nat_literal_priv% (resFamRow 4 137)

/-- Stored row `138` of family `4`. -/
def resFam4_138 : ℕ :=
  nat_literal_priv% (resFamRow 4 138)

/-- Stored row `139` of family `4`. -/
def resFam4_139 : ℕ :=
  nat_literal_priv% (resFamRow 4 139)

/-- Stored row `140` of family `4`. -/
def resFam4_140 : ℕ :=
  nat_literal_priv% (resFamRow 4 140)

/-- Stored row `141` of family `4`. -/
def resFam4_141 : ℕ :=
  nat_literal_priv% (resFamRow 4 141)

/-- Stored row `142` of family `4`. -/
def resFam4_142 : ℕ :=
  nat_literal_priv% (resFamRow 4 142)

/-- Stored row `143` of family `4`. -/
def resFam4_143 : ℕ :=
  nat_literal_priv% (resFamRow 4 143)

/-- Stored row `144` of family `4`. -/
def resFam4_144 : ℕ :=
  nat_literal_priv% (resFamRow 4 144)

/-- Stored row `145` of family `4`. -/
def resFam4_145 : ℕ :=
  nat_literal_priv% (resFamRow 4 145)

/-- Stored row `146` of family `4`. -/
def resFam4_146 : ℕ :=
  nat_literal_priv% (resFamRow 4 146)

/-- Stored row `147` of family `4`. -/
def resFam4_147 : ℕ :=
  nat_literal_priv% (resFamRow 4 147)

/-- Stored row `148` of family `4`. -/
def resFam4_148 : ℕ :=
  nat_literal_priv% (resFamRow 4 148)

/-- Stored row `149` of family `4`. -/
def resFam4_149 : ℕ :=
  nat_literal_priv% (resFamRow 4 149)

/-- The stored rows of family `4` from the first. -/
def resFamList4 : List ℕ :=
  [resFam4_0, resFam4_1, resFam4_2, resFam4_3, resFam4_4, resFam4_5, resFam4_6, resFam4_7,
    resFam4_8, resFam4_9, resFam4_10, resFam4_11, resFam4_12, resFam4_13, resFam4_14, resFam4_15,
    resFam4_16, resFam4_17, resFam4_18, resFam4_19, resFam4_20, resFam4_21, resFam4_22, resFam4_23,
    resFam4_24, resFam4_25, resFam4_26, resFam4_27, resFam4_28, resFam4_29, resFam4_30, resFam4_31,
    resFam4_32, resFam4_33, resFam4_34, resFam4_35, resFam4_36, resFam4_37, resFam4_38, resFam4_39,
    resFam4_40, resFam4_41, resFam4_42, resFam4_43, resFam4_44, resFam4_45, resFam4_46, resFam4_47,
    resFam4_48, resFam4_49, resFam4_50, resFam4_51, resFam4_52, resFam4_53, resFam4_54, resFam4_55,
    resFam4_56, resFam4_57, resFam4_58, resFam4_59, resFam4_60, resFam4_61, resFam4_62, resFam4_63,
    resFam4_64, resFam4_65, resFam4_66, resFam4_67, resFam4_68, resFam4_69, resFam4_70, resFam4_71,
    resFam4_72, resFam4_73, resFam4_74, resFam4_75, resFam4_76, resFam4_77, resFam4_78, resFam4_79,
    resFam4_80, resFam4_81, resFam4_82, resFam4_83, resFam4_84, resFam4_85, resFam4_86, resFam4_87,
    resFam4_88, resFam4_89, resFam4_90, resFam4_91, resFam4_92, resFam4_93, resFam4_94, resFam4_95,
    resFam4_96, resFam4_97, resFam4_98, resFam4_99, resFam4_100, resFam4_101, resFam4_102,
    resFam4_103, resFam4_104, resFam4_105, resFam4_106, resFam4_107, resFam4_108, resFam4_109,
    resFam4_110, resFam4_111, resFam4_112, resFam4_113, resFam4_114, resFam4_115, resFam4_116,
    resFam4_117, resFam4_118, resFam4_119, resFam4_120, resFam4_121, resFam4_122, resFam4_123,
    resFam4_124, resFam4_125, resFam4_126, resFam4_127, resFam4_128, resFam4_129, resFam4_130,
    resFam4_131, resFam4_132, resFam4_133, resFam4_134, resFam4_135, resFam4_136, resFam4_137,
    resFam4_138, resFam4_139, resFam4_140, resFam4_141, resFam4_142, resFam4_143, resFam4_144,
    resFam4_145, resFam4_146, resFam4_147, resFam4_148, resFam4_149]

/-- The sum of the stored rows of family `4`. -/
def resFamSum4 : ℕ :=
  nat_literal_priv% (listRowSum resFamList4)

end NavierStokes.Nonuniqueness.Determinant
