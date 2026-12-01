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
# Stored angular rows of the residual kernel, family 0

The 150 packed rows `resFamRow 0 l`, `l < 150`, of family `0` (the scalar rows), computed during
elaboration, their list from the first and its sum. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `0`. -/
def resFam0_0 : ℕ :=
  nat_literal_priv% (resFamRow 0 0)

/-- Stored row `1` of family `0`. -/
def resFam0_1 : ℕ :=
  nat_literal_priv% (resFamRow 0 1)

/-- Stored row `2` of family `0`. -/
def resFam0_2 : ℕ :=
  nat_literal_priv% (resFamRow 0 2)

/-- Stored row `3` of family `0`. -/
def resFam0_3 : ℕ :=
  nat_literal_priv% (resFamRow 0 3)

/-- Stored row `4` of family `0`. -/
def resFam0_4 : ℕ :=
  nat_literal_priv% (resFamRow 0 4)

/-- Stored row `5` of family `0`. -/
def resFam0_5 : ℕ :=
  nat_literal_priv% (resFamRow 0 5)

/-- Stored row `6` of family `0`. -/
def resFam0_6 : ℕ :=
  nat_literal_priv% (resFamRow 0 6)

/-- Stored row `7` of family `0`. -/
def resFam0_7 : ℕ :=
  nat_literal_priv% (resFamRow 0 7)

/-- Stored row `8` of family `0`. -/
def resFam0_8 : ℕ :=
  nat_literal_priv% (resFamRow 0 8)

/-- Stored row `9` of family `0`. -/
def resFam0_9 : ℕ :=
  nat_literal_priv% (resFamRow 0 9)

/-- Stored row `10` of family `0`. -/
def resFam0_10 : ℕ :=
  nat_literal_priv% (resFamRow 0 10)

/-- Stored row `11` of family `0`. -/
def resFam0_11 : ℕ :=
  nat_literal_priv% (resFamRow 0 11)

/-- Stored row `12` of family `0`. -/
def resFam0_12 : ℕ :=
  nat_literal_priv% (resFamRow 0 12)

/-- Stored row `13` of family `0`. -/
def resFam0_13 : ℕ :=
  nat_literal_priv% (resFamRow 0 13)

/-- Stored row `14` of family `0`. -/
def resFam0_14 : ℕ :=
  nat_literal_priv% (resFamRow 0 14)

/-- Stored row `15` of family `0`. -/
def resFam0_15 : ℕ :=
  nat_literal_priv% (resFamRow 0 15)

/-- Stored row `16` of family `0`. -/
def resFam0_16 : ℕ :=
  nat_literal_priv% (resFamRow 0 16)

/-- Stored row `17` of family `0`. -/
def resFam0_17 : ℕ :=
  nat_literal_priv% (resFamRow 0 17)

/-- Stored row `18` of family `0`. -/
def resFam0_18 : ℕ :=
  nat_literal_priv% (resFamRow 0 18)

/-- Stored row `19` of family `0`. -/
def resFam0_19 : ℕ :=
  nat_literal_priv% (resFamRow 0 19)

/-- Stored row `20` of family `0`. -/
def resFam0_20 : ℕ :=
  nat_literal_priv% (resFamRow 0 20)

/-- Stored row `21` of family `0`. -/
def resFam0_21 : ℕ :=
  nat_literal_priv% (resFamRow 0 21)

/-- Stored row `22` of family `0`. -/
def resFam0_22 : ℕ :=
  nat_literal_priv% (resFamRow 0 22)

/-- Stored row `23` of family `0`. -/
def resFam0_23 : ℕ :=
  nat_literal_priv% (resFamRow 0 23)

/-- Stored row `24` of family `0`. -/
def resFam0_24 : ℕ :=
  nat_literal_priv% (resFamRow 0 24)

/-- Stored row `25` of family `0`. -/
def resFam0_25 : ℕ :=
  nat_literal_priv% (resFamRow 0 25)

/-- Stored row `26` of family `0`. -/
def resFam0_26 : ℕ :=
  nat_literal_priv% (resFamRow 0 26)

/-- Stored row `27` of family `0`. -/
def resFam0_27 : ℕ :=
  nat_literal_priv% (resFamRow 0 27)

/-- Stored row `28` of family `0`. -/
def resFam0_28 : ℕ :=
  nat_literal_priv% (resFamRow 0 28)

/-- Stored row `29` of family `0`. -/
def resFam0_29 : ℕ :=
  nat_literal_priv% (resFamRow 0 29)

/-- Stored row `30` of family `0`. -/
def resFam0_30 : ℕ :=
  nat_literal_priv% (resFamRow 0 30)

/-- Stored row `31` of family `0`. -/
def resFam0_31 : ℕ :=
  nat_literal_priv% (resFamRow 0 31)

/-- Stored row `32` of family `0`. -/
def resFam0_32 : ℕ :=
  nat_literal_priv% (resFamRow 0 32)

/-- Stored row `33` of family `0`. -/
def resFam0_33 : ℕ :=
  nat_literal_priv% (resFamRow 0 33)

/-- Stored row `34` of family `0`. -/
def resFam0_34 : ℕ :=
  nat_literal_priv% (resFamRow 0 34)

/-- Stored row `35` of family `0`. -/
def resFam0_35 : ℕ :=
  nat_literal_priv% (resFamRow 0 35)

/-- Stored row `36` of family `0`. -/
def resFam0_36 : ℕ :=
  nat_literal_priv% (resFamRow 0 36)

/-- Stored row `37` of family `0`. -/
def resFam0_37 : ℕ :=
  nat_literal_priv% (resFamRow 0 37)

/-- Stored row `38` of family `0`. -/
def resFam0_38 : ℕ :=
  nat_literal_priv% (resFamRow 0 38)

/-- Stored row `39` of family `0`. -/
def resFam0_39 : ℕ :=
  nat_literal_priv% (resFamRow 0 39)

/-- Stored row `40` of family `0`. -/
def resFam0_40 : ℕ :=
  nat_literal_priv% (resFamRow 0 40)

/-- Stored row `41` of family `0`. -/
def resFam0_41 : ℕ :=
  nat_literal_priv% (resFamRow 0 41)

/-- Stored row `42` of family `0`. -/
def resFam0_42 : ℕ :=
  nat_literal_priv% (resFamRow 0 42)

/-- Stored row `43` of family `0`. -/
def resFam0_43 : ℕ :=
  nat_literal_priv% (resFamRow 0 43)

/-- Stored row `44` of family `0`. -/
def resFam0_44 : ℕ :=
  nat_literal_priv% (resFamRow 0 44)

/-- Stored row `45` of family `0`. -/
def resFam0_45 : ℕ :=
  nat_literal_priv% (resFamRow 0 45)

/-- Stored row `46` of family `0`. -/
def resFam0_46 : ℕ :=
  nat_literal_priv% (resFamRow 0 46)

/-- Stored row `47` of family `0`. -/
def resFam0_47 : ℕ :=
  nat_literal_priv% (resFamRow 0 47)

/-- Stored row `48` of family `0`. -/
def resFam0_48 : ℕ :=
  nat_literal_priv% (resFamRow 0 48)

/-- Stored row `49` of family `0`. -/
def resFam0_49 : ℕ :=
  nat_literal_priv% (resFamRow 0 49)

/-- Stored row `50` of family `0`. -/
def resFam0_50 : ℕ :=
  nat_literal_priv% (resFamRow 0 50)

/-- Stored row `51` of family `0`. -/
def resFam0_51 : ℕ :=
  nat_literal_priv% (resFamRow 0 51)

/-- Stored row `52` of family `0`. -/
def resFam0_52 : ℕ :=
  nat_literal_priv% (resFamRow 0 52)

/-- Stored row `53` of family `0`. -/
def resFam0_53 : ℕ :=
  nat_literal_priv% (resFamRow 0 53)

/-- Stored row `54` of family `0`. -/
def resFam0_54 : ℕ :=
  nat_literal_priv% (resFamRow 0 54)

/-- Stored row `55` of family `0`. -/
def resFam0_55 : ℕ :=
  nat_literal_priv% (resFamRow 0 55)

/-- Stored row `56` of family `0`. -/
def resFam0_56 : ℕ :=
  nat_literal_priv% (resFamRow 0 56)

/-- Stored row `57` of family `0`. -/
def resFam0_57 : ℕ :=
  nat_literal_priv% (resFamRow 0 57)

/-- Stored row `58` of family `0`. -/
def resFam0_58 : ℕ :=
  nat_literal_priv% (resFamRow 0 58)

/-- Stored row `59` of family `0`. -/
def resFam0_59 : ℕ :=
  nat_literal_priv% (resFamRow 0 59)

/-- Stored row `60` of family `0`. -/
def resFam0_60 : ℕ :=
  nat_literal_priv% (resFamRow 0 60)

/-- Stored row `61` of family `0`. -/
def resFam0_61 : ℕ :=
  nat_literal_priv% (resFamRow 0 61)

/-- Stored row `62` of family `0`. -/
def resFam0_62 : ℕ :=
  nat_literal_priv% (resFamRow 0 62)

/-- Stored row `63` of family `0`. -/
def resFam0_63 : ℕ :=
  nat_literal_priv% (resFamRow 0 63)

/-- Stored row `64` of family `0`. -/
def resFam0_64 : ℕ :=
  nat_literal_priv% (resFamRow 0 64)

/-- Stored row `65` of family `0`. -/
def resFam0_65 : ℕ :=
  nat_literal_priv% (resFamRow 0 65)

/-- Stored row `66` of family `0`. -/
def resFam0_66 : ℕ :=
  nat_literal_priv% (resFamRow 0 66)

/-- Stored row `67` of family `0`. -/
def resFam0_67 : ℕ :=
  nat_literal_priv% (resFamRow 0 67)

/-- Stored row `68` of family `0`. -/
def resFam0_68 : ℕ :=
  nat_literal_priv% (resFamRow 0 68)

/-- Stored row `69` of family `0`. -/
def resFam0_69 : ℕ :=
  nat_literal_priv% (resFamRow 0 69)

/-- Stored row `70` of family `0`. -/
def resFam0_70 : ℕ :=
  nat_literal_priv% (resFamRow 0 70)

/-- Stored row `71` of family `0`. -/
def resFam0_71 : ℕ :=
  nat_literal_priv% (resFamRow 0 71)

/-- Stored row `72` of family `0`. -/
def resFam0_72 : ℕ :=
  nat_literal_priv% (resFamRow 0 72)

/-- Stored row `73` of family `0`. -/
def resFam0_73 : ℕ :=
  nat_literal_priv% (resFamRow 0 73)

/-- Stored row `74` of family `0`. -/
def resFam0_74 : ℕ :=
  nat_literal_priv% (resFamRow 0 74)

/-- Stored row `75` of family `0`. -/
def resFam0_75 : ℕ :=
  nat_literal_priv% (resFamRow 0 75)

/-- Stored row `76` of family `0`. -/
def resFam0_76 : ℕ :=
  nat_literal_priv% (resFamRow 0 76)

/-- Stored row `77` of family `0`. -/
def resFam0_77 : ℕ :=
  nat_literal_priv% (resFamRow 0 77)

/-- Stored row `78` of family `0`. -/
def resFam0_78 : ℕ :=
  nat_literal_priv% (resFamRow 0 78)

/-- Stored row `79` of family `0`. -/
def resFam0_79 : ℕ :=
  nat_literal_priv% (resFamRow 0 79)

/-- Stored row `80` of family `0`. -/
def resFam0_80 : ℕ :=
  nat_literal_priv% (resFamRow 0 80)

/-- Stored row `81` of family `0`. -/
def resFam0_81 : ℕ :=
  nat_literal_priv% (resFamRow 0 81)

/-- Stored row `82` of family `0`. -/
def resFam0_82 : ℕ :=
  nat_literal_priv% (resFamRow 0 82)

/-- Stored row `83` of family `0`. -/
def resFam0_83 : ℕ :=
  nat_literal_priv% (resFamRow 0 83)

/-- Stored row `84` of family `0`. -/
def resFam0_84 : ℕ :=
  nat_literal_priv% (resFamRow 0 84)

/-- Stored row `85` of family `0`. -/
def resFam0_85 : ℕ :=
  nat_literal_priv% (resFamRow 0 85)

/-- Stored row `86` of family `0`. -/
def resFam0_86 : ℕ :=
  nat_literal_priv% (resFamRow 0 86)

/-- Stored row `87` of family `0`. -/
def resFam0_87 : ℕ :=
  nat_literal_priv% (resFamRow 0 87)

/-- Stored row `88` of family `0`. -/
def resFam0_88 : ℕ :=
  nat_literal_priv% (resFamRow 0 88)

/-- Stored row `89` of family `0`. -/
def resFam0_89 : ℕ :=
  nat_literal_priv% (resFamRow 0 89)

/-- Stored row `90` of family `0`. -/
def resFam0_90 : ℕ :=
  nat_literal_priv% (resFamRow 0 90)

/-- Stored row `91` of family `0`. -/
def resFam0_91 : ℕ :=
  nat_literal_priv% (resFamRow 0 91)

/-- Stored row `92` of family `0`. -/
def resFam0_92 : ℕ :=
  nat_literal_priv% (resFamRow 0 92)

/-- Stored row `93` of family `0`. -/
def resFam0_93 : ℕ :=
  nat_literal_priv% (resFamRow 0 93)

/-- Stored row `94` of family `0`. -/
def resFam0_94 : ℕ :=
  nat_literal_priv% (resFamRow 0 94)

/-- Stored row `95` of family `0`. -/
def resFam0_95 : ℕ :=
  nat_literal_priv% (resFamRow 0 95)

/-- Stored row `96` of family `0`. -/
def resFam0_96 : ℕ :=
  nat_literal_priv% (resFamRow 0 96)

/-- Stored row `97` of family `0`. -/
def resFam0_97 : ℕ :=
  nat_literal_priv% (resFamRow 0 97)

/-- Stored row `98` of family `0`. -/
def resFam0_98 : ℕ :=
  nat_literal_priv% (resFamRow 0 98)

/-- Stored row `99` of family `0`. -/
def resFam0_99 : ℕ :=
  nat_literal_priv% (resFamRow 0 99)

/-- Stored row `100` of family `0`. -/
def resFam0_100 : ℕ :=
  nat_literal_priv% (resFamRow 0 100)

/-- Stored row `101` of family `0`. -/
def resFam0_101 : ℕ :=
  nat_literal_priv% (resFamRow 0 101)

/-- Stored row `102` of family `0`. -/
def resFam0_102 : ℕ :=
  nat_literal_priv% (resFamRow 0 102)

/-- Stored row `103` of family `0`. -/
def resFam0_103 : ℕ :=
  nat_literal_priv% (resFamRow 0 103)

/-- Stored row `104` of family `0`. -/
def resFam0_104 : ℕ :=
  nat_literal_priv% (resFamRow 0 104)

/-- Stored row `105` of family `0`. -/
def resFam0_105 : ℕ :=
  nat_literal_priv% (resFamRow 0 105)

/-- Stored row `106` of family `0`. -/
def resFam0_106 : ℕ :=
  nat_literal_priv% (resFamRow 0 106)

/-- Stored row `107` of family `0`. -/
def resFam0_107 : ℕ :=
  nat_literal_priv% (resFamRow 0 107)

/-- Stored row `108` of family `0`. -/
def resFam0_108 : ℕ :=
  nat_literal_priv% (resFamRow 0 108)

/-- Stored row `109` of family `0`. -/
def resFam0_109 : ℕ :=
  nat_literal_priv% (resFamRow 0 109)

/-- Stored row `110` of family `0`. -/
def resFam0_110 : ℕ :=
  nat_literal_priv% (resFamRow 0 110)

/-- Stored row `111` of family `0`. -/
def resFam0_111 : ℕ :=
  nat_literal_priv% (resFamRow 0 111)

/-- Stored row `112` of family `0`. -/
def resFam0_112 : ℕ :=
  nat_literal_priv% (resFamRow 0 112)

/-- Stored row `113` of family `0`. -/
def resFam0_113 : ℕ :=
  nat_literal_priv% (resFamRow 0 113)

/-- Stored row `114` of family `0`. -/
def resFam0_114 : ℕ :=
  nat_literal_priv% (resFamRow 0 114)

/-- Stored row `115` of family `0`. -/
def resFam0_115 : ℕ :=
  nat_literal_priv% (resFamRow 0 115)

/-- Stored row `116` of family `0`. -/
def resFam0_116 : ℕ :=
  nat_literal_priv% (resFamRow 0 116)

/-- Stored row `117` of family `0`. -/
def resFam0_117 : ℕ :=
  nat_literal_priv% (resFamRow 0 117)

/-- Stored row `118` of family `0`. -/
def resFam0_118 : ℕ :=
  nat_literal_priv% (resFamRow 0 118)

/-- Stored row `119` of family `0`. -/
def resFam0_119 : ℕ :=
  nat_literal_priv% (resFamRow 0 119)

/-- Stored row `120` of family `0`. -/
def resFam0_120 : ℕ :=
  nat_literal_priv% (resFamRow 0 120)

/-- Stored row `121` of family `0`. -/
def resFam0_121 : ℕ :=
  nat_literal_priv% (resFamRow 0 121)

/-- Stored row `122` of family `0`. -/
def resFam0_122 : ℕ :=
  nat_literal_priv% (resFamRow 0 122)

/-- Stored row `123` of family `0`. -/
def resFam0_123 : ℕ :=
  nat_literal_priv% (resFamRow 0 123)

/-- Stored row `124` of family `0`. -/
def resFam0_124 : ℕ :=
  nat_literal_priv% (resFamRow 0 124)

/-- Stored row `125` of family `0`. -/
def resFam0_125 : ℕ :=
  nat_literal_priv% (resFamRow 0 125)

/-- Stored row `126` of family `0`. -/
def resFam0_126 : ℕ :=
  nat_literal_priv% (resFamRow 0 126)

/-- Stored row `127` of family `0`. -/
def resFam0_127 : ℕ :=
  nat_literal_priv% (resFamRow 0 127)

/-- Stored row `128` of family `0`. -/
def resFam0_128 : ℕ :=
  nat_literal_priv% (resFamRow 0 128)

/-- Stored row `129` of family `0`. -/
def resFam0_129 : ℕ :=
  nat_literal_priv% (resFamRow 0 129)

/-- Stored row `130` of family `0`. -/
def resFam0_130 : ℕ :=
  nat_literal_priv% (resFamRow 0 130)

/-- Stored row `131` of family `0`. -/
def resFam0_131 : ℕ :=
  nat_literal_priv% (resFamRow 0 131)

/-- Stored row `132` of family `0`. -/
def resFam0_132 : ℕ :=
  nat_literal_priv% (resFamRow 0 132)

/-- Stored row `133` of family `0`. -/
def resFam0_133 : ℕ :=
  nat_literal_priv% (resFamRow 0 133)

/-- Stored row `134` of family `0`. -/
def resFam0_134 : ℕ :=
  nat_literal_priv% (resFamRow 0 134)

/-- Stored row `135` of family `0`. -/
def resFam0_135 : ℕ :=
  nat_literal_priv% (resFamRow 0 135)

/-- Stored row `136` of family `0`. -/
def resFam0_136 : ℕ :=
  nat_literal_priv% (resFamRow 0 136)

/-- Stored row `137` of family `0`. -/
def resFam0_137 : ℕ :=
  nat_literal_priv% (resFamRow 0 137)

/-- Stored row `138` of family `0`. -/
def resFam0_138 : ℕ :=
  nat_literal_priv% (resFamRow 0 138)

/-- Stored row `139` of family `0`. -/
def resFam0_139 : ℕ :=
  nat_literal_priv% (resFamRow 0 139)

/-- Stored row `140` of family `0`. -/
def resFam0_140 : ℕ :=
  nat_literal_priv% (resFamRow 0 140)

/-- Stored row `141` of family `0`. -/
def resFam0_141 : ℕ :=
  nat_literal_priv% (resFamRow 0 141)

/-- Stored row `142` of family `0`. -/
def resFam0_142 : ℕ :=
  nat_literal_priv% (resFamRow 0 142)

/-- Stored row `143` of family `0`. -/
def resFam0_143 : ℕ :=
  nat_literal_priv% (resFamRow 0 143)

/-- Stored row `144` of family `0`. -/
def resFam0_144 : ℕ :=
  nat_literal_priv% (resFamRow 0 144)

/-- Stored row `145` of family `0`. -/
def resFam0_145 : ℕ :=
  nat_literal_priv% (resFamRow 0 145)

/-- Stored row `146` of family `0`. -/
def resFam0_146 : ℕ :=
  nat_literal_priv% (resFamRow 0 146)

/-- Stored row `147` of family `0`. -/
def resFam0_147 : ℕ :=
  nat_literal_priv% (resFamRow 0 147)

/-- Stored row `148` of family `0`. -/
def resFam0_148 : ℕ :=
  nat_literal_priv% (resFamRow 0 148)

/-- Stored row `149` of family `0`. -/
def resFam0_149 : ℕ :=
  nat_literal_priv% (resFamRow 0 149)

/-- The stored rows of family `0` from the first. -/
def resFamList0 : List ℕ :=
  [resFam0_0, resFam0_1, resFam0_2, resFam0_3, resFam0_4, resFam0_5, resFam0_6, resFam0_7,
    resFam0_8, resFam0_9, resFam0_10, resFam0_11, resFam0_12, resFam0_13, resFam0_14, resFam0_15,
    resFam0_16, resFam0_17, resFam0_18, resFam0_19, resFam0_20, resFam0_21, resFam0_22, resFam0_23,
    resFam0_24, resFam0_25, resFam0_26, resFam0_27, resFam0_28, resFam0_29, resFam0_30, resFam0_31,
    resFam0_32, resFam0_33, resFam0_34, resFam0_35, resFam0_36, resFam0_37, resFam0_38, resFam0_39,
    resFam0_40, resFam0_41, resFam0_42, resFam0_43, resFam0_44, resFam0_45, resFam0_46, resFam0_47,
    resFam0_48, resFam0_49, resFam0_50, resFam0_51, resFam0_52, resFam0_53, resFam0_54, resFam0_55,
    resFam0_56, resFam0_57, resFam0_58, resFam0_59, resFam0_60, resFam0_61, resFam0_62, resFam0_63,
    resFam0_64, resFam0_65, resFam0_66, resFam0_67, resFam0_68, resFam0_69, resFam0_70, resFam0_71,
    resFam0_72, resFam0_73, resFam0_74, resFam0_75, resFam0_76, resFam0_77, resFam0_78, resFam0_79,
    resFam0_80, resFam0_81, resFam0_82, resFam0_83, resFam0_84, resFam0_85, resFam0_86, resFam0_87,
    resFam0_88, resFam0_89, resFam0_90, resFam0_91, resFam0_92, resFam0_93, resFam0_94, resFam0_95,
    resFam0_96, resFam0_97, resFam0_98, resFam0_99, resFam0_100, resFam0_101, resFam0_102,
    resFam0_103, resFam0_104, resFam0_105, resFam0_106, resFam0_107, resFam0_108, resFam0_109,
    resFam0_110, resFam0_111, resFam0_112, resFam0_113, resFam0_114, resFam0_115, resFam0_116,
    resFam0_117, resFam0_118, resFam0_119, resFam0_120, resFam0_121, resFam0_122, resFam0_123,
    resFam0_124, resFam0_125, resFam0_126, resFam0_127, resFam0_128, resFam0_129, resFam0_130,
    resFam0_131, resFam0_132, resFam0_133, resFam0_134, resFam0_135, resFam0_136, resFam0_137,
    resFam0_138, resFam0_139, resFam0_140, resFam0_141, resFam0_142, resFam0_143, resFam0_144,
    resFam0_145, resFam0_146, resFam0_147, resFam0_148, resFam0_149]

/-- The sum of the stored rows of family `0`. -/
def resFamSum0 : ℕ :=
  nat_literal_priv% (listRowSum resFamList0)

end NavierStokes.Nonuniqueness.Determinant
