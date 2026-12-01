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
# Stored angular rows of the residual kernel, family 10

The 150 packed rows `resFamRow 10 l`, `l < 150`, of family `10` (μ times the polar rows over -2μ),
computed during elaboration, their list from the first and its sum. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `10`. -/
def resFam10_0 : ℕ :=
  nat_literal_priv% (resFamRow 10 0)

/-- Stored row `1` of family `10`. -/
def resFam10_1 : ℕ :=
  nat_literal_priv% (resFamRow 10 1)

/-- Stored row `2` of family `10`. -/
def resFam10_2 : ℕ :=
  nat_literal_priv% (resFamRow 10 2)

/-- Stored row `3` of family `10`. -/
def resFam10_3 : ℕ :=
  nat_literal_priv% (resFamRow 10 3)

/-- Stored row `4` of family `10`. -/
def resFam10_4 : ℕ :=
  nat_literal_priv% (resFamRow 10 4)

/-- Stored row `5` of family `10`. -/
def resFam10_5 : ℕ :=
  nat_literal_priv% (resFamRow 10 5)

/-- Stored row `6` of family `10`. -/
def resFam10_6 : ℕ :=
  nat_literal_priv% (resFamRow 10 6)

/-- Stored row `7` of family `10`. -/
def resFam10_7 : ℕ :=
  nat_literal_priv% (resFamRow 10 7)

/-- Stored row `8` of family `10`. -/
def resFam10_8 : ℕ :=
  nat_literal_priv% (resFamRow 10 8)

/-- Stored row `9` of family `10`. -/
def resFam10_9 : ℕ :=
  nat_literal_priv% (resFamRow 10 9)

/-- Stored row `10` of family `10`. -/
def resFam10_10 : ℕ :=
  nat_literal_priv% (resFamRow 10 10)

/-- Stored row `11` of family `10`. -/
def resFam10_11 : ℕ :=
  nat_literal_priv% (resFamRow 10 11)

/-- Stored row `12` of family `10`. -/
def resFam10_12 : ℕ :=
  nat_literal_priv% (resFamRow 10 12)

/-- Stored row `13` of family `10`. -/
def resFam10_13 : ℕ :=
  nat_literal_priv% (resFamRow 10 13)

/-- Stored row `14` of family `10`. -/
def resFam10_14 : ℕ :=
  nat_literal_priv% (resFamRow 10 14)

/-- Stored row `15` of family `10`. -/
def resFam10_15 : ℕ :=
  nat_literal_priv% (resFamRow 10 15)

/-- Stored row `16` of family `10`. -/
def resFam10_16 : ℕ :=
  nat_literal_priv% (resFamRow 10 16)

/-- Stored row `17` of family `10`. -/
def resFam10_17 : ℕ :=
  nat_literal_priv% (resFamRow 10 17)

/-- Stored row `18` of family `10`. -/
def resFam10_18 : ℕ :=
  nat_literal_priv% (resFamRow 10 18)

/-- Stored row `19` of family `10`. -/
def resFam10_19 : ℕ :=
  nat_literal_priv% (resFamRow 10 19)

/-- Stored row `20` of family `10`. -/
def resFam10_20 : ℕ :=
  nat_literal_priv% (resFamRow 10 20)

/-- Stored row `21` of family `10`. -/
def resFam10_21 : ℕ :=
  nat_literal_priv% (resFamRow 10 21)

/-- Stored row `22` of family `10`. -/
def resFam10_22 : ℕ :=
  nat_literal_priv% (resFamRow 10 22)

/-- Stored row `23` of family `10`. -/
def resFam10_23 : ℕ :=
  nat_literal_priv% (resFamRow 10 23)

/-- Stored row `24` of family `10`. -/
def resFam10_24 : ℕ :=
  nat_literal_priv% (resFamRow 10 24)

/-- Stored row `25` of family `10`. -/
def resFam10_25 : ℕ :=
  nat_literal_priv% (resFamRow 10 25)

/-- Stored row `26` of family `10`. -/
def resFam10_26 : ℕ :=
  nat_literal_priv% (resFamRow 10 26)

/-- Stored row `27` of family `10`. -/
def resFam10_27 : ℕ :=
  nat_literal_priv% (resFamRow 10 27)

/-- Stored row `28` of family `10`. -/
def resFam10_28 : ℕ :=
  nat_literal_priv% (resFamRow 10 28)

/-- Stored row `29` of family `10`. -/
def resFam10_29 : ℕ :=
  nat_literal_priv% (resFamRow 10 29)

/-- Stored row `30` of family `10`. -/
def resFam10_30 : ℕ :=
  nat_literal_priv% (resFamRow 10 30)

/-- Stored row `31` of family `10`. -/
def resFam10_31 : ℕ :=
  nat_literal_priv% (resFamRow 10 31)

/-- Stored row `32` of family `10`. -/
def resFam10_32 : ℕ :=
  nat_literal_priv% (resFamRow 10 32)

/-- Stored row `33` of family `10`. -/
def resFam10_33 : ℕ :=
  nat_literal_priv% (resFamRow 10 33)

/-- Stored row `34` of family `10`. -/
def resFam10_34 : ℕ :=
  nat_literal_priv% (resFamRow 10 34)

/-- Stored row `35` of family `10`. -/
def resFam10_35 : ℕ :=
  nat_literal_priv% (resFamRow 10 35)

/-- Stored row `36` of family `10`. -/
def resFam10_36 : ℕ :=
  nat_literal_priv% (resFamRow 10 36)

/-- Stored row `37` of family `10`. -/
def resFam10_37 : ℕ :=
  nat_literal_priv% (resFamRow 10 37)

/-- Stored row `38` of family `10`. -/
def resFam10_38 : ℕ :=
  nat_literal_priv% (resFamRow 10 38)

/-- Stored row `39` of family `10`. -/
def resFam10_39 : ℕ :=
  nat_literal_priv% (resFamRow 10 39)

/-- Stored row `40` of family `10`. -/
def resFam10_40 : ℕ :=
  nat_literal_priv% (resFamRow 10 40)

/-- Stored row `41` of family `10`. -/
def resFam10_41 : ℕ :=
  nat_literal_priv% (resFamRow 10 41)

/-- Stored row `42` of family `10`. -/
def resFam10_42 : ℕ :=
  nat_literal_priv% (resFamRow 10 42)

/-- Stored row `43` of family `10`. -/
def resFam10_43 : ℕ :=
  nat_literal_priv% (resFamRow 10 43)

/-- Stored row `44` of family `10`. -/
def resFam10_44 : ℕ :=
  nat_literal_priv% (resFamRow 10 44)

/-- Stored row `45` of family `10`. -/
def resFam10_45 : ℕ :=
  nat_literal_priv% (resFamRow 10 45)

/-- Stored row `46` of family `10`. -/
def resFam10_46 : ℕ :=
  nat_literal_priv% (resFamRow 10 46)

/-- Stored row `47` of family `10`. -/
def resFam10_47 : ℕ :=
  nat_literal_priv% (resFamRow 10 47)

/-- Stored row `48` of family `10`. -/
def resFam10_48 : ℕ :=
  nat_literal_priv% (resFamRow 10 48)

/-- Stored row `49` of family `10`. -/
def resFam10_49 : ℕ :=
  nat_literal_priv% (resFamRow 10 49)

/-- Stored row `50` of family `10`. -/
def resFam10_50 : ℕ :=
  nat_literal_priv% (resFamRow 10 50)

/-- Stored row `51` of family `10`. -/
def resFam10_51 : ℕ :=
  nat_literal_priv% (resFamRow 10 51)

/-- Stored row `52` of family `10`. -/
def resFam10_52 : ℕ :=
  nat_literal_priv% (resFamRow 10 52)

/-- Stored row `53` of family `10`. -/
def resFam10_53 : ℕ :=
  nat_literal_priv% (resFamRow 10 53)

/-- Stored row `54` of family `10`. -/
def resFam10_54 : ℕ :=
  nat_literal_priv% (resFamRow 10 54)

/-- Stored row `55` of family `10`. -/
def resFam10_55 : ℕ :=
  nat_literal_priv% (resFamRow 10 55)

/-- Stored row `56` of family `10`. -/
def resFam10_56 : ℕ :=
  nat_literal_priv% (resFamRow 10 56)

/-- Stored row `57` of family `10`. -/
def resFam10_57 : ℕ :=
  nat_literal_priv% (resFamRow 10 57)

/-- Stored row `58` of family `10`. -/
def resFam10_58 : ℕ :=
  nat_literal_priv% (resFamRow 10 58)

/-- Stored row `59` of family `10`. -/
def resFam10_59 : ℕ :=
  nat_literal_priv% (resFamRow 10 59)

/-- Stored row `60` of family `10`. -/
def resFam10_60 : ℕ :=
  nat_literal_priv% (resFamRow 10 60)

/-- Stored row `61` of family `10`. -/
def resFam10_61 : ℕ :=
  nat_literal_priv% (resFamRow 10 61)

/-- Stored row `62` of family `10`. -/
def resFam10_62 : ℕ :=
  nat_literal_priv% (resFamRow 10 62)

/-- Stored row `63` of family `10`. -/
def resFam10_63 : ℕ :=
  nat_literal_priv% (resFamRow 10 63)

/-- Stored row `64` of family `10`. -/
def resFam10_64 : ℕ :=
  nat_literal_priv% (resFamRow 10 64)

/-- Stored row `65` of family `10`. -/
def resFam10_65 : ℕ :=
  nat_literal_priv% (resFamRow 10 65)

/-- Stored row `66` of family `10`. -/
def resFam10_66 : ℕ :=
  nat_literal_priv% (resFamRow 10 66)

/-- Stored row `67` of family `10`. -/
def resFam10_67 : ℕ :=
  nat_literal_priv% (resFamRow 10 67)

/-- Stored row `68` of family `10`. -/
def resFam10_68 : ℕ :=
  nat_literal_priv% (resFamRow 10 68)

/-- Stored row `69` of family `10`. -/
def resFam10_69 : ℕ :=
  nat_literal_priv% (resFamRow 10 69)

/-- Stored row `70` of family `10`. -/
def resFam10_70 : ℕ :=
  nat_literal_priv% (resFamRow 10 70)

/-- Stored row `71` of family `10`. -/
def resFam10_71 : ℕ :=
  nat_literal_priv% (resFamRow 10 71)

/-- Stored row `72` of family `10`. -/
def resFam10_72 : ℕ :=
  nat_literal_priv% (resFamRow 10 72)

/-- Stored row `73` of family `10`. -/
def resFam10_73 : ℕ :=
  nat_literal_priv% (resFamRow 10 73)

/-- Stored row `74` of family `10`. -/
def resFam10_74 : ℕ :=
  nat_literal_priv% (resFamRow 10 74)

/-- Stored row `75` of family `10`. -/
def resFam10_75 : ℕ :=
  nat_literal_priv% (resFamRow 10 75)

/-- Stored row `76` of family `10`. -/
def resFam10_76 : ℕ :=
  nat_literal_priv% (resFamRow 10 76)

/-- Stored row `77` of family `10`. -/
def resFam10_77 : ℕ :=
  nat_literal_priv% (resFamRow 10 77)

/-- Stored row `78` of family `10`. -/
def resFam10_78 : ℕ :=
  nat_literal_priv% (resFamRow 10 78)

/-- Stored row `79` of family `10`. -/
def resFam10_79 : ℕ :=
  nat_literal_priv% (resFamRow 10 79)

/-- Stored row `80` of family `10`. -/
def resFam10_80 : ℕ :=
  nat_literal_priv% (resFamRow 10 80)

/-- Stored row `81` of family `10`. -/
def resFam10_81 : ℕ :=
  nat_literal_priv% (resFamRow 10 81)

/-- Stored row `82` of family `10`. -/
def resFam10_82 : ℕ :=
  nat_literal_priv% (resFamRow 10 82)

/-- Stored row `83` of family `10`. -/
def resFam10_83 : ℕ :=
  nat_literal_priv% (resFamRow 10 83)

/-- Stored row `84` of family `10`. -/
def resFam10_84 : ℕ :=
  nat_literal_priv% (resFamRow 10 84)

/-- Stored row `85` of family `10`. -/
def resFam10_85 : ℕ :=
  nat_literal_priv% (resFamRow 10 85)

/-- Stored row `86` of family `10`. -/
def resFam10_86 : ℕ :=
  nat_literal_priv% (resFamRow 10 86)

/-- Stored row `87` of family `10`. -/
def resFam10_87 : ℕ :=
  nat_literal_priv% (resFamRow 10 87)

/-- Stored row `88` of family `10`. -/
def resFam10_88 : ℕ :=
  nat_literal_priv% (resFamRow 10 88)

/-- Stored row `89` of family `10`. -/
def resFam10_89 : ℕ :=
  nat_literal_priv% (resFamRow 10 89)

/-- Stored row `90` of family `10`. -/
def resFam10_90 : ℕ :=
  nat_literal_priv% (resFamRow 10 90)

/-- Stored row `91` of family `10`. -/
def resFam10_91 : ℕ :=
  nat_literal_priv% (resFamRow 10 91)

/-- Stored row `92` of family `10`. -/
def resFam10_92 : ℕ :=
  nat_literal_priv% (resFamRow 10 92)

/-- Stored row `93` of family `10`. -/
def resFam10_93 : ℕ :=
  nat_literal_priv% (resFamRow 10 93)

/-- Stored row `94` of family `10`. -/
def resFam10_94 : ℕ :=
  nat_literal_priv% (resFamRow 10 94)

/-- Stored row `95` of family `10`. -/
def resFam10_95 : ℕ :=
  nat_literal_priv% (resFamRow 10 95)

/-- Stored row `96` of family `10`. -/
def resFam10_96 : ℕ :=
  nat_literal_priv% (resFamRow 10 96)

/-- Stored row `97` of family `10`. -/
def resFam10_97 : ℕ :=
  nat_literal_priv% (resFamRow 10 97)

/-- Stored row `98` of family `10`. -/
def resFam10_98 : ℕ :=
  nat_literal_priv% (resFamRow 10 98)

/-- Stored row `99` of family `10`. -/
def resFam10_99 : ℕ :=
  nat_literal_priv% (resFamRow 10 99)

/-- Stored row `100` of family `10`. -/
def resFam10_100 : ℕ :=
  nat_literal_priv% (resFamRow 10 100)

/-- Stored row `101` of family `10`. -/
def resFam10_101 : ℕ :=
  nat_literal_priv% (resFamRow 10 101)

/-- Stored row `102` of family `10`. -/
def resFam10_102 : ℕ :=
  nat_literal_priv% (resFamRow 10 102)

/-- Stored row `103` of family `10`. -/
def resFam10_103 : ℕ :=
  nat_literal_priv% (resFamRow 10 103)

/-- Stored row `104` of family `10`. -/
def resFam10_104 : ℕ :=
  nat_literal_priv% (resFamRow 10 104)

/-- Stored row `105` of family `10`. -/
def resFam10_105 : ℕ :=
  nat_literal_priv% (resFamRow 10 105)

/-- Stored row `106` of family `10`. -/
def resFam10_106 : ℕ :=
  nat_literal_priv% (resFamRow 10 106)

/-- Stored row `107` of family `10`. -/
def resFam10_107 : ℕ :=
  nat_literal_priv% (resFamRow 10 107)

/-- Stored row `108` of family `10`. -/
def resFam10_108 : ℕ :=
  nat_literal_priv% (resFamRow 10 108)

/-- Stored row `109` of family `10`. -/
def resFam10_109 : ℕ :=
  nat_literal_priv% (resFamRow 10 109)

/-- Stored row `110` of family `10`. -/
def resFam10_110 : ℕ :=
  nat_literal_priv% (resFamRow 10 110)

/-- Stored row `111` of family `10`. -/
def resFam10_111 : ℕ :=
  nat_literal_priv% (resFamRow 10 111)

/-- Stored row `112` of family `10`. -/
def resFam10_112 : ℕ :=
  nat_literal_priv% (resFamRow 10 112)

/-- Stored row `113` of family `10`. -/
def resFam10_113 : ℕ :=
  nat_literal_priv% (resFamRow 10 113)

/-- Stored row `114` of family `10`. -/
def resFam10_114 : ℕ :=
  nat_literal_priv% (resFamRow 10 114)

/-- Stored row `115` of family `10`. -/
def resFam10_115 : ℕ :=
  nat_literal_priv% (resFamRow 10 115)

/-- Stored row `116` of family `10`. -/
def resFam10_116 : ℕ :=
  nat_literal_priv% (resFamRow 10 116)

/-- Stored row `117` of family `10`. -/
def resFam10_117 : ℕ :=
  nat_literal_priv% (resFamRow 10 117)

/-- Stored row `118` of family `10`. -/
def resFam10_118 : ℕ :=
  nat_literal_priv% (resFamRow 10 118)

/-- Stored row `119` of family `10`. -/
def resFam10_119 : ℕ :=
  nat_literal_priv% (resFamRow 10 119)

/-- Stored row `120` of family `10`. -/
def resFam10_120 : ℕ :=
  nat_literal_priv% (resFamRow 10 120)

/-- Stored row `121` of family `10`. -/
def resFam10_121 : ℕ :=
  nat_literal_priv% (resFamRow 10 121)

/-- Stored row `122` of family `10`. -/
def resFam10_122 : ℕ :=
  nat_literal_priv% (resFamRow 10 122)

/-- Stored row `123` of family `10`. -/
def resFam10_123 : ℕ :=
  nat_literal_priv% (resFamRow 10 123)

/-- Stored row `124` of family `10`. -/
def resFam10_124 : ℕ :=
  nat_literal_priv% (resFamRow 10 124)

/-- Stored row `125` of family `10`. -/
def resFam10_125 : ℕ :=
  nat_literal_priv% (resFamRow 10 125)

/-- Stored row `126` of family `10`. -/
def resFam10_126 : ℕ :=
  nat_literal_priv% (resFamRow 10 126)

/-- Stored row `127` of family `10`. -/
def resFam10_127 : ℕ :=
  nat_literal_priv% (resFamRow 10 127)

/-- Stored row `128` of family `10`. -/
def resFam10_128 : ℕ :=
  nat_literal_priv% (resFamRow 10 128)

/-- Stored row `129` of family `10`. -/
def resFam10_129 : ℕ :=
  nat_literal_priv% (resFamRow 10 129)

/-- Stored row `130` of family `10`. -/
def resFam10_130 : ℕ :=
  nat_literal_priv% (resFamRow 10 130)

/-- Stored row `131` of family `10`. -/
def resFam10_131 : ℕ :=
  nat_literal_priv% (resFamRow 10 131)

/-- Stored row `132` of family `10`. -/
def resFam10_132 : ℕ :=
  nat_literal_priv% (resFamRow 10 132)

/-- Stored row `133` of family `10`. -/
def resFam10_133 : ℕ :=
  nat_literal_priv% (resFamRow 10 133)

/-- Stored row `134` of family `10`. -/
def resFam10_134 : ℕ :=
  nat_literal_priv% (resFamRow 10 134)

/-- Stored row `135` of family `10`. -/
def resFam10_135 : ℕ :=
  nat_literal_priv% (resFamRow 10 135)

/-- Stored row `136` of family `10`. -/
def resFam10_136 : ℕ :=
  nat_literal_priv% (resFamRow 10 136)

/-- Stored row `137` of family `10`. -/
def resFam10_137 : ℕ :=
  nat_literal_priv% (resFamRow 10 137)

/-- Stored row `138` of family `10`. -/
def resFam10_138 : ℕ :=
  nat_literal_priv% (resFamRow 10 138)

/-- Stored row `139` of family `10`. -/
def resFam10_139 : ℕ :=
  nat_literal_priv% (resFamRow 10 139)

/-- Stored row `140` of family `10`. -/
def resFam10_140 : ℕ :=
  nat_literal_priv% (resFamRow 10 140)

/-- Stored row `141` of family `10`. -/
def resFam10_141 : ℕ :=
  nat_literal_priv% (resFamRow 10 141)

/-- Stored row `142` of family `10`. -/
def resFam10_142 : ℕ :=
  nat_literal_priv% (resFamRow 10 142)

/-- Stored row `143` of family `10`. -/
def resFam10_143 : ℕ :=
  nat_literal_priv% (resFamRow 10 143)

/-- Stored row `144` of family `10`. -/
def resFam10_144 : ℕ :=
  nat_literal_priv% (resFamRow 10 144)

/-- Stored row `145` of family `10`. -/
def resFam10_145 : ℕ :=
  nat_literal_priv% (resFamRow 10 145)

/-- Stored row `146` of family `10`. -/
def resFam10_146 : ℕ :=
  nat_literal_priv% (resFamRow 10 146)

/-- Stored row `147` of family `10`. -/
def resFam10_147 : ℕ :=
  nat_literal_priv% (resFamRow 10 147)

/-- Stored row `148` of family `10`. -/
def resFam10_148 : ℕ :=
  nat_literal_priv% (resFamRow 10 148)

/-- Stored row `149` of family `10`. -/
def resFam10_149 : ℕ :=
  nat_literal_priv% (resFamRow 10 149)

/-- The stored rows of family `10` from the first. -/
def resFamList10 : List ℕ :=
  [resFam10_0, resFam10_1, resFam10_2, resFam10_3, resFam10_4, resFam10_5, resFam10_6, resFam10_7,
    resFam10_8, resFam10_9, resFam10_10, resFam10_11, resFam10_12, resFam10_13, resFam10_14,
    resFam10_15, resFam10_16, resFam10_17, resFam10_18, resFam10_19, resFam10_20, resFam10_21,
    resFam10_22, resFam10_23, resFam10_24, resFam10_25, resFam10_26, resFam10_27, resFam10_28,
    resFam10_29, resFam10_30, resFam10_31, resFam10_32, resFam10_33, resFam10_34, resFam10_35,
    resFam10_36, resFam10_37, resFam10_38, resFam10_39, resFam10_40, resFam10_41, resFam10_42,
    resFam10_43, resFam10_44, resFam10_45, resFam10_46, resFam10_47, resFam10_48, resFam10_49,
    resFam10_50, resFam10_51, resFam10_52, resFam10_53, resFam10_54, resFam10_55, resFam10_56,
    resFam10_57, resFam10_58, resFam10_59, resFam10_60, resFam10_61, resFam10_62, resFam10_63,
    resFam10_64, resFam10_65, resFam10_66, resFam10_67, resFam10_68, resFam10_69, resFam10_70,
    resFam10_71, resFam10_72, resFam10_73, resFam10_74, resFam10_75, resFam10_76, resFam10_77,
    resFam10_78, resFam10_79, resFam10_80, resFam10_81, resFam10_82, resFam10_83, resFam10_84,
    resFam10_85, resFam10_86, resFam10_87, resFam10_88, resFam10_89, resFam10_90, resFam10_91,
    resFam10_92, resFam10_93, resFam10_94, resFam10_95, resFam10_96, resFam10_97, resFam10_98,
    resFam10_99, resFam10_100, resFam10_101, resFam10_102, resFam10_103, resFam10_104,
    resFam10_105, resFam10_106, resFam10_107, resFam10_108, resFam10_109, resFam10_110,
    resFam10_111, resFam10_112, resFam10_113, resFam10_114, resFam10_115, resFam10_116,
    resFam10_117, resFam10_118, resFam10_119, resFam10_120, resFam10_121, resFam10_122,
    resFam10_123, resFam10_124, resFam10_125, resFam10_126, resFam10_127, resFam10_128,
    resFam10_129, resFam10_130, resFam10_131, resFam10_132, resFam10_133, resFam10_134,
    resFam10_135, resFam10_136, resFam10_137, resFam10_138, resFam10_139, resFam10_140,
    resFam10_141, resFam10_142, resFam10_143, resFam10_144, resFam10_145, resFam10_146,
    resFam10_147, resFam10_148, resFam10_149]

/-- The sum of the stored rows of family `10`. -/
def resFamSum10 : ℕ :=
  nat_literal_priv% (listRowSum resFamList10)

end NavierStokes.Nonuniqueness.Determinant
