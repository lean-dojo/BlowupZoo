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
# Stored angular rows of the residual kernel, family 2

The 150 packed rows `resFamRow 2 l`, `l < 150`, of family `2` (the polar derivative rows over -2μ),
computed during elaboration, their list from the first and its sum. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `2`. -/
def resFam2_0 : ℕ :=
  nat_literal_priv% (resFamRow 2 0)

/-- Stored row `1` of family `2`. -/
def resFam2_1 : ℕ :=
  nat_literal_priv% (resFamRow 2 1)

/-- Stored row `2` of family `2`. -/
def resFam2_2 : ℕ :=
  nat_literal_priv% (resFamRow 2 2)

/-- Stored row `3` of family `2`. -/
def resFam2_3 : ℕ :=
  nat_literal_priv% (resFamRow 2 3)

/-- Stored row `4` of family `2`. -/
def resFam2_4 : ℕ :=
  nat_literal_priv% (resFamRow 2 4)

/-- Stored row `5` of family `2`. -/
def resFam2_5 : ℕ :=
  nat_literal_priv% (resFamRow 2 5)

/-- Stored row `6` of family `2`. -/
def resFam2_6 : ℕ :=
  nat_literal_priv% (resFamRow 2 6)

/-- Stored row `7` of family `2`. -/
def resFam2_7 : ℕ :=
  nat_literal_priv% (resFamRow 2 7)

/-- Stored row `8` of family `2`. -/
def resFam2_8 : ℕ :=
  nat_literal_priv% (resFamRow 2 8)

/-- Stored row `9` of family `2`. -/
def resFam2_9 : ℕ :=
  nat_literal_priv% (resFamRow 2 9)

/-- Stored row `10` of family `2`. -/
def resFam2_10 : ℕ :=
  nat_literal_priv% (resFamRow 2 10)

/-- Stored row `11` of family `2`. -/
def resFam2_11 : ℕ :=
  nat_literal_priv% (resFamRow 2 11)

/-- Stored row `12` of family `2`. -/
def resFam2_12 : ℕ :=
  nat_literal_priv% (resFamRow 2 12)

/-- Stored row `13` of family `2`. -/
def resFam2_13 : ℕ :=
  nat_literal_priv% (resFamRow 2 13)

/-- Stored row `14` of family `2`. -/
def resFam2_14 : ℕ :=
  nat_literal_priv% (resFamRow 2 14)

/-- Stored row `15` of family `2`. -/
def resFam2_15 : ℕ :=
  nat_literal_priv% (resFamRow 2 15)

/-- Stored row `16` of family `2`. -/
def resFam2_16 : ℕ :=
  nat_literal_priv% (resFamRow 2 16)

/-- Stored row `17` of family `2`. -/
def resFam2_17 : ℕ :=
  nat_literal_priv% (resFamRow 2 17)

/-- Stored row `18` of family `2`. -/
def resFam2_18 : ℕ :=
  nat_literal_priv% (resFamRow 2 18)

/-- Stored row `19` of family `2`. -/
def resFam2_19 : ℕ :=
  nat_literal_priv% (resFamRow 2 19)

/-- Stored row `20` of family `2`. -/
def resFam2_20 : ℕ :=
  nat_literal_priv% (resFamRow 2 20)

/-- Stored row `21` of family `2`. -/
def resFam2_21 : ℕ :=
  nat_literal_priv% (resFamRow 2 21)

/-- Stored row `22` of family `2`. -/
def resFam2_22 : ℕ :=
  nat_literal_priv% (resFamRow 2 22)

/-- Stored row `23` of family `2`. -/
def resFam2_23 : ℕ :=
  nat_literal_priv% (resFamRow 2 23)

/-- Stored row `24` of family `2`. -/
def resFam2_24 : ℕ :=
  nat_literal_priv% (resFamRow 2 24)

/-- Stored row `25` of family `2`. -/
def resFam2_25 : ℕ :=
  nat_literal_priv% (resFamRow 2 25)

/-- Stored row `26` of family `2`. -/
def resFam2_26 : ℕ :=
  nat_literal_priv% (resFamRow 2 26)

/-- Stored row `27` of family `2`. -/
def resFam2_27 : ℕ :=
  nat_literal_priv% (resFamRow 2 27)

/-- Stored row `28` of family `2`. -/
def resFam2_28 : ℕ :=
  nat_literal_priv% (resFamRow 2 28)

/-- Stored row `29` of family `2`. -/
def resFam2_29 : ℕ :=
  nat_literal_priv% (resFamRow 2 29)

/-- Stored row `30` of family `2`. -/
def resFam2_30 : ℕ :=
  nat_literal_priv% (resFamRow 2 30)

/-- Stored row `31` of family `2`. -/
def resFam2_31 : ℕ :=
  nat_literal_priv% (resFamRow 2 31)

/-- Stored row `32` of family `2`. -/
def resFam2_32 : ℕ :=
  nat_literal_priv% (resFamRow 2 32)

/-- Stored row `33` of family `2`. -/
def resFam2_33 : ℕ :=
  nat_literal_priv% (resFamRow 2 33)

/-- Stored row `34` of family `2`. -/
def resFam2_34 : ℕ :=
  nat_literal_priv% (resFamRow 2 34)

/-- Stored row `35` of family `2`. -/
def resFam2_35 : ℕ :=
  nat_literal_priv% (resFamRow 2 35)

/-- Stored row `36` of family `2`. -/
def resFam2_36 : ℕ :=
  nat_literal_priv% (resFamRow 2 36)

/-- Stored row `37` of family `2`. -/
def resFam2_37 : ℕ :=
  nat_literal_priv% (resFamRow 2 37)

/-- Stored row `38` of family `2`. -/
def resFam2_38 : ℕ :=
  nat_literal_priv% (resFamRow 2 38)

/-- Stored row `39` of family `2`. -/
def resFam2_39 : ℕ :=
  nat_literal_priv% (resFamRow 2 39)

/-- Stored row `40` of family `2`. -/
def resFam2_40 : ℕ :=
  nat_literal_priv% (resFamRow 2 40)

/-- Stored row `41` of family `2`. -/
def resFam2_41 : ℕ :=
  nat_literal_priv% (resFamRow 2 41)

/-- Stored row `42` of family `2`. -/
def resFam2_42 : ℕ :=
  nat_literal_priv% (resFamRow 2 42)

/-- Stored row `43` of family `2`. -/
def resFam2_43 : ℕ :=
  nat_literal_priv% (resFamRow 2 43)

/-- Stored row `44` of family `2`. -/
def resFam2_44 : ℕ :=
  nat_literal_priv% (resFamRow 2 44)

/-- Stored row `45` of family `2`. -/
def resFam2_45 : ℕ :=
  nat_literal_priv% (resFamRow 2 45)

/-- Stored row `46` of family `2`. -/
def resFam2_46 : ℕ :=
  nat_literal_priv% (resFamRow 2 46)

/-- Stored row `47` of family `2`. -/
def resFam2_47 : ℕ :=
  nat_literal_priv% (resFamRow 2 47)

/-- Stored row `48` of family `2`. -/
def resFam2_48 : ℕ :=
  nat_literal_priv% (resFamRow 2 48)

/-- Stored row `49` of family `2`. -/
def resFam2_49 : ℕ :=
  nat_literal_priv% (resFamRow 2 49)

/-- Stored row `50` of family `2`. -/
def resFam2_50 : ℕ :=
  nat_literal_priv% (resFamRow 2 50)

/-- Stored row `51` of family `2`. -/
def resFam2_51 : ℕ :=
  nat_literal_priv% (resFamRow 2 51)

/-- Stored row `52` of family `2`. -/
def resFam2_52 : ℕ :=
  nat_literal_priv% (resFamRow 2 52)

/-- Stored row `53` of family `2`. -/
def resFam2_53 : ℕ :=
  nat_literal_priv% (resFamRow 2 53)

/-- Stored row `54` of family `2`. -/
def resFam2_54 : ℕ :=
  nat_literal_priv% (resFamRow 2 54)

/-- Stored row `55` of family `2`. -/
def resFam2_55 : ℕ :=
  nat_literal_priv% (resFamRow 2 55)

/-- Stored row `56` of family `2`. -/
def resFam2_56 : ℕ :=
  nat_literal_priv% (resFamRow 2 56)

/-- Stored row `57` of family `2`. -/
def resFam2_57 : ℕ :=
  nat_literal_priv% (resFamRow 2 57)

/-- Stored row `58` of family `2`. -/
def resFam2_58 : ℕ :=
  nat_literal_priv% (resFamRow 2 58)

/-- Stored row `59` of family `2`. -/
def resFam2_59 : ℕ :=
  nat_literal_priv% (resFamRow 2 59)

/-- Stored row `60` of family `2`. -/
def resFam2_60 : ℕ :=
  nat_literal_priv% (resFamRow 2 60)

/-- Stored row `61` of family `2`. -/
def resFam2_61 : ℕ :=
  nat_literal_priv% (resFamRow 2 61)

/-- Stored row `62` of family `2`. -/
def resFam2_62 : ℕ :=
  nat_literal_priv% (resFamRow 2 62)

/-- Stored row `63` of family `2`. -/
def resFam2_63 : ℕ :=
  nat_literal_priv% (resFamRow 2 63)

/-- Stored row `64` of family `2`. -/
def resFam2_64 : ℕ :=
  nat_literal_priv% (resFamRow 2 64)

/-- Stored row `65` of family `2`. -/
def resFam2_65 : ℕ :=
  nat_literal_priv% (resFamRow 2 65)

/-- Stored row `66` of family `2`. -/
def resFam2_66 : ℕ :=
  nat_literal_priv% (resFamRow 2 66)

/-- Stored row `67` of family `2`. -/
def resFam2_67 : ℕ :=
  nat_literal_priv% (resFamRow 2 67)

/-- Stored row `68` of family `2`. -/
def resFam2_68 : ℕ :=
  nat_literal_priv% (resFamRow 2 68)

/-- Stored row `69` of family `2`. -/
def resFam2_69 : ℕ :=
  nat_literal_priv% (resFamRow 2 69)

/-- Stored row `70` of family `2`. -/
def resFam2_70 : ℕ :=
  nat_literal_priv% (resFamRow 2 70)

/-- Stored row `71` of family `2`. -/
def resFam2_71 : ℕ :=
  nat_literal_priv% (resFamRow 2 71)

/-- Stored row `72` of family `2`. -/
def resFam2_72 : ℕ :=
  nat_literal_priv% (resFamRow 2 72)

/-- Stored row `73` of family `2`. -/
def resFam2_73 : ℕ :=
  nat_literal_priv% (resFamRow 2 73)

/-- Stored row `74` of family `2`. -/
def resFam2_74 : ℕ :=
  nat_literal_priv% (resFamRow 2 74)

/-- Stored row `75` of family `2`. -/
def resFam2_75 : ℕ :=
  nat_literal_priv% (resFamRow 2 75)

/-- Stored row `76` of family `2`. -/
def resFam2_76 : ℕ :=
  nat_literal_priv% (resFamRow 2 76)

/-- Stored row `77` of family `2`. -/
def resFam2_77 : ℕ :=
  nat_literal_priv% (resFamRow 2 77)

/-- Stored row `78` of family `2`. -/
def resFam2_78 : ℕ :=
  nat_literal_priv% (resFamRow 2 78)

/-- Stored row `79` of family `2`. -/
def resFam2_79 : ℕ :=
  nat_literal_priv% (resFamRow 2 79)

/-- Stored row `80` of family `2`. -/
def resFam2_80 : ℕ :=
  nat_literal_priv% (resFamRow 2 80)

/-- Stored row `81` of family `2`. -/
def resFam2_81 : ℕ :=
  nat_literal_priv% (resFamRow 2 81)

/-- Stored row `82` of family `2`. -/
def resFam2_82 : ℕ :=
  nat_literal_priv% (resFamRow 2 82)

/-- Stored row `83` of family `2`. -/
def resFam2_83 : ℕ :=
  nat_literal_priv% (resFamRow 2 83)

/-- Stored row `84` of family `2`. -/
def resFam2_84 : ℕ :=
  nat_literal_priv% (resFamRow 2 84)

/-- Stored row `85` of family `2`. -/
def resFam2_85 : ℕ :=
  nat_literal_priv% (resFamRow 2 85)

/-- Stored row `86` of family `2`. -/
def resFam2_86 : ℕ :=
  nat_literal_priv% (resFamRow 2 86)

/-- Stored row `87` of family `2`. -/
def resFam2_87 : ℕ :=
  nat_literal_priv% (resFamRow 2 87)

/-- Stored row `88` of family `2`. -/
def resFam2_88 : ℕ :=
  nat_literal_priv% (resFamRow 2 88)

/-- Stored row `89` of family `2`. -/
def resFam2_89 : ℕ :=
  nat_literal_priv% (resFamRow 2 89)

/-- Stored row `90` of family `2`. -/
def resFam2_90 : ℕ :=
  nat_literal_priv% (resFamRow 2 90)

/-- Stored row `91` of family `2`. -/
def resFam2_91 : ℕ :=
  nat_literal_priv% (resFamRow 2 91)

/-- Stored row `92` of family `2`. -/
def resFam2_92 : ℕ :=
  nat_literal_priv% (resFamRow 2 92)

/-- Stored row `93` of family `2`. -/
def resFam2_93 : ℕ :=
  nat_literal_priv% (resFamRow 2 93)

/-- Stored row `94` of family `2`. -/
def resFam2_94 : ℕ :=
  nat_literal_priv% (resFamRow 2 94)

/-- Stored row `95` of family `2`. -/
def resFam2_95 : ℕ :=
  nat_literal_priv% (resFamRow 2 95)

/-- Stored row `96` of family `2`. -/
def resFam2_96 : ℕ :=
  nat_literal_priv% (resFamRow 2 96)

/-- Stored row `97` of family `2`. -/
def resFam2_97 : ℕ :=
  nat_literal_priv% (resFamRow 2 97)

/-- Stored row `98` of family `2`. -/
def resFam2_98 : ℕ :=
  nat_literal_priv% (resFamRow 2 98)

/-- Stored row `99` of family `2`. -/
def resFam2_99 : ℕ :=
  nat_literal_priv% (resFamRow 2 99)

/-- Stored row `100` of family `2`. -/
def resFam2_100 : ℕ :=
  nat_literal_priv% (resFamRow 2 100)

/-- Stored row `101` of family `2`. -/
def resFam2_101 : ℕ :=
  nat_literal_priv% (resFamRow 2 101)

/-- Stored row `102` of family `2`. -/
def resFam2_102 : ℕ :=
  nat_literal_priv% (resFamRow 2 102)

/-- Stored row `103` of family `2`. -/
def resFam2_103 : ℕ :=
  nat_literal_priv% (resFamRow 2 103)

/-- Stored row `104` of family `2`. -/
def resFam2_104 : ℕ :=
  nat_literal_priv% (resFamRow 2 104)

/-- Stored row `105` of family `2`. -/
def resFam2_105 : ℕ :=
  nat_literal_priv% (resFamRow 2 105)

/-- Stored row `106` of family `2`. -/
def resFam2_106 : ℕ :=
  nat_literal_priv% (resFamRow 2 106)

/-- Stored row `107` of family `2`. -/
def resFam2_107 : ℕ :=
  nat_literal_priv% (resFamRow 2 107)

/-- Stored row `108` of family `2`. -/
def resFam2_108 : ℕ :=
  nat_literal_priv% (resFamRow 2 108)

/-- Stored row `109` of family `2`. -/
def resFam2_109 : ℕ :=
  nat_literal_priv% (resFamRow 2 109)

/-- Stored row `110` of family `2`. -/
def resFam2_110 : ℕ :=
  nat_literal_priv% (resFamRow 2 110)

/-- Stored row `111` of family `2`. -/
def resFam2_111 : ℕ :=
  nat_literal_priv% (resFamRow 2 111)

/-- Stored row `112` of family `2`. -/
def resFam2_112 : ℕ :=
  nat_literal_priv% (resFamRow 2 112)

/-- Stored row `113` of family `2`. -/
def resFam2_113 : ℕ :=
  nat_literal_priv% (resFamRow 2 113)

/-- Stored row `114` of family `2`. -/
def resFam2_114 : ℕ :=
  nat_literal_priv% (resFamRow 2 114)

/-- Stored row `115` of family `2`. -/
def resFam2_115 : ℕ :=
  nat_literal_priv% (resFamRow 2 115)

/-- Stored row `116` of family `2`. -/
def resFam2_116 : ℕ :=
  nat_literal_priv% (resFamRow 2 116)

/-- Stored row `117` of family `2`. -/
def resFam2_117 : ℕ :=
  nat_literal_priv% (resFamRow 2 117)

/-- Stored row `118` of family `2`. -/
def resFam2_118 : ℕ :=
  nat_literal_priv% (resFamRow 2 118)

/-- Stored row `119` of family `2`. -/
def resFam2_119 : ℕ :=
  nat_literal_priv% (resFamRow 2 119)

/-- Stored row `120` of family `2`. -/
def resFam2_120 : ℕ :=
  nat_literal_priv% (resFamRow 2 120)

/-- Stored row `121` of family `2`. -/
def resFam2_121 : ℕ :=
  nat_literal_priv% (resFamRow 2 121)

/-- Stored row `122` of family `2`. -/
def resFam2_122 : ℕ :=
  nat_literal_priv% (resFamRow 2 122)

/-- Stored row `123` of family `2`. -/
def resFam2_123 : ℕ :=
  nat_literal_priv% (resFamRow 2 123)

/-- Stored row `124` of family `2`. -/
def resFam2_124 : ℕ :=
  nat_literal_priv% (resFamRow 2 124)

/-- Stored row `125` of family `2`. -/
def resFam2_125 : ℕ :=
  nat_literal_priv% (resFamRow 2 125)

/-- Stored row `126` of family `2`. -/
def resFam2_126 : ℕ :=
  nat_literal_priv% (resFamRow 2 126)

/-- Stored row `127` of family `2`. -/
def resFam2_127 : ℕ :=
  nat_literal_priv% (resFamRow 2 127)

/-- Stored row `128` of family `2`. -/
def resFam2_128 : ℕ :=
  nat_literal_priv% (resFamRow 2 128)

/-- Stored row `129` of family `2`. -/
def resFam2_129 : ℕ :=
  nat_literal_priv% (resFamRow 2 129)

/-- Stored row `130` of family `2`. -/
def resFam2_130 : ℕ :=
  nat_literal_priv% (resFamRow 2 130)

/-- Stored row `131` of family `2`. -/
def resFam2_131 : ℕ :=
  nat_literal_priv% (resFamRow 2 131)

/-- Stored row `132` of family `2`. -/
def resFam2_132 : ℕ :=
  nat_literal_priv% (resFamRow 2 132)

/-- Stored row `133` of family `2`. -/
def resFam2_133 : ℕ :=
  nat_literal_priv% (resFamRow 2 133)

/-- Stored row `134` of family `2`. -/
def resFam2_134 : ℕ :=
  nat_literal_priv% (resFamRow 2 134)

/-- Stored row `135` of family `2`. -/
def resFam2_135 : ℕ :=
  nat_literal_priv% (resFamRow 2 135)

/-- Stored row `136` of family `2`. -/
def resFam2_136 : ℕ :=
  nat_literal_priv% (resFamRow 2 136)

/-- Stored row `137` of family `2`. -/
def resFam2_137 : ℕ :=
  nat_literal_priv% (resFamRow 2 137)

/-- Stored row `138` of family `2`. -/
def resFam2_138 : ℕ :=
  nat_literal_priv% (resFamRow 2 138)

/-- Stored row `139` of family `2`. -/
def resFam2_139 : ℕ :=
  nat_literal_priv% (resFamRow 2 139)

/-- Stored row `140` of family `2`. -/
def resFam2_140 : ℕ :=
  nat_literal_priv% (resFamRow 2 140)

/-- Stored row `141` of family `2`. -/
def resFam2_141 : ℕ :=
  nat_literal_priv% (resFamRow 2 141)

/-- Stored row `142` of family `2`. -/
def resFam2_142 : ℕ :=
  nat_literal_priv% (resFamRow 2 142)

/-- Stored row `143` of family `2`. -/
def resFam2_143 : ℕ :=
  nat_literal_priv% (resFamRow 2 143)

/-- Stored row `144` of family `2`. -/
def resFam2_144 : ℕ :=
  nat_literal_priv% (resFamRow 2 144)

/-- Stored row `145` of family `2`. -/
def resFam2_145 : ℕ :=
  nat_literal_priv% (resFamRow 2 145)

/-- Stored row `146` of family `2`. -/
def resFam2_146 : ℕ :=
  nat_literal_priv% (resFamRow 2 146)

/-- Stored row `147` of family `2`. -/
def resFam2_147 : ℕ :=
  nat_literal_priv% (resFamRow 2 147)

/-- Stored row `148` of family `2`. -/
def resFam2_148 : ℕ :=
  nat_literal_priv% (resFamRow 2 148)

/-- Stored row `149` of family `2`. -/
def resFam2_149 : ℕ :=
  nat_literal_priv% (resFamRow 2 149)

/-- The stored rows of family `2` from the first. -/
def resFamList2 : List ℕ :=
  [resFam2_0, resFam2_1, resFam2_2, resFam2_3, resFam2_4, resFam2_5, resFam2_6, resFam2_7,
    resFam2_8, resFam2_9, resFam2_10, resFam2_11, resFam2_12, resFam2_13, resFam2_14, resFam2_15,
    resFam2_16, resFam2_17, resFam2_18, resFam2_19, resFam2_20, resFam2_21, resFam2_22, resFam2_23,
    resFam2_24, resFam2_25, resFam2_26, resFam2_27, resFam2_28, resFam2_29, resFam2_30, resFam2_31,
    resFam2_32, resFam2_33, resFam2_34, resFam2_35, resFam2_36, resFam2_37, resFam2_38, resFam2_39,
    resFam2_40, resFam2_41, resFam2_42, resFam2_43, resFam2_44, resFam2_45, resFam2_46, resFam2_47,
    resFam2_48, resFam2_49, resFam2_50, resFam2_51, resFam2_52, resFam2_53, resFam2_54, resFam2_55,
    resFam2_56, resFam2_57, resFam2_58, resFam2_59, resFam2_60, resFam2_61, resFam2_62, resFam2_63,
    resFam2_64, resFam2_65, resFam2_66, resFam2_67, resFam2_68, resFam2_69, resFam2_70, resFam2_71,
    resFam2_72, resFam2_73, resFam2_74, resFam2_75, resFam2_76, resFam2_77, resFam2_78, resFam2_79,
    resFam2_80, resFam2_81, resFam2_82, resFam2_83, resFam2_84, resFam2_85, resFam2_86, resFam2_87,
    resFam2_88, resFam2_89, resFam2_90, resFam2_91, resFam2_92, resFam2_93, resFam2_94, resFam2_95,
    resFam2_96, resFam2_97, resFam2_98, resFam2_99, resFam2_100, resFam2_101, resFam2_102,
    resFam2_103, resFam2_104, resFam2_105, resFam2_106, resFam2_107, resFam2_108, resFam2_109,
    resFam2_110, resFam2_111, resFam2_112, resFam2_113, resFam2_114, resFam2_115, resFam2_116,
    resFam2_117, resFam2_118, resFam2_119, resFam2_120, resFam2_121, resFam2_122, resFam2_123,
    resFam2_124, resFam2_125, resFam2_126, resFam2_127, resFam2_128, resFam2_129, resFam2_130,
    resFam2_131, resFam2_132, resFam2_133, resFam2_134, resFam2_135, resFam2_136, resFam2_137,
    resFam2_138, resFam2_139, resFam2_140, resFam2_141, resFam2_142, resFam2_143, resFam2_144,
    resFam2_145, resFam2_146, resFam2_147, resFam2_148, resFam2_149]

/-- The sum of the stored rows of family `2`. -/
def resFamSum2 : ℕ :=
  nat_literal_priv% (listRowSum resFamList2)

end NavierStokes.Nonuniqueness.Determinant
