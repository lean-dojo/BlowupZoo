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
# Stored angular rows of the residual kernel, family 17

The 150 packed rows `resFamRow 17 l`, `l < 150`, of family `17` (the profile swirl quotients),
computed during elaboration, their list from the first and its sum. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `17`. -/
def resFam17_0 : ℕ :=
  nat_literal_priv% (resFamRow 17 0)

/-- Stored row `1` of family `17`. -/
def resFam17_1 : ℕ :=
  nat_literal_priv% (resFamRow 17 1)

/-- Stored row `2` of family `17`. -/
def resFam17_2 : ℕ :=
  nat_literal_priv% (resFamRow 17 2)

/-- Stored row `3` of family `17`. -/
def resFam17_3 : ℕ :=
  nat_literal_priv% (resFamRow 17 3)

/-- Stored row `4` of family `17`. -/
def resFam17_4 : ℕ :=
  nat_literal_priv% (resFamRow 17 4)

/-- Stored row `5` of family `17`. -/
def resFam17_5 : ℕ :=
  nat_literal_priv% (resFamRow 17 5)

/-- Stored row `6` of family `17`. -/
def resFam17_6 : ℕ :=
  nat_literal_priv% (resFamRow 17 6)

/-- Stored row `7` of family `17`. -/
def resFam17_7 : ℕ :=
  nat_literal_priv% (resFamRow 17 7)

/-- Stored row `8` of family `17`. -/
def resFam17_8 : ℕ :=
  nat_literal_priv% (resFamRow 17 8)

/-- Stored row `9` of family `17`. -/
def resFam17_9 : ℕ :=
  nat_literal_priv% (resFamRow 17 9)

/-- Stored row `10` of family `17`. -/
def resFam17_10 : ℕ :=
  nat_literal_priv% (resFamRow 17 10)

/-- Stored row `11` of family `17`. -/
def resFam17_11 : ℕ :=
  nat_literal_priv% (resFamRow 17 11)

/-- Stored row `12` of family `17`. -/
def resFam17_12 : ℕ :=
  nat_literal_priv% (resFamRow 17 12)

/-- Stored row `13` of family `17`. -/
def resFam17_13 : ℕ :=
  nat_literal_priv% (resFamRow 17 13)

/-- Stored row `14` of family `17`. -/
def resFam17_14 : ℕ :=
  nat_literal_priv% (resFamRow 17 14)

/-- Stored row `15` of family `17`. -/
def resFam17_15 : ℕ :=
  nat_literal_priv% (resFamRow 17 15)

/-- Stored row `16` of family `17`. -/
def resFam17_16 : ℕ :=
  nat_literal_priv% (resFamRow 17 16)

/-- Stored row `17` of family `17`. -/
def resFam17_17 : ℕ :=
  nat_literal_priv% (resFamRow 17 17)

/-- Stored row `18` of family `17`. -/
def resFam17_18 : ℕ :=
  nat_literal_priv% (resFamRow 17 18)

/-- Stored row `19` of family `17`. -/
def resFam17_19 : ℕ :=
  nat_literal_priv% (resFamRow 17 19)

/-- Stored row `20` of family `17`. -/
def resFam17_20 : ℕ :=
  nat_literal_priv% (resFamRow 17 20)

/-- Stored row `21` of family `17`. -/
def resFam17_21 : ℕ :=
  nat_literal_priv% (resFamRow 17 21)

/-- Stored row `22` of family `17`. -/
def resFam17_22 : ℕ :=
  nat_literal_priv% (resFamRow 17 22)

/-- Stored row `23` of family `17`. -/
def resFam17_23 : ℕ :=
  nat_literal_priv% (resFamRow 17 23)

/-- Stored row `24` of family `17`. -/
def resFam17_24 : ℕ :=
  nat_literal_priv% (resFamRow 17 24)

/-- Stored row `25` of family `17`. -/
def resFam17_25 : ℕ :=
  nat_literal_priv% (resFamRow 17 25)

/-- Stored row `26` of family `17`. -/
def resFam17_26 : ℕ :=
  nat_literal_priv% (resFamRow 17 26)

/-- Stored row `27` of family `17`. -/
def resFam17_27 : ℕ :=
  nat_literal_priv% (resFamRow 17 27)

/-- Stored row `28` of family `17`. -/
def resFam17_28 : ℕ :=
  nat_literal_priv% (resFamRow 17 28)

/-- Stored row `29` of family `17`. -/
def resFam17_29 : ℕ :=
  nat_literal_priv% (resFamRow 17 29)

/-- Stored row `30` of family `17`. -/
def resFam17_30 : ℕ :=
  nat_literal_priv% (resFamRow 17 30)

/-- Stored row `31` of family `17`. -/
def resFam17_31 : ℕ :=
  nat_literal_priv% (resFamRow 17 31)

/-- Stored row `32` of family `17`. -/
def resFam17_32 : ℕ :=
  nat_literal_priv% (resFamRow 17 32)

/-- Stored row `33` of family `17`. -/
def resFam17_33 : ℕ :=
  nat_literal_priv% (resFamRow 17 33)

/-- Stored row `34` of family `17`. -/
def resFam17_34 : ℕ :=
  nat_literal_priv% (resFamRow 17 34)

/-- Stored row `35` of family `17`. -/
def resFam17_35 : ℕ :=
  nat_literal_priv% (resFamRow 17 35)

/-- Stored row `36` of family `17`. -/
def resFam17_36 : ℕ :=
  nat_literal_priv% (resFamRow 17 36)

/-- Stored row `37` of family `17`. -/
def resFam17_37 : ℕ :=
  nat_literal_priv% (resFamRow 17 37)

/-- Stored row `38` of family `17`. -/
def resFam17_38 : ℕ :=
  nat_literal_priv% (resFamRow 17 38)

/-- Stored row `39` of family `17`. -/
def resFam17_39 : ℕ :=
  nat_literal_priv% (resFamRow 17 39)

/-- Stored row `40` of family `17`. -/
def resFam17_40 : ℕ :=
  nat_literal_priv% (resFamRow 17 40)

/-- Stored row `41` of family `17`. -/
def resFam17_41 : ℕ :=
  nat_literal_priv% (resFamRow 17 41)

/-- Stored row `42` of family `17`. -/
def resFam17_42 : ℕ :=
  nat_literal_priv% (resFamRow 17 42)

/-- Stored row `43` of family `17`. -/
def resFam17_43 : ℕ :=
  nat_literal_priv% (resFamRow 17 43)

/-- Stored row `44` of family `17`. -/
def resFam17_44 : ℕ :=
  nat_literal_priv% (resFamRow 17 44)

/-- Stored row `45` of family `17`. -/
def resFam17_45 : ℕ :=
  nat_literal_priv% (resFamRow 17 45)

/-- Stored row `46` of family `17`. -/
def resFam17_46 : ℕ :=
  nat_literal_priv% (resFamRow 17 46)

/-- Stored row `47` of family `17`. -/
def resFam17_47 : ℕ :=
  nat_literal_priv% (resFamRow 17 47)

/-- Stored row `48` of family `17`. -/
def resFam17_48 : ℕ :=
  nat_literal_priv% (resFamRow 17 48)

/-- Stored row `49` of family `17`. -/
def resFam17_49 : ℕ :=
  nat_literal_priv% (resFamRow 17 49)

/-- Stored row `50` of family `17`. -/
def resFam17_50 : ℕ :=
  nat_literal_priv% (resFamRow 17 50)

/-- Stored row `51` of family `17`. -/
def resFam17_51 : ℕ :=
  nat_literal_priv% (resFamRow 17 51)

/-- Stored row `52` of family `17`. -/
def resFam17_52 : ℕ :=
  nat_literal_priv% (resFamRow 17 52)

/-- Stored row `53` of family `17`. -/
def resFam17_53 : ℕ :=
  nat_literal_priv% (resFamRow 17 53)

/-- Stored row `54` of family `17`. -/
def resFam17_54 : ℕ :=
  nat_literal_priv% (resFamRow 17 54)

/-- Stored row `55` of family `17`. -/
def resFam17_55 : ℕ :=
  nat_literal_priv% (resFamRow 17 55)

/-- Stored row `56` of family `17`. -/
def resFam17_56 : ℕ :=
  nat_literal_priv% (resFamRow 17 56)

/-- Stored row `57` of family `17`. -/
def resFam17_57 : ℕ :=
  nat_literal_priv% (resFamRow 17 57)

/-- Stored row `58` of family `17`. -/
def resFam17_58 : ℕ :=
  nat_literal_priv% (resFamRow 17 58)

/-- Stored row `59` of family `17`. -/
def resFam17_59 : ℕ :=
  nat_literal_priv% (resFamRow 17 59)

/-- Stored row `60` of family `17`. -/
def resFam17_60 : ℕ :=
  nat_literal_priv% (resFamRow 17 60)

/-- Stored row `61` of family `17`. -/
def resFam17_61 : ℕ :=
  nat_literal_priv% (resFamRow 17 61)

/-- Stored row `62` of family `17`. -/
def resFam17_62 : ℕ :=
  nat_literal_priv% (resFamRow 17 62)

/-- Stored row `63` of family `17`. -/
def resFam17_63 : ℕ :=
  nat_literal_priv% (resFamRow 17 63)

/-- Stored row `64` of family `17`. -/
def resFam17_64 : ℕ :=
  nat_literal_priv% (resFamRow 17 64)

/-- Stored row `65` of family `17`. -/
def resFam17_65 : ℕ :=
  nat_literal_priv% (resFamRow 17 65)

/-- Stored row `66` of family `17`. -/
def resFam17_66 : ℕ :=
  nat_literal_priv% (resFamRow 17 66)

/-- Stored row `67` of family `17`. -/
def resFam17_67 : ℕ :=
  nat_literal_priv% (resFamRow 17 67)

/-- Stored row `68` of family `17`. -/
def resFam17_68 : ℕ :=
  nat_literal_priv% (resFamRow 17 68)

/-- Stored row `69` of family `17`. -/
def resFam17_69 : ℕ :=
  nat_literal_priv% (resFamRow 17 69)

/-- Stored row `70` of family `17`. -/
def resFam17_70 : ℕ :=
  nat_literal_priv% (resFamRow 17 70)

/-- Stored row `71` of family `17`. -/
def resFam17_71 : ℕ :=
  nat_literal_priv% (resFamRow 17 71)

/-- Stored row `72` of family `17`. -/
def resFam17_72 : ℕ :=
  nat_literal_priv% (resFamRow 17 72)

/-- Stored row `73` of family `17`. -/
def resFam17_73 : ℕ :=
  nat_literal_priv% (resFamRow 17 73)

/-- Stored row `74` of family `17`. -/
def resFam17_74 : ℕ :=
  nat_literal_priv% (resFamRow 17 74)

/-- Stored row `75` of family `17`. -/
def resFam17_75 : ℕ :=
  nat_literal_priv% (resFamRow 17 75)

/-- Stored row `76` of family `17`. -/
def resFam17_76 : ℕ :=
  nat_literal_priv% (resFamRow 17 76)

/-- Stored row `77` of family `17`. -/
def resFam17_77 : ℕ :=
  nat_literal_priv% (resFamRow 17 77)

/-- Stored row `78` of family `17`. -/
def resFam17_78 : ℕ :=
  nat_literal_priv% (resFamRow 17 78)

/-- Stored row `79` of family `17`. -/
def resFam17_79 : ℕ :=
  nat_literal_priv% (resFamRow 17 79)

/-- Stored row `80` of family `17`. -/
def resFam17_80 : ℕ :=
  nat_literal_priv% (resFamRow 17 80)

/-- Stored row `81` of family `17`. -/
def resFam17_81 : ℕ :=
  nat_literal_priv% (resFamRow 17 81)

/-- Stored row `82` of family `17`. -/
def resFam17_82 : ℕ :=
  nat_literal_priv% (resFamRow 17 82)

/-- Stored row `83` of family `17`. -/
def resFam17_83 : ℕ :=
  nat_literal_priv% (resFamRow 17 83)

/-- Stored row `84` of family `17`. -/
def resFam17_84 : ℕ :=
  nat_literal_priv% (resFamRow 17 84)

/-- Stored row `85` of family `17`. -/
def resFam17_85 : ℕ :=
  nat_literal_priv% (resFamRow 17 85)

/-- Stored row `86` of family `17`. -/
def resFam17_86 : ℕ :=
  nat_literal_priv% (resFamRow 17 86)

/-- Stored row `87` of family `17`. -/
def resFam17_87 : ℕ :=
  nat_literal_priv% (resFamRow 17 87)

/-- Stored row `88` of family `17`. -/
def resFam17_88 : ℕ :=
  nat_literal_priv% (resFamRow 17 88)

/-- Stored row `89` of family `17`. -/
def resFam17_89 : ℕ :=
  nat_literal_priv% (resFamRow 17 89)

/-- Stored row `90` of family `17`. -/
def resFam17_90 : ℕ :=
  nat_literal_priv% (resFamRow 17 90)

/-- Stored row `91` of family `17`. -/
def resFam17_91 : ℕ :=
  nat_literal_priv% (resFamRow 17 91)

/-- Stored row `92` of family `17`. -/
def resFam17_92 : ℕ :=
  nat_literal_priv% (resFamRow 17 92)

/-- Stored row `93` of family `17`. -/
def resFam17_93 : ℕ :=
  nat_literal_priv% (resFamRow 17 93)

/-- Stored row `94` of family `17`. -/
def resFam17_94 : ℕ :=
  nat_literal_priv% (resFamRow 17 94)

/-- Stored row `95` of family `17`. -/
def resFam17_95 : ℕ :=
  nat_literal_priv% (resFamRow 17 95)

/-- Stored row `96` of family `17`. -/
def resFam17_96 : ℕ :=
  nat_literal_priv% (resFamRow 17 96)

/-- Stored row `97` of family `17`. -/
def resFam17_97 : ℕ :=
  nat_literal_priv% (resFamRow 17 97)

/-- Stored row `98` of family `17`. -/
def resFam17_98 : ℕ :=
  nat_literal_priv% (resFamRow 17 98)

/-- Stored row `99` of family `17`. -/
def resFam17_99 : ℕ :=
  nat_literal_priv% (resFamRow 17 99)

/-- Stored row `100` of family `17`. -/
def resFam17_100 : ℕ :=
  nat_literal_priv% (resFamRow 17 100)

/-- Stored row `101` of family `17`. -/
def resFam17_101 : ℕ :=
  nat_literal_priv% (resFamRow 17 101)

/-- Stored row `102` of family `17`. -/
def resFam17_102 : ℕ :=
  nat_literal_priv% (resFamRow 17 102)

/-- Stored row `103` of family `17`. -/
def resFam17_103 : ℕ :=
  nat_literal_priv% (resFamRow 17 103)

/-- Stored row `104` of family `17`. -/
def resFam17_104 : ℕ :=
  nat_literal_priv% (resFamRow 17 104)

/-- Stored row `105` of family `17`. -/
def resFam17_105 : ℕ :=
  nat_literal_priv% (resFamRow 17 105)

/-- Stored row `106` of family `17`. -/
def resFam17_106 : ℕ :=
  nat_literal_priv% (resFamRow 17 106)

/-- Stored row `107` of family `17`. -/
def resFam17_107 : ℕ :=
  nat_literal_priv% (resFamRow 17 107)

/-- Stored row `108` of family `17`. -/
def resFam17_108 : ℕ :=
  nat_literal_priv% (resFamRow 17 108)

/-- Stored row `109` of family `17`. -/
def resFam17_109 : ℕ :=
  nat_literal_priv% (resFamRow 17 109)

/-- Stored row `110` of family `17`. -/
def resFam17_110 : ℕ :=
  nat_literal_priv% (resFamRow 17 110)

/-- Stored row `111` of family `17`. -/
def resFam17_111 : ℕ :=
  nat_literal_priv% (resFamRow 17 111)

/-- Stored row `112` of family `17`. -/
def resFam17_112 : ℕ :=
  nat_literal_priv% (resFamRow 17 112)

/-- Stored row `113` of family `17`. -/
def resFam17_113 : ℕ :=
  nat_literal_priv% (resFamRow 17 113)

/-- Stored row `114` of family `17`. -/
def resFam17_114 : ℕ :=
  nat_literal_priv% (resFamRow 17 114)

/-- Stored row `115` of family `17`. -/
def resFam17_115 : ℕ :=
  nat_literal_priv% (resFamRow 17 115)

/-- Stored row `116` of family `17`. -/
def resFam17_116 : ℕ :=
  nat_literal_priv% (resFamRow 17 116)

/-- Stored row `117` of family `17`. -/
def resFam17_117 : ℕ :=
  nat_literal_priv% (resFamRow 17 117)

/-- Stored row `118` of family `17`. -/
def resFam17_118 : ℕ :=
  nat_literal_priv% (resFamRow 17 118)

/-- Stored row `119` of family `17`. -/
def resFam17_119 : ℕ :=
  nat_literal_priv% (resFamRow 17 119)

/-- Stored row `120` of family `17`. -/
def resFam17_120 : ℕ :=
  nat_literal_priv% (resFamRow 17 120)

/-- Stored row `121` of family `17`. -/
def resFam17_121 : ℕ :=
  nat_literal_priv% (resFamRow 17 121)

/-- Stored row `122` of family `17`. -/
def resFam17_122 : ℕ :=
  nat_literal_priv% (resFamRow 17 122)

/-- Stored row `123` of family `17`. -/
def resFam17_123 : ℕ :=
  nat_literal_priv% (resFamRow 17 123)

/-- Stored row `124` of family `17`. -/
def resFam17_124 : ℕ :=
  nat_literal_priv% (resFamRow 17 124)

/-- Stored row `125` of family `17`. -/
def resFam17_125 : ℕ :=
  nat_literal_priv% (resFamRow 17 125)

/-- Stored row `126` of family `17`. -/
def resFam17_126 : ℕ :=
  nat_literal_priv% (resFamRow 17 126)

/-- Stored row `127` of family `17`. -/
def resFam17_127 : ℕ :=
  nat_literal_priv% (resFamRow 17 127)

/-- Stored row `128` of family `17`. -/
def resFam17_128 : ℕ :=
  nat_literal_priv% (resFamRow 17 128)

/-- Stored row `129` of family `17`. -/
def resFam17_129 : ℕ :=
  nat_literal_priv% (resFamRow 17 129)

/-- Stored row `130` of family `17`. -/
def resFam17_130 : ℕ :=
  nat_literal_priv% (resFamRow 17 130)

/-- Stored row `131` of family `17`. -/
def resFam17_131 : ℕ :=
  nat_literal_priv% (resFamRow 17 131)

/-- Stored row `132` of family `17`. -/
def resFam17_132 : ℕ :=
  nat_literal_priv% (resFamRow 17 132)

/-- Stored row `133` of family `17`. -/
def resFam17_133 : ℕ :=
  nat_literal_priv% (resFamRow 17 133)

/-- Stored row `134` of family `17`. -/
def resFam17_134 : ℕ :=
  nat_literal_priv% (resFamRow 17 134)

/-- Stored row `135` of family `17`. -/
def resFam17_135 : ℕ :=
  nat_literal_priv% (resFamRow 17 135)

/-- Stored row `136` of family `17`. -/
def resFam17_136 : ℕ :=
  nat_literal_priv% (resFamRow 17 136)

/-- Stored row `137` of family `17`. -/
def resFam17_137 : ℕ :=
  nat_literal_priv% (resFamRow 17 137)

/-- Stored row `138` of family `17`. -/
def resFam17_138 : ℕ :=
  nat_literal_priv% (resFamRow 17 138)

/-- Stored row `139` of family `17`. -/
def resFam17_139 : ℕ :=
  nat_literal_priv% (resFamRow 17 139)

/-- Stored row `140` of family `17`. -/
def resFam17_140 : ℕ :=
  nat_literal_priv% (resFamRow 17 140)

/-- Stored row `141` of family `17`. -/
def resFam17_141 : ℕ :=
  nat_literal_priv% (resFamRow 17 141)

/-- Stored row `142` of family `17`. -/
def resFam17_142 : ℕ :=
  nat_literal_priv% (resFamRow 17 142)

/-- Stored row `143` of family `17`. -/
def resFam17_143 : ℕ :=
  nat_literal_priv% (resFamRow 17 143)

/-- Stored row `144` of family `17`. -/
def resFam17_144 : ℕ :=
  nat_literal_priv% (resFamRow 17 144)

/-- Stored row `145` of family `17`. -/
def resFam17_145 : ℕ :=
  nat_literal_priv% (resFamRow 17 145)

/-- Stored row `146` of family `17`. -/
def resFam17_146 : ℕ :=
  nat_literal_priv% (resFamRow 17 146)

/-- Stored row `147` of family `17`. -/
def resFam17_147 : ℕ :=
  nat_literal_priv% (resFamRow 17 147)

/-- Stored row `148` of family `17`. -/
def resFam17_148 : ℕ :=
  nat_literal_priv% (resFamRow 17 148)

/-- Stored row `149` of family `17`. -/
def resFam17_149 : ℕ :=
  nat_literal_priv% (resFamRow 17 149)

/-- The stored rows of family `17` from the first. -/
def resFamList17 : List ℕ :=
  [resFam17_0, resFam17_1, resFam17_2, resFam17_3, resFam17_4, resFam17_5, resFam17_6, resFam17_7,
    resFam17_8, resFam17_9, resFam17_10, resFam17_11, resFam17_12, resFam17_13, resFam17_14,
    resFam17_15, resFam17_16, resFam17_17, resFam17_18, resFam17_19, resFam17_20, resFam17_21,
    resFam17_22, resFam17_23, resFam17_24, resFam17_25, resFam17_26, resFam17_27, resFam17_28,
    resFam17_29, resFam17_30, resFam17_31, resFam17_32, resFam17_33, resFam17_34, resFam17_35,
    resFam17_36, resFam17_37, resFam17_38, resFam17_39, resFam17_40, resFam17_41, resFam17_42,
    resFam17_43, resFam17_44, resFam17_45, resFam17_46, resFam17_47, resFam17_48, resFam17_49,
    resFam17_50, resFam17_51, resFam17_52, resFam17_53, resFam17_54, resFam17_55, resFam17_56,
    resFam17_57, resFam17_58, resFam17_59, resFam17_60, resFam17_61, resFam17_62, resFam17_63,
    resFam17_64, resFam17_65, resFam17_66, resFam17_67, resFam17_68, resFam17_69, resFam17_70,
    resFam17_71, resFam17_72, resFam17_73, resFam17_74, resFam17_75, resFam17_76, resFam17_77,
    resFam17_78, resFam17_79, resFam17_80, resFam17_81, resFam17_82, resFam17_83, resFam17_84,
    resFam17_85, resFam17_86, resFam17_87, resFam17_88, resFam17_89, resFam17_90, resFam17_91,
    resFam17_92, resFam17_93, resFam17_94, resFam17_95, resFam17_96, resFam17_97, resFam17_98,
    resFam17_99, resFam17_100, resFam17_101, resFam17_102, resFam17_103, resFam17_104,
    resFam17_105, resFam17_106, resFam17_107, resFam17_108, resFam17_109, resFam17_110,
    resFam17_111, resFam17_112, resFam17_113, resFam17_114, resFam17_115, resFam17_116,
    resFam17_117, resFam17_118, resFam17_119, resFam17_120, resFam17_121, resFam17_122,
    resFam17_123, resFam17_124, resFam17_125, resFam17_126, resFam17_127, resFam17_128,
    resFam17_129, resFam17_130, resFam17_131, resFam17_132, resFam17_133, resFam17_134,
    resFam17_135, resFam17_136, resFam17_137, resFam17_138, resFam17_139, resFam17_140,
    resFam17_141, resFam17_142, resFam17_143, resFam17_144, resFam17_145, resFam17_146,
    resFam17_147, resFam17_148, resFam17_149]

/-- The sum of the stored rows of family `17`. -/
def resFamSum17 : ℕ :=
  nat_literal_priv% (listRowSum resFamList17)

end NavierStokes.Nonuniqueness.Determinant
