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
# Stored angular rows of the residual kernel, family 1

The 150 packed rows `resFamRow 1 l`, `l < 150`, of family `1` (the polar rows over -2μ), computed
during elaboration, their list from the first and its sum. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `1`. -/
def resFam1_0 : ℕ :=
  nat_literal_priv% (resFamRow 1 0)

/-- Stored row `1` of family `1`. -/
def resFam1_1 : ℕ :=
  nat_literal_priv% (resFamRow 1 1)

/-- Stored row `2` of family `1`. -/
def resFam1_2 : ℕ :=
  nat_literal_priv% (resFamRow 1 2)

/-- Stored row `3` of family `1`. -/
def resFam1_3 : ℕ :=
  nat_literal_priv% (resFamRow 1 3)

/-- Stored row `4` of family `1`. -/
def resFam1_4 : ℕ :=
  nat_literal_priv% (resFamRow 1 4)

/-- Stored row `5` of family `1`. -/
def resFam1_5 : ℕ :=
  nat_literal_priv% (resFamRow 1 5)

/-- Stored row `6` of family `1`. -/
def resFam1_6 : ℕ :=
  nat_literal_priv% (resFamRow 1 6)

/-- Stored row `7` of family `1`. -/
def resFam1_7 : ℕ :=
  nat_literal_priv% (resFamRow 1 7)

/-- Stored row `8` of family `1`. -/
def resFam1_8 : ℕ :=
  nat_literal_priv% (resFamRow 1 8)

/-- Stored row `9` of family `1`. -/
def resFam1_9 : ℕ :=
  nat_literal_priv% (resFamRow 1 9)

/-- Stored row `10` of family `1`. -/
def resFam1_10 : ℕ :=
  nat_literal_priv% (resFamRow 1 10)

/-- Stored row `11` of family `1`. -/
def resFam1_11 : ℕ :=
  nat_literal_priv% (resFamRow 1 11)

/-- Stored row `12` of family `1`. -/
def resFam1_12 : ℕ :=
  nat_literal_priv% (resFamRow 1 12)

/-- Stored row `13` of family `1`. -/
def resFam1_13 : ℕ :=
  nat_literal_priv% (resFamRow 1 13)

/-- Stored row `14` of family `1`. -/
def resFam1_14 : ℕ :=
  nat_literal_priv% (resFamRow 1 14)

/-- Stored row `15` of family `1`. -/
def resFam1_15 : ℕ :=
  nat_literal_priv% (resFamRow 1 15)

/-- Stored row `16` of family `1`. -/
def resFam1_16 : ℕ :=
  nat_literal_priv% (resFamRow 1 16)

/-- Stored row `17` of family `1`. -/
def resFam1_17 : ℕ :=
  nat_literal_priv% (resFamRow 1 17)

/-- Stored row `18` of family `1`. -/
def resFam1_18 : ℕ :=
  nat_literal_priv% (resFamRow 1 18)

/-- Stored row `19` of family `1`. -/
def resFam1_19 : ℕ :=
  nat_literal_priv% (resFamRow 1 19)

/-- Stored row `20` of family `1`. -/
def resFam1_20 : ℕ :=
  nat_literal_priv% (resFamRow 1 20)

/-- Stored row `21` of family `1`. -/
def resFam1_21 : ℕ :=
  nat_literal_priv% (resFamRow 1 21)

/-- Stored row `22` of family `1`. -/
def resFam1_22 : ℕ :=
  nat_literal_priv% (resFamRow 1 22)

/-- Stored row `23` of family `1`. -/
def resFam1_23 : ℕ :=
  nat_literal_priv% (resFamRow 1 23)

/-- Stored row `24` of family `1`. -/
def resFam1_24 : ℕ :=
  nat_literal_priv% (resFamRow 1 24)

/-- Stored row `25` of family `1`. -/
def resFam1_25 : ℕ :=
  nat_literal_priv% (resFamRow 1 25)

/-- Stored row `26` of family `1`. -/
def resFam1_26 : ℕ :=
  nat_literal_priv% (resFamRow 1 26)

/-- Stored row `27` of family `1`. -/
def resFam1_27 : ℕ :=
  nat_literal_priv% (resFamRow 1 27)

/-- Stored row `28` of family `1`. -/
def resFam1_28 : ℕ :=
  nat_literal_priv% (resFamRow 1 28)

/-- Stored row `29` of family `1`. -/
def resFam1_29 : ℕ :=
  nat_literal_priv% (resFamRow 1 29)

/-- Stored row `30` of family `1`. -/
def resFam1_30 : ℕ :=
  nat_literal_priv% (resFamRow 1 30)

/-- Stored row `31` of family `1`. -/
def resFam1_31 : ℕ :=
  nat_literal_priv% (resFamRow 1 31)

/-- Stored row `32` of family `1`. -/
def resFam1_32 : ℕ :=
  nat_literal_priv% (resFamRow 1 32)

/-- Stored row `33` of family `1`. -/
def resFam1_33 : ℕ :=
  nat_literal_priv% (resFamRow 1 33)

/-- Stored row `34` of family `1`. -/
def resFam1_34 : ℕ :=
  nat_literal_priv% (resFamRow 1 34)

/-- Stored row `35` of family `1`. -/
def resFam1_35 : ℕ :=
  nat_literal_priv% (resFamRow 1 35)

/-- Stored row `36` of family `1`. -/
def resFam1_36 : ℕ :=
  nat_literal_priv% (resFamRow 1 36)

/-- Stored row `37` of family `1`. -/
def resFam1_37 : ℕ :=
  nat_literal_priv% (resFamRow 1 37)

/-- Stored row `38` of family `1`. -/
def resFam1_38 : ℕ :=
  nat_literal_priv% (resFamRow 1 38)

/-- Stored row `39` of family `1`. -/
def resFam1_39 : ℕ :=
  nat_literal_priv% (resFamRow 1 39)

/-- Stored row `40` of family `1`. -/
def resFam1_40 : ℕ :=
  nat_literal_priv% (resFamRow 1 40)

/-- Stored row `41` of family `1`. -/
def resFam1_41 : ℕ :=
  nat_literal_priv% (resFamRow 1 41)

/-- Stored row `42` of family `1`. -/
def resFam1_42 : ℕ :=
  nat_literal_priv% (resFamRow 1 42)

/-- Stored row `43` of family `1`. -/
def resFam1_43 : ℕ :=
  nat_literal_priv% (resFamRow 1 43)

/-- Stored row `44` of family `1`. -/
def resFam1_44 : ℕ :=
  nat_literal_priv% (resFamRow 1 44)

/-- Stored row `45` of family `1`. -/
def resFam1_45 : ℕ :=
  nat_literal_priv% (resFamRow 1 45)

/-- Stored row `46` of family `1`. -/
def resFam1_46 : ℕ :=
  nat_literal_priv% (resFamRow 1 46)

/-- Stored row `47` of family `1`. -/
def resFam1_47 : ℕ :=
  nat_literal_priv% (resFamRow 1 47)

/-- Stored row `48` of family `1`. -/
def resFam1_48 : ℕ :=
  nat_literal_priv% (resFamRow 1 48)

/-- Stored row `49` of family `1`. -/
def resFam1_49 : ℕ :=
  nat_literal_priv% (resFamRow 1 49)

/-- Stored row `50` of family `1`. -/
def resFam1_50 : ℕ :=
  nat_literal_priv% (resFamRow 1 50)

/-- Stored row `51` of family `1`. -/
def resFam1_51 : ℕ :=
  nat_literal_priv% (resFamRow 1 51)

/-- Stored row `52` of family `1`. -/
def resFam1_52 : ℕ :=
  nat_literal_priv% (resFamRow 1 52)

/-- Stored row `53` of family `1`. -/
def resFam1_53 : ℕ :=
  nat_literal_priv% (resFamRow 1 53)

/-- Stored row `54` of family `1`. -/
def resFam1_54 : ℕ :=
  nat_literal_priv% (resFamRow 1 54)

/-- Stored row `55` of family `1`. -/
def resFam1_55 : ℕ :=
  nat_literal_priv% (resFamRow 1 55)

/-- Stored row `56` of family `1`. -/
def resFam1_56 : ℕ :=
  nat_literal_priv% (resFamRow 1 56)

/-- Stored row `57` of family `1`. -/
def resFam1_57 : ℕ :=
  nat_literal_priv% (resFamRow 1 57)

/-- Stored row `58` of family `1`. -/
def resFam1_58 : ℕ :=
  nat_literal_priv% (resFamRow 1 58)

/-- Stored row `59` of family `1`. -/
def resFam1_59 : ℕ :=
  nat_literal_priv% (resFamRow 1 59)

/-- Stored row `60` of family `1`. -/
def resFam1_60 : ℕ :=
  nat_literal_priv% (resFamRow 1 60)

/-- Stored row `61` of family `1`. -/
def resFam1_61 : ℕ :=
  nat_literal_priv% (resFamRow 1 61)

/-- Stored row `62` of family `1`. -/
def resFam1_62 : ℕ :=
  nat_literal_priv% (resFamRow 1 62)

/-- Stored row `63` of family `1`. -/
def resFam1_63 : ℕ :=
  nat_literal_priv% (resFamRow 1 63)

/-- Stored row `64` of family `1`. -/
def resFam1_64 : ℕ :=
  nat_literal_priv% (resFamRow 1 64)

/-- Stored row `65` of family `1`. -/
def resFam1_65 : ℕ :=
  nat_literal_priv% (resFamRow 1 65)

/-- Stored row `66` of family `1`. -/
def resFam1_66 : ℕ :=
  nat_literal_priv% (resFamRow 1 66)

/-- Stored row `67` of family `1`. -/
def resFam1_67 : ℕ :=
  nat_literal_priv% (resFamRow 1 67)

/-- Stored row `68` of family `1`. -/
def resFam1_68 : ℕ :=
  nat_literal_priv% (resFamRow 1 68)

/-- Stored row `69` of family `1`. -/
def resFam1_69 : ℕ :=
  nat_literal_priv% (resFamRow 1 69)

/-- Stored row `70` of family `1`. -/
def resFam1_70 : ℕ :=
  nat_literal_priv% (resFamRow 1 70)

/-- Stored row `71` of family `1`. -/
def resFam1_71 : ℕ :=
  nat_literal_priv% (resFamRow 1 71)

/-- Stored row `72` of family `1`. -/
def resFam1_72 : ℕ :=
  nat_literal_priv% (resFamRow 1 72)

/-- Stored row `73` of family `1`. -/
def resFam1_73 : ℕ :=
  nat_literal_priv% (resFamRow 1 73)

/-- Stored row `74` of family `1`. -/
def resFam1_74 : ℕ :=
  nat_literal_priv% (resFamRow 1 74)

/-- Stored row `75` of family `1`. -/
def resFam1_75 : ℕ :=
  nat_literal_priv% (resFamRow 1 75)

/-- Stored row `76` of family `1`. -/
def resFam1_76 : ℕ :=
  nat_literal_priv% (resFamRow 1 76)

/-- Stored row `77` of family `1`. -/
def resFam1_77 : ℕ :=
  nat_literal_priv% (resFamRow 1 77)

/-- Stored row `78` of family `1`. -/
def resFam1_78 : ℕ :=
  nat_literal_priv% (resFamRow 1 78)

/-- Stored row `79` of family `1`. -/
def resFam1_79 : ℕ :=
  nat_literal_priv% (resFamRow 1 79)

/-- Stored row `80` of family `1`. -/
def resFam1_80 : ℕ :=
  nat_literal_priv% (resFamRow 1 80)

/-- Stored row `81` of family `1`. -/
def resFam1_81 : ℕ :=
  nat_literal_priv% (resFamRow 1 81)

/-- Stored row `82` of family `1`. -/
def resFam1_82 : ℕ :=
  nat_literal_priv% (resFamRow 1 82)

/-- Stored row `83` of family `1`. -/
def resFam1_83 : ℕ :=
  nat_literal_priv% (resFamRow 1 83)

/-- Stored row `84` of family `1`. -/
def resFam1_84 : ℕ :=
  nat_literal_priv% (resFamRow 1 84)

/-- Stored row `85` of family `1`. -/
def resFam1_85 : ℕ :=
  nat_literal_priv% (resFamRow 1 85)

/-- Stored row `86` of family `1`. -/
def resFam1_86 : ℕ :=
  nat_literal_priv% (resFamRow 1 86)

/-- Stored row `87` of family `1`. -/
def resFam1_87 : ℕ :=
  nat_literal_priv% (resFamRow 1 87)

/-- Stored row `88` of family `1`. -/
def resFam1_88 : ℕ :=
  nat_literal_priv% (resFamRow 1 88)

/-- Stored row `89` of family `1`. -/
def resFam1_89 : ℕ :=
  nat_literal_priv% (resFamRow 1 89)

/-- Stored row `90` of family `1`. -/
def resFam1_90 : ℕ :=
  nat_literal_priv% (resFamRow 1 90)

/-- Stored row `91` of family `1`. -/
def resFam1_91 : ℕ :=
  nat_literal_priv% (resFamRow 1 91)

/-- Stored row `92` of family `1`. -/
def resFam1_92 : ℕ :=
  nat_literal_priv% (resFamRow 1 92)

/-- Stored row `93` of family `1`. -/
def resFam1_93 : ℕ :=
  nat_literal_priv% (resFamRow 1 93)

/-- Stored row `94` of family `1`. -/
def resFam1_94 : ℕ :=
  nat_literal_priv% (resFamRow 1 94)

/-- Stored row `95` of family `1`. -/
def resFam1_95 : ℕ :=
  nat_literal_priv% (resFamRow 1 95)

/-- Stored row `96` of family `1`. -/
def resFam1_96 : ℕ :=
  nat_literal_priv% (resFamRow 1 96)

/-- Stored row `97` of family `1`. -/
def resFam1_97 : ℕ :=
  nat_literal_priv% (resFamRow 1 97)

/-- Stored row `98` of family `1`. -/
def resFam1_98 : ℕ :=
  nat_literal_priv% (resFamRow 1 98)

/-- Stored row `99` of family `1`. -/
def resFam1_99 : ℕ :=
  nat_literal_priv% (resFamRow 1 99)

/-- Stored row `100` of family `1`. -/
def resFam1_100 : ℕ :=
  nat_literal_priv% (resFamRow 1 100)

/-- Stored row `101` of family `1`. -/
def resFam1_101 : ℕ :=
  nat_literal_priv% (resFamRow 1 101)

/-- Stored row `102` of family `1`. -/
def resFam1_102 : ℕ :=
  nat_literal_priv% (resFamRow 1 102)

/-- Stored row `103` of family `1`. -/
def resFam1_103 : ℕ :=
  nat_literal_priv% (resFamRow 1 103)

/-- Stored row `104` of family `1`. -/
def resFam1_104 : ℕ :=
  nat_literal_priv% (resFamRow 1 104)

/-- Stored row `105` of family `1`. -/
def resFam1_105 : ℕ :=
  nat_literal_priv% (resFamRow 1 105)

/-- Stored row `106` of family `1`. -/
def resFam1_106 : ℕ :=
  nat_literal_priv% (resFamRow 1 106)

/-- Stored row `107` of family `1`. -/
def resFam1_107 : ℕ :=
  nat_literal_priv% (resFamRow 1 107)

/-- Stored row `108` of family `1`. -/
def resFam1_108 : ℕ :=
  nat_literal_priv% (resFamRow 1 108)

/-- Stored row `109` of family `1`. -/
def resFam1_109 : ℕ :=
  nat_literal_priv% (resFamRow 1 109)

/-- Stored row `110` of family `1`. -/
def resFam1_110 : ℕ :=
  nat_literal_priv% (resFamRow 1 110)

/-- Stored row `111` of family `1`. -/
def resFam1_111 : ℕ :=
  nat_literal_priv% (resFamRow 1 111)

/-- Stored row `112` of family `1`. -/
def resFam1_112 : ℕ :=
  nat_literal_priv% (resFamRow 1 112)

/-- Stored row `113` of family `1`. -/
def resFam1_113 : ℕ :=
  nat_literal_priv% (resFamRow 1 113)

/-- Stored row `114` of family `1`. -/
def resFam1_114 : ℕ :=
  nat_literal_priv% (resFamRow 1 114)

/-- Stored row `115` of family `1`. -/
def resFam1_115 : ℕ :=
  nat_literal_priv% (resFamRow 1 115)

/-- Stored row `116` of family `1`. -/
def resFam1_116 : ℕ :=
  nat_literal_priv% (resFamRow 1 116)

/-- Stored row `117` of family `1`. -/
def resFam1_117 : ℕ :=
  nat_literal_priv% (resFamRow 1 117)

/-- Stored row `118` of family `1`. -/
def resFam1_118 : ℕ :=
  nat_literal_priv% (resFamRow 1 118)

/-- Stored row `119` of family `1`. -/
def resFam1_119 : ℕ :=
  nat_literal_priv% (resFamRow 1 119)

/-- Stored row `120` of family `1`. -/
def resFam1_120 : ℕ :=
  nat_literal_priv% (resFamRow 1 120)

/-- Stored row `121` of family `1`. -/
def resFam1_121 : ℕ :=
  nat_literal_priv% (resFamRow 1 121)

/-- Stored row `122` of family `1`. -/
def resFam1_122 : ℕ :=
  nat_literal_priv% (resFamRow 1 122)

/-- Stored row `123` of family `1`. -/
def resFam1_123 : ℕ :=
  nat_literal_priv% (resFamRow 1 123)

/-- Stored row `124` of family `1`. -/
def resFam1_124 : ℕ :=
  nat_literal_priv% (resFamRow 1 124)

/-- Stored row `125` of family `1`. -/
def resFam1_125 : ℕ :=
  nat_literal_priv% (resFamRow 1 125)

/-- Stored row `126` of family `1`. -/
def resFam1_126 : ℕ :=
  nat_literal_priv% (resFamRow 1 126)

/-- Stored row `127` of family `1`. -/
def resFam1_127 : ℕ :=
  nat_literal_priv% (resFamRow 1 127)

/-- Stored row `128` of family `1`. -/
def resFam1_128 : ℕ :=
  nat_literal_priv% (resFamRow 1 128)

/-- Stored row `129` of family `1`. -/
def resFam1_129 : ℕ :=
  nat_literal_priv% (resFamRow 1 129)

/-- Stored row `130` of family `1`. -/
def resFam1_130 : ℕ :=
  nat_literal_priv% (resFamRow 1 130)

/-- Stored row `131` of family `1`. -/
def resFam1_131 : ℕ :=
  nat_literal_priv% (resFamRow 1 131)

/-- Stored row `132` of family `1`. -/
def resFam1_132 : ℕ :=
  nat_literal_priv% (resFamRow 1 132)

/-- Stored row `133` of family `1`. -/
def resFam1_133 : ℕ :=
  nat_literal_priv% (resFamRow 1 133)

/-- Stored row `134` of family `1`. -/
def resFam1_134 : ℕ :=
  nat_literal_priv% (resFamRow 1 134)

/-- Stored row `135` of family `1`. -/
def resFam1_135 : ℕ :=
  nat_literal_priv% (resFamRow 1 135)

/-- Stored row `136` of family `1`. -/
def resFam1_136 : ℕ :=
  nat_literal_priv% (resFamRow 1 136)

/-- Stored row `137` of family `1`. -/
def resFam1_137 : ℕ :=
  nat_literal_priv% (resFamRow 1 137)

/-- Stored row `138` of family `1`. -/
def resFam1_138 : ℕ :=
  nat_literal_priv% (resFamRow 1 138)

/-- Stored row `139` of family `1`. -/
def resFam1_139 : ℕ :=
  nat_literal_priv% (resFamRow 1 139)

/-- Stored row `140` of family `1`. -/
def resFam1_140 : ℕ :=
  nat_literal_priv% (resFamRow 1 140)

/-- Stored row `141` of family `1`. -/
def resFam1_141 : ℕ :=
  nat_literal_priv% (resFamRow 1 141)

/-- Stored row `142` of family `1`. -/
def resFam1_142 : ℕ :=
  nat_literal_priv% (resFamRow 1 142)

/-- Stored row `143` of family `1`. -/
def resFam1_143 : ℕ :=
  nat_literal_priv% (resFamRow 1 143)

/-- Stored row `144` of family `1`. -/
def resFam1_144 : ℕ :=
  nat_literal_priv% (resFamRow 1 144)

/-- Stored row `145` of family `1`. -/
def resFam1_145 : ℕ :=
  nat_literal_priv% (resFamRow 1 145)

/-- Stored row `146` of family `1`. -/
def resFam1_146 : ℕ :=
  nat_literal_priv% (resFamRow 1 146)

/-- Stored row `147` of family `1`. -/
def resFam1_147 : ℕ :=
  nat_literal_priv% (resFamRow 1 147)

/-- Stored row `148` of family `1`. -/
def resFam1_148 : ℕ :=
  nat_literal_priv% (resFamRow 1 148)

/-- Stored row `149` of family `1`. -/
def resFam1_149 : ℕ :=
  nat_literal_priv% (resFamRow 1 149)

/-- The stored rows of family `1` from the first. -/
def resFamList1 : List ℕ :=
  [resFam1_0, resFam1_1, resFam1_2, resFam1_3, resFam1_4, resFam1_5, resFam1_6, resFam1_7,
    resFam1_8, resFam1_9, resFam1_10, resFam1_11, resFam1_12, resFam1_13, resFam1_14, resFam1_15,
    resFam1_16, resFam1_17, resFam1_18, resFam1_19, resFam1_20, resFam1_21, resFam1_22, resFam1_23,
    resFam1_24, resFam1_25, resFam1_26, resFam1_27, resFam1_28, resFam1_29, resFam1_30, resFam1_31,
    resFam1_32, resFam1_33, resFam1_34, resFam1_35, resFam1_36, resFam1_37, resFam1_38, resFam1_39,
    resFam1_40, resFam1_41, resFam1_42, resFam1_43, resFam1_44, resFam1_45, resFam1_46, resFam1_47,
    resFam1_48, resFam1_49, resFam1_50, resFam1_51, resFam1_52, resFam1_53, resFam1_54, resFam1_55,
    resFam1_56, resFam1_57, resFam1_58, resFam1_59, resFam1_60, resFam1_61, resFam1_62, resFam1_63,
    resFam1_64, resFam1_65, resFam1_66, resFam1_67, resFam1_68, resFam1_69, resFam1_70, resFam1_71,
    resFam1_72, resFam1_73, resFam1_74, resFam1_75, resFam1_76, resFam1_77, resFam1_78, resFam1_79,
    resFam1_80, resFam1_81, resFam1_82, resFam1_83, resFam1_84, resFam1_85, resFam1_86, resFam1_87,
    resFam1_88, resFam1_89, resFam1_90, resFam1_91, resFam1_92, resFam1_93, resFam1_94, resFam1_95,
    resFam1_96, resFam1_97, resFam1_98, resFam1_99, resFam1_100, resFam1_101, resFam1_102,
    resFam1_103, resFam1_104, resFam1_105, resFam1_106, resFam1_107, resFam1_108, resFam1_109,
    resFam1_110, resFam1_111, resFam1_112, resFam1_113, resFam1_114, resFam1_115, resFam1_116,
    resFam1_117, resFam1_118, resFam1_119, resFam1_120, resFam1_121, resFam1_122, resFam1_123,
    resFam1_124, resFam1_125, resFam1_126, resFam1_127, resFam1_128, resFam1_129, resFam1_130,
    resFam1_131, resFam1_132, resFam1_133, resFam1_134, resFam1_135, resFam1_136, resFam1_137,
    resFam1_138, resFam1_139, resFam1_140, resFam1_141, resFam1_142, resFam1_143, resFam1_144,
    resFam1_145, resFam1_146, resFam1_147, resFam1_148, resFam1_149]

/-- The sum of the stored rows of family `1`. -/
def resFamSum1 : ℕ :=
  nat_literal_priv% (listRowSum resFamList1)

end NavierStokes.Nonuniqueness.Determinant
