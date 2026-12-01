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
# Stored angular rows of the residual kernel, family 8

The 150 packed rows `resFamRow 8 l`, `l < 150`, of family `8` (the pressure derivative rows),
computed during elaboration, their list from the first and its sum. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `8`. -/
def resFam8_0 : ℕ :=
  nat_literal_priv% (resFamRow 8 0)

/-- Stored row `1` of family `8`. -/
def resFam8_1 : ℕ :=
  nat_literal_priv% (resFamRow 8 1)

/-- Stored row `2` of family `8`. -/
def resFam8_2 : ℕ :=
  nat_literal_priv% (resFamRow 8 2)

/-- Stored row `3` of family `8`. -/
def resFam8_3 : ℕ :=
  nat_literal_priv% (resFamRow 8 3)

/-- Stored row `4` of family `8`. -/
def resFam8_4 : ℕ :=
  nat_literal_priv% (resFamRow 8 4)

/-- Stored row `5` of family `8`. -/
def resFam8_5 : ℕ :=
  nat_literal_priv% (resFamRow 8 5)

/-- Stored row `6` of family `8`. -/
def resFam8_6 : ℕ :=
  nat_literal_priv% (resFamRow 8 6)

/-- Stored row `7` of family `8`. -/
def resFam8_7 : ℕ :=
  nat_literal_priv% (resFamRow 8 7)

/-- Stored row `8` of family `8`. -/
def resFam8_8 : ℕ :=
  nat_literal_priv% (resFamRow 8 8)

/-- Stored row `9` of family `8`. -/
def resFam8_9 : ℕ :=
  nat_literal_priv% (resFamRow 8 9)

/-- Stored row `10` of family `8`. -/
def resFam8_10 : ℕ :=
  nat_literal_priv% (resFamRow 8 10)

/-- Stored row `11` of family `8`. -/
def resFam8_11 : ℕ :=
  nat_literal_priv% (resFamRow 8 11)

/-- Stored row `12` of family `8`. -/
def resFam8_12 : ℕ :=
  nat_literal_priv% (resFamRow 8 12)

/-- Stored row `13` of family `8`. -/
def resFam8_13 : ℕ :=
  nat_literal_priv% (resFamRow 8 13)

/-- Stored row `14` of family `8`. -/
def resFam8_14 : ℕ :=
  nat_literal_priv% (resFamRow 8 14)

/-- Stored row `15` of family `8`. -/
def resFam8_15 : ℕ :=
  nat_literal_priv% (resFamRow 8 15)

/-- Stored row `16` of family `8`. -/
def resFam8_16 : ℕ :=
  nat_literal_priv% (resFamRow 8 16)

/-- Stored row `17` of family `8`. -/
def resFam8_17 : ℕ :=
  nat_literal_priv% (resFamRow 8 17)

/-- Stored row `18` of family `8`. -/
def resFam8_18 : ℕ :=
  nat_literal_priv% (resFamRow 8 18)

/-- Stored row `19` of family `8`. -/
def resFam8_19 : ℕ :=
  nat_literal_priv% (resFamRow 8 19)

/-- Stored row `20` of family `8`. -/
def resFam8_20 : ℕ :=
  nat_literal_priv% (resFamRow 8 20)

/-- Stored row `21` of family `8`. -/
def resFam8_21 : ℕ :=
  nat_literal_priv% (resFamRow 8 21)

/-- Stored row `22` of family `8`. -/
def resFam8_22 : ℕ :=
  nat_literal_priv% (resFamRow 8 22)

/-- Stored row `23` of family `8`. -/
def resFam8_23 : ℕ :=
  nat_literal_priv% (resFamRow 8 23)

/-- Stored row `24` of family `8`. -/
def resFam8_24 : ℕ :=
  nat_literal_priv% (resFamRow 8 24)

/-- Stored row `25` of family `8`. -/
def resFam8_25 : ℕ :=
  nat_literal_priv% (resFamRow 8 25)

/-- Stored row `26` of family `8`. -/
def resFam8_26 : ℕ :=
  nat_literal_priv% (resFamRow 8 26)

/-- Stored row `27` of family `8`. -/
def resFam8_27 : ℕ :=
  nat_literal_priv% (resFamRow 8 27)

/-- Stored row `28` of family `8`. -/
def resFam8_28 : ℕ :=
  nat_literal_priv% (resFamRow 8 28)

/-- Stored row `29` of family `8`. -/
def resFam8_29 : ℕ :=
  nat_literal_priv% (resFamRow 8 29)

/-- Stored row `30` of family `8`. -/
def resFam8_30 : ℕ :=
  nat_literal_priv% (resFamRow 8 30)

/-- Stored row `31` of family `8`. -/
def resFam8_31 : ℕ :=
  nat_literal_priv% (resFamRow 8 31)

/-- Stored row `32` of family `8`. -/
def resFam8_32 : ℕ :=
  nat_literal_priv% (resFamRow 8 32)

/-- Stored row `33` of family `8`. -/
def resFam8_33 : ℕ :=
  nat_literal_priv% (resFamRow 8 33)

/-- Stored row `34` of family `8`. -/
def resFam8_34 : ℕ :=
  nat_literal_priv% (resFamRow 8 34)

/-- Stored row `35` of family `8`. -/
def resFam8_35 : ℕ :=
  nat_literal_priv% (resFamRow 8 35)

/-- Stored row `36` of family `8`. -/
def resFam8_36 : ℕ :=
  nat_literal_priv% (resFamRow 8 36)

/-- Stored row `37` of family `8`. -/
def resFam8_37 : ℕ :=
  nat_literal_priv% (resFamRow 8 37)

/-- Stored row `38` of family `8`. -/
def resFam8_38 : ℕ :=
  nat_literal_priv% (resFamRow 8 38)

/-- Stored row `39` of family `8`. -/
def resFam8_39 : ℕ :=
  nat_literal_priv% (resFamRow 8 39)

/-- Stored row `40` of family `8`. -/
def resFam8_40 : ℕ :=
  nat_literal_priv% (resFamRow 8 40)

/-- Stored row `41` of family `8`. -/
def resFam8_41 : ℕ :=
  nat_literal_priv% (resFamRow 8 41)

/-- Stored row `42` of family `8`. -/
def resFam8_42 : ℕ :=
  nat_literal_priv% (resFamRow 8 42)

/-- Stored row `43` of family `8`. -/
def resFam8_43 : ℕ :=
  nat_literal_priv% (resFamRow 8 43)

/-- Stored row `44` of family `8`. -/
def resFam8_44 : ℕ :=
  nat_literal_priv% (resFamRow 8 44)

/-- Stored row `45` of family `8`. -/
def resFam8_45 : ℕ :=
  nat_literal_priv% (resFamRow 8 45)

/-- Stored row `46` of family `8`. -/
def resFam8_46 : ℕ :=
  nat_literal_priv% (resFamRow 8 46)

/-- Stored row `47` of family `8`. -/
def resFam8_47 : ℕ :=
  nat_literal_priv% (resFamRow 8 47)

/-- Stored row `48` of family `8`. -/
def resFam8_48 : ℕ :=
  nat_literal_priv% (resFamRow 8 48)

/-- Stored row `49` of family `8`. -/
def resFam8_49 : ℕ :=
  nat_literal_priv% (resFamRow 8 49)

/-- Stored row `50` of family `8`. -/
def resFam8_50 : ℕ :=
  nat_literal_priv% (resFamRow 8 50)

/-- Stored row `51` of family `8`. -/
def resFam8_51 : ℕ :=
  nat_literal_priv% (resFamRow 8 51)

/-- Stored row `52` of family `8`. -/
def resFam8_52 : ℕ :=
  nat_literal_priv% (resFamRow 8 52)

/-- Stored row `53` of family `8`. -/
def resFam8_53 : ℕ :=
  nat_literal_priv% (resFamRow 8 53)

/-- Stored row `54` of family `8`. -/
def resFam8_54 : ℕ :=
  nat_literal_priv% (resFamRow 8 54)

/-- Stored row `55` of family `8`. -/
def resFam8_55 : ℕ :=
  nat_literal_priv% (resFamRow 8 55)

/-- Stored row `56` of family `8`. -/
def resFam8_56 : ℕ :=
  nat_literal_priv% (resFamRow 8 56)

/-- Stored row `57` of family `8`. -/
def resFam8_57 : ℕ :=
  nat_literal_priv% (resFamRow 8 57)

/-- Stored row `58` of family `8`. -/
def resFam8_58 : ℕ :=
  nat_literal_priv% (resFamRow 8 58)

/-- Stored row `59` of family `8`. -/
def resFam8_59 : ℕ :=
  nat_literal_priv% (resFamRow 8 59)

/-- Stored row `60` of family `8`. -/
def resFam8_60 : ℕ :=
  nat_literal_priv% (resFamRow 8 60)

/-- Stored row `61` of family `8`. -/
def resFam8_61 : ℕ :=
  nat_literal_priv% (resFamRow 8 61)

/-- Stored row `62` of family `8`. -/
def resFam8_62 : ℕ :=
  nat_literal_priv% (resFamRow 8 62)

/-- Stored row `63` of family `8`. -/
def resFam8_63 : ℕ :=
  nat_literal_priv% (resFamRow 8 63)

/-- Stored row `64` of family `8`. -/
def resFam8_64 : ℕ :=
  nat_literal_priv% (resFamRow 8 64)

/-- Stored row `65` of family `8`. -/
def resFam8_65 : ℕ :=
  nat_literal_priv% (resFamRow 8 65)

/-- Stored row `66` of family `8`. -/
def resFam8_66 : ℕ :=
  nat_literal_priv% (resFamRow 8 66)

/-- Stored row `67` of family `8`. -/
def resFam8_67 : ℕ :=
  nat_literal_priv% (resFamRow 8 67)

/-- Stored row `68` of family `8`. -/
def resFam8_68 : ℕ :=
  nat_literal_priv% (resFamRow 8 68)

/-- Stored row `69` of family `8`. -/
def resFam8_69 : ℕ :=
  nat_literal_priv% (resFamRow 8 69)

/-- Stored row `70` of family `8`. -/
def resFam8_70 : ℕ :=
  nat_literal_priv% (resFamRow 8 70)

/-- Stored row `71` of family `8`. -/
def resFam8_71 : ℕ :=
  nat_literal_priv% (resFamRow 8 71)

/-- Stored row `72` of family `8`. -/
def resFam8_72 : ℕ :=
  nat_literal_priv% (resFamRow 8 72)

/-- Stored row `73` of family `8`. -/
def resFam8_73 : ℕ :=
  nat_literal_priv% (resFamRow 8 73)

/-- Stored row `74` of family `8`. -/
def resFam8_74 : ℕ :=
  nat_literal_priv% (resFamRow 8 74)

/-- Stored row `75` of family `8`. -/
def resFam8_75 : ℕ :=
  nat_literal_priv% (resFamRow 8 75)

/-- Stored row `76` of family `8`. -/
def resFam8_76 : ℕ :=
  nat_literal_priv% (resFamRow 8 76)

/-- Stored row `77` of family `8`. -/
def resFam8_77 : ℕ :=
  nat_literal_priv% (resFamRow 8 77)

/-- Stored row `78` of family `8`. -/
def resFam8_78 : ℕ :=
  nat_literal_priv% (resFamRow 8 78)

/-- Stored row `79` of family `8`. -/
def resFam8_79 : ℕ :=
  nat_literal_priv% (resFamRow 8 79)

/-- Stored row `80` of family `8`. -/
def resFam8_80 : ℕ :=
  nat_literal_priv% (resFamRow 8 80)

/-- Stored row `81` of family `8`. -/
def resFam8_81 : ℕ :=
  nat_literal_priv% (resFamRow 8 81)

/-- Stored row `82` of family `8`. -/
def resFam8_82 : ℕ :=
  nat_literal_priv% (resFamRow 8 82)

/-- Stored row `83` of family `8`. -/
def resFam8_83 : ℕ :=
  nat_literal_priv% (resFamRow 8 83)

/-- Stored row `84` of family `8`. -/
def resFam8_84 : ℕ :=
  nat_literal_priv% (resFamRow 8 84)

/-- Stored row `85` of family `8`. -/
def resFam8_85 : ℕ :=
  nat_literal_priv% (resFamRow 8 85)

/-- Stored row `86` of family `8`. -/
def resFam8_86 : ℕ :=
  nat_literal_priv% (resFamRow 8 86)

/-- Stored row `87` of family `8`. -/
def resFam8_87 : ℕ :=
  nat_literal_priv% (resFamRow 8 87)

/-- Stored row `88` of family `8`. -/
def resFam8_88 : ℕ :=
  nat_literal_priv% (resFamRow 8 88)

/-- Stored row `89` of family `8`. -/
def resFam8_89 : ℕ :=
  nat_literal_priv% (resFamRow 8 89)

/-- Stored row `90` of family `8`. -/
def resFam8_90 : ℕ :=
  nat_literal_priv% (resFamRow 8 90)

/-- Stored row `91` of family `8`. -/
def resFam8_91 : ℕ :=
  nat_literal_priv% (resFamRow 8 91)

/-- Stored row `92` of family `8`. -/
def resFam8_92 : ℕ :=
  nat_literal_priv% (resFamRow 8 92)

/-- Stored row `93` of family `8`. -/
def resFam8_93 : ℕ :=
  nat_literal_priv% (resFamRow 8 93)

/-- Stored row `94` of family `8`. -/
def resFam8_94 : ℕ :=
  nat_literal_priv% (resFamRow 8 94)

/-- Stored row `95` of family `8`. -/
def resFam8_95 : ℕ :=
  nat_literal_priv% (resFamRow 8 95)

/-- Stored row `96` of family `8`. -/
def resFam8_96 : ℕ :=
  nat_literal_priv% (resFamRow 8 96)

/-- Stored row `97` of family `8`. -/
def resFam8_97 : ℕ :=
  nat_literal_priv% (resFamRow 8 97)

/-- Stored row `98` of family `8`. -/
def resFam8_98 : ℕ :=
  nat_literal_priv% (resFamRow 8 98)

/-- Stored row `99` of family `8`. -/
def resFam8_99 : ℕ :=
  nat_literal_priv% (resFamRow 8 99)

/-- Stored row `100` of family `8`. -/
def resFam8_100 : ℕ :=
  nat_literal_priv% (resFamRow 8 100)

/-- Stored row `101` of family `8`. -/
def resFam8_101 : ℕ :=
  nat_literal_priv% (resFamRow 8 101)

/-- Stored row `102` of family `8`. -/
def resFam8_102 : ℕ :=
  nat_literal_priv% (resFamRow 8 102)

/-- Stored row `103` of family `8`. -/
def resFam8_103 : ℕ :=
  nat_literal_priv% (resFamRow 8 103)

/-- Stored row `104` of family `8`. -/
def resFam8_104 : ℕ :=
  nat_literal_priv% (resFamRow 8 104)

/-- Stored row `105` of family `8`. -/
def resFam8_105 : ℕ :=
  nat_literal_priv% (resFamRow 8 105)

/-- Stored row `106` of family `8`. -/
def resFam8_106 : ℕ :=
  nat_literal_priv% (resFamRow 8 106)

/-- Stored row `107` of family `8`. -/
def resFam8_107 : ℕ :=
  nat_literal_priv% (resFamRow 8 107)

/-- Stored row `108` of family `8`. -/
def resFam8_108 : ℕ :=
  nat_literal_priv% (resFamRow 8 108)

/-- Stored row `109` of family `8`. -/
def resFam8_109 : ℕ :=
  nat_literal_priv% (resFamRow 8 109)

/-- Stored row `110` of family `8`. -/
def resFam8_110 : ℕ :=
  nat_literal_priv% (resFamRow 8 110)

/-- Stored row `111` of family `8`. -/
def resFam8_111 : ℕ :=
  nat_literal_priv% (resFamRow 8 111)

/-- Stored row `112` of family `8`. -/
def resFam8_112 : ℕ :=
  nat_literal_priv% (resFamRow 8 112)

/-- Stored row `113` of family `8`. -/
def resFam8_113 : ℕ :=
  nat_literal_priv% (resFamRow 8 113)

/-- Stored row `114` of family `8`. -/
def resFam8_114 : ℕ :=
  nat_literal_priv% (resFamRow 8 114)

/-- Stored row `115` of family `8`. -/
def resFam8_115 : ℕ :=
  nat_literal_priv% (resFamRow 8 115)

/-- Stored row `116` of family `8`. -/
def resFam8_116 : ℕ :=
  nat_literal_priv% (resFamRow 8 116)

/-- Stored row `117` of family `8`. -/
def resFam8_117 : ℕ :=
  nat_literal_priv% (resFamRow 8 117)

/-- Stored row `118` of family `8`. -/
def resFam8_118 : ℕ :=
  nat_literal_priv% (resFamRow 8 118)

/-- Stored row `119` of family `8`. -/
def resFam8_119 : ℕ :=
  nat_literal_priv% (resFamRow 8 119)

/-- Stored row `120` of family `8`. -/
def resFam8_120 : ℕ :=
  nat_literal_priv% (resFamRow 8 120)

/-- Stored row `121` of family `8`. -/
def resFam8_121 : ℕ :=
  nat_literal_priv% (resFamRow 8 121)

/-- Stored row `122` of family `8`. -/
def resFam8_122 : ℕ :=
  nat_literal_priv% (resFamRow 8 122)

/-- Stored row `123` of family `8`. -/
def resFam8_123 : ℕ :=
  nat_literal_priv% (resFamRow 8 123)

/-- Stored row `124` of family `8`. -/
def resFam8_124 : ℕ :=
  nat_literal_priv% (resFamRow 8 124)

/-- Stored row `125` of family `8`. -/
def resFam8_125 : ℕ :=
  nat_literal_priv% (resFamRow 8 125)

/-- Stored row `126` of family `8`. -/
def resFam8_126 : ℕ :=
  nat_literal_priv% (resFamRow 8 126)

/-- Stored row `127` of family `8`. -/
def resFam8_127 : ℕ :=
  nat_literal_priv% (resFamRow 8 127)

/-- Stored row `128` of family `8`. -/
def resFam8_128 : ℕ :=
  nat_literal_priv% (resFamRow 8 128)

/-- Stored row `129` of family `8`. -/
def resFam8_129 : ℕ :=
  nat_literal_priv% (resFamRow 8 129)

/-- Stored row `130` of family `8`. -/
def resFam8_130 : ℕ :=
  nat_literal_priv% (resFamRow 8 130)

/-- Stored row `131` of family `8`. -/
def resFam8_131 : ℕ :=
  nat_literal_priv% (resFamRow 8 131)

/-- Stored row `132` of family `8`. -/
def resFam8_132 : ℕ :=
  nat_literal_priv% (resFamRow 8 132)

/-- Stored row `133` of family `8`. -/
def resFam8_133 : ℕ :=
  nat_literal_priv% (resFamRow 8 133)

/-- Stored row `134` of family `8`. -/
def resFam8_134 : ℕ :=
  nat_literal_priv% (resFamRow 8 134)

/-- Stored row `135` of family `8`. -/
def resFam8_135 : ℕ :=
  nat_literal_priv% (resFamRow 8 135)

/-- Stored row `136` of family `8`. -/
def resFam8_136 : ℕ :=
  nat_literal_priv% (resFamRow 8 136)

/-- Stored row `137` of family `8`. -/
def resFam8_137 : ℕ :=
  nat_literal_priv% (resFamRow 8 137)

/-- Stored row `138` of family `8`. -/
def resFam8_138 : ℕ :=
  nat_literal_priv% (resFamRow 8 138)

/-- Stored row `139` of family `8`. -/
def resFam8_139 : ℕ :=
  nat_literal_priv% (resFamRow 8 139)

/-- Stored row `140` of family `8`. -/
def resFam8_140 : ℕ :=
  nat_literal_priv% (resFamRow 8 140)

/-- Stored row `141` of family `8`. -/
def resFam8_141 : ℕ :=
  nat_literal_priv% (resFamRow 8 141)

/-- Stored row `142` of family `8`. -/
def resFam8_142 : ℕ :=
  nat_literal_priv% (resFamRow 8 142)

/-- Stored row `143` of family `8`. -/
def resFam8_143 : ℕ :=
  nat_literal_priv% (resFamRow 8 143)

/-- Stored row `144` of family `8`. -/
def resFam8_144 : ℕ :=
  nat_literal_priv% (resFamRow 8 144)

/-- Stored row `145` of family `8`. -/
def resFam8_145 : ℕ :=
  nat_literal_priv% (resFamRow 8 145)

/-- Stored row `146` of family `8`. -/
def resFam8_146 : ℕ :=
  nat_literal_priv% (resFamRow 8 146)

/-- Stored row `147` of family `8`. -/
def resFam8_147 : ℕ :=
  nat_literal_priv% (resFamRow 8 147)

/-- Stored row `148` of family `8`. -/
def resFam8_148 : ℕ :=
  nat_literal_priv% (resFamRow 8 148)

/-- Stored row `149` of family `8`. -/
def resFam8_149 : ℕ :=
  nat_literal_priv% (resFamRow 8 149)

/-- The stored rows of family `8` from the first. -/
def resFamList8 : List ℕ :=
  [resFam8_0, resFam8_1, resFam8_2, resFam8_3, resFam8_4, resFam8_5, resFam8_6, resFam8_7,
    resFam8_8, resFam8_9, resFam8_10, resFam8_11, resFam8_12, resFam8_13, resFam8_14, resFam8_15,
    resFam8_16, resFam8_17, resFam8_18, resFam8_19, resFam8_20, resFam8_21, resFam8_22, resFam8_23,
    resFam8_24, resFam8_25, resFam8_26, resFam8_27, resFam8_28, resFam8_29, resFam8_30, resFam8_31,
    resFam8_32, resFam8_33, resFam8_34, resFam8_35, resFam8_36, resFam8_37, resFam8_38, resFam8_39,
    resFam8_40, resFam8_41, resFam8_42, resFam8_43, resFam8_44, resFam8_45, resFam8_46, resFam8_47,
    resFam8_48, resFam8_49, resFam8_50, resFam8_51, resFam8_52, resFam8_53, resFam8_54, resFam8_55,
    resFam8_56, resFam8_57, resFam8_58, resFam8_59, resFam8_60, resFam8_61, resFam8_62, resFam8_63,
    resFam8_64, resFam8_65, resFam8_66, resFam8_67, resFam8_68, resFam8_69, resFam8_70, resFam8_71,
    resFam8_72, resFam8_73, resFam8_74, resFam8_75, resFam8_76, resFam8_77, resFam8_78, resFam8_79,
    resFam8_80, resFam8_81, resFam8_82, resFam8_83, resFam8_84, resFam8_85, resFam8_86, resFam8_87,
    resFam8_88, resFam8_89, resFam8_90, resFam8_91, resFam8_92, resFam8_93, resFam8_94, resFam8_95,
    resFam8_96, resFam8_97, resFam8_98, resFam8_99, resFam8_100, resFam8_101, resFam8_102,
    resFam8_103, resFam8_104, resFam8_105, resFam8_106, resFam8_107, resFam8_108, resFam8_109,
    resFam8_110, resFam8_111, resFam8_112, resFam8_113, resFam8_114, resFam8_115, resFam8_116,
    resFam8_117, resFam8_118, resFam8_119, resFam8_120, resFam8_121, resFam8_122, resFam8_123,
    resFam8_124, resFam8_125, resFam8_126, resFam8_127, resFam8_128, resFam8_129, resFam8_130,
    resFam8_131, resFam8_132, resFam8_133, resFam8_134, resFam8_135, resFam8_136, resFam8_137,
    resFam8_138, resFam8_139, resFam8_140, resFam8_141, resFam8_142, resFam8_143, resFam8_144,
    resFam8_145, resFam8_146, resFam8_147, resFam8_148, resFam8_149]

/-- The sum of the stored rows of family `8`. -/
def resFamSum8 : ℕ :=
  nat_literal_priv% (listRowSum resFamList8)

end NavierStokes.Nonuniqueness.Determinant
