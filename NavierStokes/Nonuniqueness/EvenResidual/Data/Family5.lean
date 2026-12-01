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
import NavierStokes.Nonuniqueness.EvenResidual.Families -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Families -- shake: keep
import CAS.Numerics.PackedListComb -- shake: keep
meta import CAS.Numerics.PackedListComb -- shake: keep

/-!
# Stored angular rows of the even residual kernel, family 5

The 150 packed rows `evenFamRow 5 l`, `l < 150`, of the even family `5` (the polar rows of the
table), computed during elaboration, their list from the first and its sum. Written by
`Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored row `0` of the even family `5`. -/
def evFam5_0 : ℕ :=
  nat_literal_priv% (evenFamRow 5 0)

/-- Stored row `1` of the even family `5`. -/
def evFam5_1 : ℕ :=
  nat_literal_priv% (evenFamRow 5 1)

/-- Stored row `2` of the even family `5`. -/
def evFam5_2 : ℕ :=
  nat_literal_priv% (evenFamRow 5 2)

/-- Stored row `3` of the even family `5`. -/
def evFam5_3 : ℕ :=
  nat_literal_priv% (evenFamRow 5 3)

/-- Stored row `4` of the even family `5`. -/
def evFam5_4 : ℕ :=
  nat_literal_priv% (evenFamRow 5 4)

/-- Stored row `5` of the even family `5`. -/
def evFam5_5 : ℕ :=
  nat_literal_priv% (evenFamRow 5 5)

/-- Stored row `6` of the even family `5`. -/
def evFam5_6 : ℕ :=
  nat_literal_priv% (evenFamRow 5 6)

/-- Stored row `7` of the even family `5`. -/
def evFam5_7 : ℕ :=
  nat_literal_priv% (evenFamRow 5 7)

/-- Stored row `8` of the even family `5`. -/
def evFam5_8 : ℕ :=
  nat_literal_priv% (evenFamRow 5 8)

/-- Stored row `9` of the even family `5`. -/
def evFam5_9 : ℕ :=
  nat_literal_priv% (evenFamRow 5 9)

/-- Stored row `10` of the even family `5`. -/
def evFam5_10 : ℕ :=
  nat_literal_priv% (evenFamRow 5 10)

/-- Stored row `11` of the even family `5`. -/
def evFam5_11 : ℕ :=
  nat_literal_priv% (evenFamRow 5 11)

/-- Stored row `12` of the even family `5`. -/
def evFam5_12 : ℕ :=
  nat_literal_priv% (evenFamRow 5 12)

/-- Stored row `13` of the even family `5`. -/
def evFam5_13 : ℕ :=
  nat_literal_priv% (evenFamRow 5 13)

/-- Stored row `14` of the even family `5`. -/
def evFam5_14 : ℕ :=
  nat_literal_priv% (evenFamRow 5 14)

/-- Stored row `15` of the even family `5`. -/
def evFam5_15 : ℕ :=
  nat_literal_priv% (evenFamRow 5 15)

/-- Stored row `16` of the even family `5`. -/
def evFam5_16 : ℕ :=
  nat_literal_priv% (evenFamRow 5 16)

/-- Stored row `17` of the even family `5`. -/
def evFam5_17 : ℕ :=
  nat_literal_priv% (evenFamRow 5 17)

/-- Stored row `18` of the even family `5`. -/
def evFam5_18 : ℕ :=
  nat_literal_priv% (evenFamRow 5 18)

/-- Stored row `19` of the even family `5`. -/
def evFam5_19 : ℕ :=
  nat_literal_priv% (evenFamRow 5 19)

/-- Stored row `20` of the even family `5`. -/
def evFam5_20 : ℕ :=
  nat_literal_priv% (evenFamRow 5 20)

/-- Stored row `21` of the even family `5`. -/
def evFam5_21 : ℕ :=
  nat_literal_priv% (evenFamRow 5 21)

/-- Stored row `22` of the even family `5`. -/
def evFam5_22 : ℕ :=
  nat_literal_priv% (evenFamRow 5 22)

/-- Stored row `23` of the even family `5`. -/
def evFam5_23 : ℕ :=
  nat_literal_priv% (evenFamRow 5 23)

/-- Stored row `24` of the even family `5`. -/
def evFam5_24 : ℕ :=
  nat_literal_priv% (evenFamRow 5 24)

/-- Stored row `25` of the even family `5`. -/
def evFam5_25 : ℕ :=
  nat_literal_priv% (evenFamRow 5 25)

/-- Stored row `26` of the even family `5`. -/
def evFam5_26 : ℕ :=
  nat_literal_priv% (evenFamRow 5 26)

/-- Stored row `27` of the even family `5`. -/
def evFam5_27 : ℕ :=
  nat_literal_priv% (evenFamRow 5 27)

/-- Stored row `28` of the even family `5`. -/
def evFam5_28 : ℕ :=
  nat_literal_priv% (evenFamRow 5 28)

/-- Stored row `29` of the even family `5`. -/
def evFam5_29 : ℕ :=
  nat_literal_priv% (evenFamRow 5 29)

/-- Stored row `30` of the even family `5`. -/
def evFam5_30 : ℕ :=
  nat_literal_priv% (evenFamRow 5 30)

/-- Stored row `31` of the even family `5`. -/
def evFam5_31 : ℕ :=
  nat_literal_priv% (evenFamRow 5 31)

/-- Stored row `32` of the even family `5`. -/
def evFam5_32 : ℕ :=
  nat_literal_priv% (evenFamRow 5 32)

/-- Stored row `33` of the even family `5`. -/
def evFam5_33 : ℕ :=
  nat_literal_priv% (evenFamRow 5 33)

/-- Stored row `34` of the even family `5`. -/
def evFam5_34 : ℕ :=
  nat_literal_priv% (evenFamRow 5 34)

/-- Stored row `35` of the even family `5`. -/
def evFam5_35 : ℕ :=
  nat_literal_priv% (evenFamRow 5 35)

/-- Stored row `36` of the even family `5`. -/
def evFam5_36 : ℕ :=
  nat_literal_priv% (evenFamRow 5 36)

/-- Stored row `37` of the even family `5`. -/
def evFam5_37 : ℕ :=
  nat_literal_priv% (evenFamRow 5 37)

/-- Stored row `38` of the even family `5`. -/
def evFam5_38 : ℕ :=
  nat_literal_priv% (evenFamRow 5 38)

/-- Stored row `39` of the even family `5`. -/
def evFam5_39 : ℕ :=
  nat_literal_priv% (evenFamRow 5 39)

/-- Stored row `40` of the even family `5`. -/
def evFam5_40 : ℕ :=
  nat_literal_priv% (evenFamRow 5 40)

/-- Stored row `41` of the even family `5`. -/
def evFam5_41 : ℕ :=
  nat_literal_priv% (evenFamRow 5 41)

/-- Stored row `42` of the even family `5`. -/
def evFam5_42 : ℕ :=
  nat_literal_priv% (evenFamRow 5 42)

/-- Stored row `43` of the even family `5`. -/
def evFam5_43 : ℕ :=
  nat_literal_priv% (evenFamRow 5 43)

/-- Stored row `44` of the even family `5`. -/
def evFam5_44 : ℕ :=
  nat_literal_priv% (evenFamRow 5 44)

/-- Stored row `45` of the even family `5`. -/
def evFam5_45 : ℕ :=
  nat_literal_priv% (evenFamRow 5 45)

/-- Stored row `46` of the even family `5`. -/
def evFam5_46 : ℕ :=
  nat_literal_priv% (evenFamRow 5 46)

/-- Stored row `47` of the even family `5`. -/
def evFam5_47 : ℕ :=
  nat_literal_priv% (evenFamRow 5 47)

/-- Stored row `48` of the even family `5`. -/
def evFam5_48 : ℕ :=
  nat_literal_priv% (evenFamRow 5 48)

/-- Stored row `49` of the even family `5`. -/
def evFam5_49 : ℕ :=
  nat_literal_priv% (evenFamRow 5 49)

/-- Stored row `50` of the even family `5`. -/
def evFam5_50 : ℕ :=
  nat_literal_priv% (evenFamRow 5 50)

/-- Stored row `51` of the even family `5`. -/
def evFam5_51 : ℕ :=
  nat_literal_priv% (evenFamRow 5 51)

/-- Stored row `52` of the even family `5`. -/
def evFam5_52 : ℕ :=
  nat_literal_priv% (evenFamRow 5 52)

/-- Stored row `53` of the even family `5`. -/
def evFam5_53 : ℕ :=
  nat_literal_priv% (evenFamRow 5 53)

/-- Stored row `54` of the even family `5`. -/
def evFam5_54 : ℕ :=
  nat_literal_priv% (evenFamRow 5 54)

/-- Stored row `55` of the even family `5`. -/
def evFam5_55 : ℕ :=
  nat_literal_priv% (evenFamRow 5 55)

/-- Stored row `56` of the even family `5`. -/
def evFam5_56 : ℕ :=
  nat_literal_priv% (evenFamRow 5 56)

/-- Stored row `57` of the even family `5`. -/
def evFam5_57 : ℕ :=
  nat_literal_priv% (evenFamRow 5 57)

/-- Stored row `58` of the even family `5`. -/
def evFam5_58 : ℕ :=
  nat_literal_priv% (evenFamRow 5 58)

/-- Stored row `59` of the even family `5`. -/
def evFam5_59 : ℕ :=
  nat_literal_priv% (evenFamRow 5 59)

/-- Stored row `60` of the even family `5`. -/
def evFam5_60 : ℕ :=
  nat_literal_priv% (evenFamRow 5 60)

/-- Stored row `61` of the even family `5`. -/
def evFam5_61 : ℕ :=
  nat_literal_priv% (evenFamRow 5 61)

/-- Stored row `62` of the even family `5`. -/
def evFam5_62 : ℕ :=
  nat_literal_priv% (evenFamRow 5 62)

/-- Stored row `63` of the even family `5`. -/
def evFam5_63 : ℕ :=
  nat_literal_priv% (evenFamRow 5 63)

/-- Stored row `64` of the even family `5`. -/
def evFam5_64 : ℕ :=
  nat_literal_priv% (evenFamRow 5 64)

/-- Stored row `65` of the even family `5`. -/
def evFam5_65 : ℕ :=
  nat_literal_priv% (evenFamRow 5 65)

/-- Stored row `66` of the even family `5`. -/
def evFam5_66 : ℕ :=
  nat_literal_priv% (evenFamRow 5 66)

/-- Stored row `67` of the even family `5`. -/
def evFam5_67 : ℕ :=
  nat_literal_priv% (evenFamRow 5 67)

/-- Stored row `68` of the even family `5`. -/
def evFam5_68 : ℕ :=
  nat_literal_priv% (evenFamRow 5 68)

/-- Stored row `69` of the even family `5`. -/
def evFam5_69 : ℕ :=
  nat_literal_priv% (evenFamRow 5 69)

/-- Stored row `70` of the even family `5`. -/
def evFam5_70 : ℕ :=
  nat_literal_priv% (evenFamRow 5 70)

/-- Stored row `71` of the even family `5`. -/
def evFam5_71 : ℕ :=
  nat_literal_priv% (evenFamRow 5 71)

/-- Stored row `72` of the even family `5`. -/
def evFam5_72 : ℕ :=
  nat_literal_priv% (evenFamRow 5 72)

/-- Stored row `73` of the even family `5`. -/
def evFam5_73 : ℕ :=
  nat_literal_priv% (evenFamRow 5 73)

/-- Stored row `74` of the even family `5`. -/
def evFam5_74 : ℕ :=
  nat_literal_priv% (evenFamRow 5 74)

/-- Stored row `75` of the even family `5`. -/
def evFam5_75 : ℕ :=
  nat_literal_priv% (evenFamRow 5 75)

/-- Stored row `76` of the even family `5`. -/
def evFam5_76 : ℕ :=
  nat_literal_priv% (evenFamRow 5 76)

/-- Stored row `77` of the even family `5`. -/
def evFam5_77 : ℕ :=
  nat_literal_priv% (evenFamRow 5 77)

/-- Stored row `78` of the even family `5`. -/
def evFam5_78 : ℕ :=
  nat_literal_priv% (evenFamRow 5 78)

/-- Stored row `79` of the even family `5`. -/
def evFam5_79 : ℕ :=
  nat_literal_priv% (evenFamRow 5 79)

/-- Stored row `80` of the even family `5`. -/
def evFam5_80 : ℕ :=
  nat_literal_priv% (evenFamRow 5 80)

/-- Stored row `81` of the even family `5`. -/
def evFam5_81 : ℕ :=
  nat_literal_priv% (evenFamRow 5 81)

/-- Stored row `82` of the even family `5`. -/
def evFam5_82 : ℕ :=
  nat_literal_priv% (evenFamRow 5 82)

/-- Stored row `83` of the even family `5`. -/
def evFam5_83 : ℕ :=
  nat_literal_priv% (evenFamRow 5 83)

/-- Stored row `84` of the even family `5`. -/
def evFam5_84 : ℕ :=
  nat_literal_priv% (evenFamRow 5 84)

/-- Stored row `85` of the even family `5`. -/
def evFam5_85 : ℕ :=
  nat_literal_priv% (evenFamRow 5 85)

/-- Stored row `86` of the even family `5`. -/
def evFam5_86 : ℕ :=
  nat_literal_priv% (evenFamRow 5 86)

/-- Stored row `87` of the even family `5`. -/
def evFam5_87 : ℕ :=
  nat_literal_priv% (evenFamRow 5 87)

/-- Stored row `88` of the even family `5`. -/
def evFam5_88 : ℕ :=
  nat_literal_priv% (evenFamRow 5 88)

/-- Stored row `89` of the even family `5`. -/
def evFam5_89 : ℕ :=
  nat_literal_priv% (evenFamRow 5 89)

/-- Stored row `90` of the even family `5`. -/
def evFam5_90 : ℕ :=
  nat_literal_priv% (evenFamRow 5 90)

/-- Stored row `91` of the even family `5`. -/
def evFam5_91 : ℕ :=
  nat_literal_priv% (evenFamRow 5 91)

/-- Stored row `92` of the even family `5`. -/
def evFam5_92 : ℕ :=
  nat_literal_priv% (evenFamRow 5 92)

/-- Stored row `93` of the even family `5`. -/
def evFam5_93 : ℕ :=
  nat_literal_priv% (evenFamRow 5 93)

/-- Stored row `94` of the even family `5`. -/
def evFam5_94 : ℕ :=
  nat_literal_priv% (evenFamRow 5 94)

/-- Stored row `95` of the even family `5`. -/
def evFam5_95 : ℕ :=
  nat_literal_priv% (evenFamRow 5 95)

/-- Stored row `96` of the even family `5`. -/
def evFam5_96 : ℕ :=
  nat_literal_priv% (evenFamRow 5 96)

/-- Stored row `97` of the even family `5`. -/
def evFam5_97 : ℕ :=
  nat_literal_priv% (evenFamRow 5 97)

/-- Stored row `98` of the even family `5`. -/
def evFam5_98 : ℕ :=
  nat_literal_priv% (evenFamRow 5 98)

/-- Stored row `99` of the even family `5`. -/
def evFam5_99 : ℕ :=
  nat_literal_priv% (evenFamRow 5 99)

/-- Stored row `100` of the even family `5`. -/
def evFam5_100 : ℕ :=
  nat_literal_priv% (evenFamRow 5 100)

/-- Stored row `101` of the even family `5`. -/
def evFam5_101 : ℕ :=
  nat_literal_priv% (evenFamRow 5 101)

/-- Stored row `102` of the even family `5`. -/
def evFam5_102 : ℕ :=
  nat_literal_priv% (evenFamRow 5 102)

/-- Stored row `103` of the even family `5`. -/
def evFam5_103 : ℕ :=
  nat_literal_priv% (evenFamRow 5 103)

/-- Stored row `104` of the even family `5`. -/
def evFam5_104 : ℕ :=
  nat_literal_priv% (evenFamRow 5 104)

/-- Stored row `105` of the even family `5`. -/
def evFam5_105 : ℕ :=
  nat_literal_priv% (evenFamRow 5 105)

/-- Stored row `106` of the even family `5`. -/
def evFam5_106 : ℕ :=
  nat_literal_priv% (evenFamRow 5 106)

/-- Stored row `107` of the even family `5`. -/
def evFam5_107 : ℕ :=
  nat_literal_priv% (evenFamRow 5 107)

/-- Stored row `108` of the even family `5`. -/
def evFam5_108 : ℕ :=
  nat_literal_priv% (evenFamRow 5 108)

/-- Stored row `109` of the even family `5`. -/
def evFam5_109 : ℕ :=
  nat_literal_priv% (evenFamRow 5 109)

/-- Stored row `110` of the even family `5`. -/
def evFam5_110 : ℕ :=
  nat_literal_priv% (evenFamRow 5 110)

/-- Stored row `111` of the even family `5`. -/
def evFam5_111 : ℕ :=
  nat_literal_priv% (evenFamRow 5 111)

/-- Stored row `112` of the even family `5`. -/
def evFam5_112 : ℕ :=
  nat_literal_priv% (evenFamRow 5 112)

/-- Stored row `113` of the even family `5`. -/
def evFam5_113 : ℕ :=
  nat_literal_priv% (evenFamRow 5 113)

/-- Stored row `114` of the even family `5`. -/
def evFam5_114 : ℕ :=
  nat_literal_priv% (evenFamRow 5 114)

/-- Stored row `115` of the even family `5`. -/
def evFam5_115 : ℕ :=
  nat_literal_priv% (evenFamRow 5 115)

/-- Stored row `116` of the even family `5`. -/
def evFam5_116 : ℕ :=
  nat_literal_priv% (evenFamRow 5 116)

/-- Stored row `117` of the even family `5`. -/
def evFam5_117 : ℕ :=
  nat_literal_priv% (evenFamRow 5 117)

/-- Stored row `118` of the even family `5`. -/
def evFam5_118 : ℕ :=
  nat_literal_priv% (evenFamRow 5 118)

/-- Stored row `119` of the even family `5`. -/
def evFam5_119 : ℕ :=
  nat_literal_priv% (evenFamRow 5 119)

/-- Stored row `120` of the even family `5`. -/
def evFam5_120 : ℕ :=
  nat_literal_priv% (evenFamRow 5 120)

/-- Stored row `121` of the even family `5`. -/
def evFam5_121 : ℕ :=
  nat_literal_priv% (evenFamRow 5 121)

/-- Stored row `122` of the even family `5`. -/
def evFam5_122 : ℕ :=
  nat_literal_priv% (evenFamRow 5 122)

/-- Stored row `123` of the even family `5`. -/
def evFam5_123 : ℕ :=
  nat_literal_priv% (evenFamRow 5 123)

/-- Stored row `124` of the even family `5`. -/
def evFam5_124 : ℕ :=
  nat_literal_priv% (evenFamRow 5 124)

/-- Stored row `125` of the even family `5`. -/
def evFam5_125 : ℕ :=
  nat_literal_priv% (evenFamRow 5 125)

/-- Stored row `126` of the even family `5`. -/
def evFam5_126 : ℕ :=
  nat_literal_priv% (evenFamRow 5 126)

/-- Stored row `127` of the even family `5`. -/
def evFam5_127 : ℕ :=
  nat_literal_priv% (evenFamRow 5 127)

/-- Stored row `128` of the even family `5`. -/
def evFam5_128 : ℕ :=
  nat_literal_priv% (evenFamRow 5 128)

/-- Stored row `129` of the even family `5`. -/
def evFam5_129 : ℕ :=
  nat_literal_priv% (evenFamRow 5 129)

/-- Stored row `130` of the even family `5`. -/
def evFam5_130 : ℕ :=
  nat_literal_priv% (evenFamRow 5 130)

/-- Stored row `131` of the even family `5`. -/
def evFam5_131 : ℕ :=
  nat_literal_priv% (evenFamRow 5 131)

/-- Stored row `132` of the even family `5`. -/
def evFam5_132 : ℕ :=
  nat_literal_priv% (evenFamRow 5 132)

/-- Stored row `133` of the even family `5`. -/
def evFam5_133 : ℕ :=
  nat_literal_priv% (evenFamRow 5 133)

/-- Stored row `134` of the even family `5`. -/
def evFam5_134 : ℕ :=
  nat_literal_priv% (evenFamRow 5 134)

/-- Stored row `135` of the even family `5`. -/
def evFam5_135 : ℕ :=
  nat_literal_priv% (evenFamRow 5 135)

/-- Stored row `136` of the even family `5`. -/
def evFam5_136 : ℕ :=
  nat_literal_priv% (evenFamRow 5 136)

/-- Stored row `137` of the even family `5`. -/
def evFam5_137 : ℕ :=
  nat_literal_priv% (evenFamRow 5 137)

/-- Stored row `138` of the even family `5`. -/
def evFam5_138 : ℕ :=
  nat_literal_priv% (evenFamRow 5 138)

/-- Stored row `139` of the even family `5`. -/
def evFam5_139 : ℕ :=
  nat_literal_priv% (evenFamRow 5 139)

/-- Stored row `140` of the even family `5`. -/
def evFam5_140 : ℕ :=
  nat_literal_priv% (evenFamRow 5 140)

/-- Stored row `141` of the even family `5`. -/
def evFam5_141 : ℕ :=
  nat_literal_priv% (evenFamRow 5 141)

/-- Stored row `142` of the even family `5`. -/
def evFam5_142 : ℕ :=
  nat_literal_priv% (evenFamRow 5 142)

/-- Stored row `143` of the even family `5`. -/
def evFam5_143 : ℕ :=
  nat_literal_priv% (evenFamRow 5 143)

/-- Stored row `144` of the even family `5`. -/
def evFam5_144 : ℕ :=
  nat_literal_priv% (evenFamRow 5 144)

/-- Stored row `145` of the even family `5`. -/
def evFam5_145 : ℕ :=
  nat_literal_priv% (evenFamRow 5 145)

/-- Stored row `146` of the even family `5`. -/
def evFam5_146 : ℕ :=
  nat_literal_priv% (evenFamRow 5 146)

/-- Stored row `147` of the even family `5`. -/
def evFam5_147 : ℕ :=
  nat_literal_priv% (evenFamRow 5 147)

/-- Stored row `148` of the even family `5`. -/
def evFam5_148 : ℕ :=
  nat_literal_priv% (evenFamRow 5 148)

/-- Stored row `149` of the even family `5`. -/
def evFam5_149 : ℕ :=
  nat_literal_priv% (evenFamRow 5 149)

/-- The stored rows of the even family `5` from the first. -/
def evFamList5 : List ℕ :=
  [evFam5_0, evFam5_1, evFam5_2, evFam5_3, evFam5_4, evFam5_5, evFam5_6, evFam5_7, evFam5_8,
    evFam5_9, evFam5_10, evFam5_11, evFam5_12, evFam5_13, evFam5_14, evFam5_15, evFam5_16,
    evFam5_17, evFam5_18, evFam5_19, evFam5_20, evFam5_21, evFam5_22, evFam5_23, evFam5_24,
    evFam5_25, evFam5_26, evFam5_27, evFam5_28, evFam5_29, evFam5_30, evFam5_31, evFam5_32,
    evFam5_33, evFam5_34, evFam5_35, evFam5_36, evFam5_37, evFam5_38, evFam5_39, evFam5_40,
    evFam5_41, evFam5_42, evFam5_43, evFam5_44, evFam5_45, evFam5_46, evFam5_47, evFam5_48,
    evFam5_49, evFam5_50, evFam5_51, evFam5_52, evFam5_53, evFam5_54, evFam5_55, evFam5_56,
    evFam5_57, evFam5_58, evFam5_59, evFam5_60, evFam5_61, evFam5_62, evFam5_63, evFam5_64,
    evFam5_65, evFam5_66, evFam5_67, evFam5_68, evFam5_69, evFam5_70, evFam5_71, evFam5_72,
    evFam5_73, evFam5_74, evFam5_75, evFam5_76, evFam5_77, evFam5_78, evFam5_79, evFam5_80,
    evFam5_81, evFam5_82, evFam5_83, evFam5_84, evFam5_85, evFam5_86, evFam5_87, evFam5_88,
    evFam5_89, evFam5_90, evFam5_91, evFam5_92, evFam5_93, evFam5_94, evFam5_95, evFam5_96,
    evFam5_97, evFam5_98, evFam5_99, evFam5_100, evFam5_101, evFam5_102, evFam5_103, evFam5_104,
    evFam5_105, evFam5_106, evFam5_107, evFam5_108, evFam5_109, evFam5_110, evFam5_111, evFam5_112,
    evFam5_113, evFam5_114, evFam5_115, evFam5_116, evFam5_117, evFam5_118, evFam5_119, evFam5_120,
    evFam5_121, evFam5_122, evFam5_123, evFam5_124, evFam5_125, evFam5_126, evFam5_127, evFam5_128,
    evFam5_129, evFam5_130, evFam5_131, evFam5_132, evFam5_133, evFam5_134, evFam5_135, evFam5_136,
    evFam5_137, evFam5_138, evFam5_139, evFam5_140, evFam5_141, evFam5_142, evFam5_143, evFam5_144,
    evFam5_145, evFam5_146, evFam5_147, evFam5_148, evFam5_149]

/-- The sum of the stored rows of the even family `5`. -/
def evFamSum5 : ℕ :=
  nat_literal_priv% (listRowSum evFamList5)

end NavierStokes.Nonuniqueness.EvenResidual
