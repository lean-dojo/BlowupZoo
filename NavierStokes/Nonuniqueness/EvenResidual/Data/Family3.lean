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
# Stored angular rows of the even residual kernel, family 3

The 150 packed rows `evenFamRow 3 l`, `l < 150`, of the even family `3` (the pressure rows),
computed during elaboration, their list from the first and its sum. Written by
`Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored row `0` of the even family `3`. -/
def evFam3_0 : ℕ :=
  nat_literal_priv% (evenFamRow 3 0)

/-- Stored row `1` of the even family `3`. -/
def evFam3_1 : ℕ :=
  nat_literal_priv% (evenFamRow 3 1)

/-- Stored row `2` of the even family `3`. -/
def evFam3_2 : ℕ :=
  nat_literal_priv% (evenFamRow 3 2)

/-- Stored row `3` of the even family `3`. -/
def evFam3_3 : ℕ :=
  nat_literal_priv% (evenFamRow 3 3)

/-- Stored row `4` of the even family `3`. -/
def evFam3_4 : ℕ :=
  nat_literal_priv% (evenFamRow 3 4)

/-- Stored row `5` of the even family `3`. -/
def evFam3_5 : ℕ :=
  nat_literal_priv% (evenFamRow 3 5)

/-- Stored row `6` of the even family `3`. -/
def evFam3_6 : ℕ :=
  nat_literal_priv% (evenFamRow 3 6)

/-- Stored row `7` of the even family `3`. -/
def evFam3_7 : ℕ :=
  nat_literal_priv% (evenFamRow 3 7)

/-- Stored row `8` of the even family `3`. -/
def evFam3_8 : ℕ :=
  nat_literal_priv% (evenFamRow 3 8)

/-- Stored row `9` of the even family `3`. -/
def evFam3_9 : ℕ :=
  nat_literal_priv% (evenFamRow 3 9)

/-- Stored row `10` of the even family `3`. -/
def evFam3_10 : ℕ :=
  nat_literal_priv% (evenFamRow 3 10)

/-- Stored row `11` of the even family `3`. -/
def evFam3_11 : ℕ :=
  nat_literal_priv% (evenFamRow 3 11)

/-- Stored row `12` of the even family `3`. -/
def evFam3_12 : ℕ :=
  nat_literal_priv% (evenFamRow 3 12)

/-- Stored row `13` of the even family `3`. -/
def evFam3_13 : ℕ :=
  nat_literal_priv% (evenFamRow 3 13)

/-- Stored row `14` of the even family `3`. -/
def evFam3_14 : ℕ :=
  nat_literal_priv% (evenFamRow 3 14)

/-- Stored row `15` of the even family `3`. -/
def evFam3_15 : ℕ :=
  nat_literal_priv% (evenFamRow 3 15)

/-- Stored row `16` of the even family `3`. -/
def evFam3_16 : ℕ :=
  nat_literal_priv% (evenFamRow 3 16)

/-- Stored row `17` of the even family `3`. -/
def evFam3_17 : ℕ :=
  nat_literal_priv% (evenFamRow 3 17)

/-- Stored row `18` of the even family `3`. -/
def evFam3_18 : ℕ :=
  nat_literal_priv% (evenFamRow 3 18)

/-- Stored row `19` of the even family `3`. -/
def evFam3_19 : ℕ :=
  nat_literal_priv% (evenFamRow 3 19)

/-- Stored row `20` of the even family `3`. -/
def evFam3_20 : ℕ :=
  nat_literal_priv% (evenFamRow 3 20)

/-- Stored row `21` of the even family `3`. -/
def evFam3_21 : ℕ :=
  nat_literal_priv% (evenFamRow 3 21)

/-- Stored row `22` of the even family `3`. -/
def evFam3_22 : ℕ :=
  nat_literal_priv% (evenFamRow 3 22)

/-- Stored row `23` of the even family `3`. -/
def evFam3_23 : ℕ :=
  nat_literal_priv% (evenFamRow 3 23)

/-- Stored row `24` of the even family `3`. -/
def evFam3_24 : ℕ :=
  nat_literal_priv% (evenFamRow 3 24)

/-- Stored row `25` of the even family `3`. -/
def evFam3_25 : ℕ :=
  nat_literal_priv% (evenFamRow 3 25)

/-- Stored row `26` of the even family `3`. -/
def evFam3_26 : ℕ :=
  nat_literal_priv% (evenFamRow 3 26)

/-- Stored row `27` of the even family `3`. -/
def evFam3_27 : ℕ :=
  nat_literal_priv% (evenFamRow 3 27)

/-- Stored row `28` of the even family `3`. -/
def evFam3_28 : ℕ :=
  nat_literal_priv% (evenFamRow 3 28)

/-- Stored row `29` of the even family `3`. -/
def evFam3_29 : ℕ :=
  nat_literal_priv% (evenFamRow 3 29)

/-- Stored row `30` of the even family `3`. -/
def evFam3_30 : ℕ :=
  nat_literal_priv% (evenFamRow 3 30)

/-- Stored row `31` of the even family `3`. -/
def evFam3_31 : ℕ :=
  nat_literal_priv% (evenFamRow 3 31)

/-- Stored row `32` of the even family `3`. -/
def evFam3_32 : ℕ :=
  nat_literal_priv% (evenFamRow 3 32)

/-- Stored row `33` of the even family `3`. -/
def evFam3_33 : ℕ :=
  nat_literal_priv% (evenFamRow 3 33)

/-- Stored row `34` of the even family `3`. -/
def evFam3_34 : ℕ :=
  nat_literal_priv% (evenFamRow 3 34)

/-- Stored row `35` of the even family `3`. -/
def evFam3_35 : ℕ :=
  nat_literal_priv% (evenFamRow 3 35)

/-- Stored row `36` of the even family `3`. -/
def evFam3_36 : ℕ :=
  nat_literal_priv% (evenFamRow 3 36)

/-- Stored row `37` of the even family `3`. -/
def evFam3_37 : ℕ :=
  nat_literal_priv% (evenFamRow 3 37)

/-- Stored row `38` of the even family `3`. -/
def evFam3_38 : ℕ :=
  nat_literal_priv% (evenFamRow 3 38)

/-- Stored row `39` of the even family `3`. -/
def evFam3_39 : ℕ :=
  nat_literal_priv% (evenFamRow 3 39)

/-- Stored row `40` of the even family `3`. -/
def evFam3_40 : ℕ :=
  nat_literal_priv% (evenFamRow 3 40)

/-- Stored row `41` of the even family `3`. -/
def evFam3_41 : ℕ :=
  nat_literal_priv% (evenFamRow 3 41)

/-- Stored row `42` of the even family `3`. -/
def evFam3_42 : ℕ :=
  nat_literal_priv% (evenFamRow 3 42)

/-- Stored row `43` of the even family `3`. -/
def evFam3_43 : ℕ :=
  nat_literal_priv% (evenFamRow 3 43)

/-- Stored row `44` of the even family `3`. -/
def evFam3_44 : ℕ :=
  nat_literal_priv% (evenFamRow 3 44)

/-- Stored row `45` of the even family `3`. -/
def evFam3_45 : ℕ :=
  nat_literal_priv% (evenFamRow 3 45)

/-- Stored row `46` of the even family `3`. -/
def evFam3_46 : ℕ :=
  nat_literal_priv% (evenFamRow 3 46)

/-- Stored row `47` of the even family `3`. -/
def evFam3_47 : ℕ :=
  nat_literal_priv% (evenFamRow 3 47)

/-- Stored row `48` of the even family `3`. -/
def evFam3_48 : ℕ :=
  nat_literal_priv% (evenFamRow 3 48)

/-- Stored row `49` of the even family `3`. -/
def evFam3_49 : ℕ :=
  nat_literal_priv% (evenFamRow 3 49)

/-- Stored row `50` of the even family `3`. -/
def evFam3_50 : ℕ :=
  nat_literal_priv% (evenFamRow 3 50)

/-- Stored row `51` of the even family `3`. -/
def evFam3_51 : ℕ :=
  nat_literal_priv% (evenFamRow 3 51)

/-- Stored row `52` of the even family `3`. -/
def evFam3_52 : ℕ :=
  nat_literal_priv% (evenFamRow 3 52)

/-- Stored row `53` of the even family `3`. -/
def evFam3_53 : ℕ :=
  nat_literal_priv% (evenFamRow 3 53)

/-- Stored row `54` of the even family `3`. -/
def evFam3_54 : ℕ :=
  nat_literal_priv% (evenFamRow 3 54)

/-- Stored row `55` of the even family `3`. -/
def evFam3_55 : ℕ :=
  nat_literal_priv% (evenFamRow 3 55)

/-- Stored row `56` of the even family `3`. -/
def evFam3_56 : ℕ :=
  nat_literal_priv% (evenFamRow 3 56)

/-- Stored row `57` of the even family `3`. -/
def evFam3_57 : ℕ :=
  nat_literal_priv% (evenFamRow 3 57)

/-- Stored row `58` of the even family `3`. -/
def evFam3_58 : ℕ :=
  nat_literal_priv% (evenFamRow 3 58)

/-- Stored row `59` of the even family `3`. -/
def evFam3_59 : ℕ :=
  nat_literal_priv% (evenFamRow 3 59)

/-- Stored row `60` of the even family `3`. -/
def evFam3_60 : ℕ :=
  nat_literal_priv% (evenFamRow 3 60)

/-- Stored row `61` of the even family `3`. -/
def evFam3_61 : ℕ :=
  nat_literal_priv% (evenFamRow 3 61)

/-- Stored row `62` of the even family `3`. -/
def evFam3_62 : ℕ :=
  nat_literal_priv% (evenFamRow 3 62)

/-- Stored row `63` of the even family `3`. -/
def evFam3_63 : ℕ :=
  nat_literal_priv% (evenFamRow 3 63)

/-- Stored row `64` of the even family `3`. -/
def evFam3_64 : ℕ :=
  nat_literal_priv% (evenFamRow 3 64)

/-- Stored row `65` of the even family `3`. -/
def evFam3_65 : ℕ :=
  nat_literal_priv% (evenFamRow 3 65)

/-- Stored row `66` of the even family `3`. -/
def evFam3_66 : ℕ :=
  nat_literal_priv% (evenFamRow 3 66)

/-- Stored row `67` of the even family `3`. -/
def evFam3_67 : ℕ :=
  nat_literal_priv% (evenFamRow 3 67)

/-- Stored row `68` of the even family `3`. -/
def evFam3_68 : ℕ :=
  nat_literal_priv% (evenFamRow 3 68)

/-- Stored row `69` of the even family `3`. -/
def evFam3_69 : ℕ :=
  nat_literal_priv% (evenFamRow 3 69)

/-- Stored row `70` of the even family `3`. -/
def evFam3_70 : ℕ :=
  nat_literal_priv% (evenFamRow 3 70)

/-- Stored row `71` of the even family `3`. -/
def evFam3_71 : ℕ :=
  nat_literal_priv% (evenFamRow 3 71)

/-- Stored row `72` of the even family `3`. -/
def evFam3_72 : ℕ :=
  nat_literal_priv% (evenFamRow 3 72)

/-- Stored row `73` of the even family `3`. -/
def evFam3_73 : ℕ :=
  nat_literal_priv% (evenFamRow 3 73)

/-- Stored row `74` of the even family `3`. -/
def evFam3_74 : ℕ :=
  nat_literal_priv% (evenFamRow 3 74)

/-- Stored row `75` of the even family `3`. -/
def evFam3_75 : ℕ :=
  nat_literal_priv% (evenFamRow 3 75)

/-- Stored row `76` of the even family `3`. -/
def evFam3_76 : ℕ :=
  nat_literal_priv% (evenFamRow 3 76)

/-- Stored row `77` of the even family `3`. -/
def evFam3_77 : ℕ :=
  nat_literal_priv% (evenFamRow 3 77)

/-- Stored row `78` of the even family `3`. -/
def evFam3_78 : ℕ :=
  nat_literal_priv% (evenFamRow 3 78)

/-- Stored row `79` of the even family `3`. -/
def evFam3_79 : ℕ :=
  nat_literal_priv% (evenFamRow 3 79)

/-- Stored row `80` of the even family `3`. -/
def evFam3_80 : ℕ :=
  nat_literal_priv% (evenFamRow 3 80)

/-- Stored row `81` of the even family `3`. -/
def evFam3_81 : ℕ :=
  nat_literal_priv% (evenFamRow 3 81)

/-- Stored row `82` of the even family `3`. -/
def evFam3_82 : ℕ :=
  nat_literal_priv% (evenFamRow 3 82)

/-- Stored row `83` of the even family `3`. -/
def evFam3_83 : ℕ :=
  nat_literal_priv% (evenFamRow 3 83)

/-- Stored row `84` of the even family `3`. -/
def evFam3_84 : ℕ :=
  nat_literal_priv% (evenFamRow 3 84)

/-- Stored row `85` of the even family `3`. -/
def evFam3_85 : ℕ :=
  nat_literal_priv% (evenFamRow 3 85)

/-- Stored row `86` of the even family `3`. -/
def evFam3_86 : ℕ :=
  nat_literal_priv% (evenFamRow 3 86)

/-- Stored row `87` of the even family `3`. -/
def evFam3_87 : ℕ :=
  nat_literal_priv% (evenFamRow 3 87)

/-- Stored row `88` of the even family `3`. -/
def evFam3_88 : ℕ :=
  nat_literal_priv% (evenFamRow 3 88)

/-- Stored row `89` of the even family `3`. -/
def evFam3_89 : ℕ :=
  nat_literal_priv% (evenFamRow 3 89)

/-- Stored row `90` of the even family `3`. -/
def evFam3_90 : ℕ :=
  nat_literal_priv% (evenFamRow 3 90)

/-- Stored row `91` of the even family `3`. -/
def evFam3_91 : ℕ :=
  nat_literal_priv% (evenFamRow 3 91)

/-- Stored row `92` of the even family `3`. -/
def evFam3_92 : ℕ :=
  nat_literal_priv% (evenFamRow 3 92)

/-- Stored row `93` of the even family `3`. -/
def evFam3_93 : ℕ :=
  nat_literal_priv% (evenFamRow 3 93)

/-- Stored row `94` of the even family `3`. -/
def evFam3_94 : ℕ :=
  nat_literal_priv% (evenFamRow 3 94)

/-- Stored row `95` of the even family `3`. -/
def evFam3_95 : ℕ :=
  nat_literal_priv% (evenFamRow 3 95)

/-- Stored row `96` of the even family `3`. -/
def evFam3_96 : ℕ :=
  nat_literal_priv% (evenFamRow 3 96)

/-- Stored row `97` of the even family `3`. -/
def evFam3_97 : ℕ :=
  nat_literal_priv% (evenFamRow 3 97)

/-- Stored row `98` of the even family `3`. -/
def evFam3_98 : ℕ :=
  nat_literal_priv% (evenFamRow 3 98)

/-- Stored row `99` of the even family `3`. -/
def evFam3_99 : ℕ :=
  nat_literal_priv% (evenFamRow 3 99)

/-- Stored row `100` of the even family `3`. -/
def evFam3_100 : ℕ :=
  nat_literal_priv% (evenFamRow 3 100)

/-- Stored row `101` of the even family `3`. -/
def evFam3_101 : ℕ :=
  nat_literal_priv% (evenFamRow 3 101)

/-- Stored row `102` of the even family `3`. -/
def evFam3_102 : ℕ :=
  nat_literal_priv% (evenFamRow 3 102)

/-- Stored row `103` of the even family `3`. -/
def evFam3_103 : ℕ :=
  nat_literal_priv% (evenFamRow 3 103)

/-- Stored row `104` of the even family `3`. -/
def evFam3_104 : ℕ :=
  nat_literal_priv% (evenFamRow 3 104)

/-- Stored row `105` of the even family `3`. -/
def evFam3_105 : ℕ :=
  nat_literal_priv% (evenFamRow 3 105)

/-- Stored row `106` of the even family `3`. -/
def evFam3_106 : ℕ :=
  nat_literal_priv% (evenFamRow 3 106)

/-- Stored row `107` of the even family `3`. -/
def evFam3_107 : ℕ :=
  nat_literal_priv% (evenFamRow 3 107)

/-- Stored row `108` of the even family `3`. -/
def evFam3_108 : ℕ :=
  nat_literal_priv% (evenFamRow 3 108)

/-- Stored row `109` of the even family `3`. -/
def evFam3_109 : ℕ :=
  nat_literal_priv% (evenFamRow 3 109)

/-- Stored row `110` of the even family `3`. -/
def evFam3_110 : ℕ :=
  nat_literal_priv% (evenFamRow 3 110)

/-- Stored row `111` of the even family `3`. -/
def evFam3_111 : ℕ :=
  nat_literal_priv% (evenFamRow 3 111)

/-- Stored row `112` of the even family `3`. -/
def evFam3_112 : ℕ :=
  nat_literal_priv% (evenFamRow 3 112)

/-- Stored row `113` of the even family `3`. -/
def evFam3_113 : ℕ :=
  nat_literal_priv% (evenFamRow 3 113)

/-- Stored row `114` of the even family `3`. -/
def evFam3_114 : ℕ :=
  nat_literal_priv% (evenFamRow 3 114)

/-- Stored row `115` of the even family `3`. -/
def evFam3_115 : ℕ :=
  nat_literal_priv% (evenFamRow 3 115)

/-- Stored row `116` of the even family `3`. -/
def evFam3_116 : ℕ :=
  nat_literal_priv% (evenFamRow 3 116)

/-- Stored row `117` of the even family `3`. -/
def evFam3_117 : ℕ :=
  nat_literal_priv% (evenFamRow 3 117)

/-- Stored row `118` of the even family `3`. -/
def evFam3_118 : ℕ :=
  nat_literal_priv% (evenFamRow 3 118)

/-- Stored row `119` of the even family `3`. -/
def evFam3_119 : ℕ :=
  nat_literal_priv% (evenFamRow 3 119)

/-- Stored row `120` of the even family `3`. -/
def evFam3_120 : ℕ :=
  nat_literal_priv% (evenFamRow 3 120)

/-- Stored row `121` of the even family `3`. -/
def evFam3_121 : ℕ :=
  nat_literal_priv% (evenFamRow 3 121)

/-- Stored row `122` of the even family `3`. -/
def evFam3_122 : ℕ :=
  nat_literal_priv% (evenFamRow 3 122)

/-- Stored row `123` of the even family `3`. -/
def evFam3_123 : ℕ :=
  nat_literal_priv% (evenFamRow 3 123)

/-- Stored row `124` of the even family `3`. -/
def evFam3_124 : ℕ :=
  nat_literal_priv% (evenFamRow 3 124)

/-- Stored row `125` of the even family `3`. -/
def evFam3_125 : ℕ :=
  nat_literal_priv% (evenFamRow 3 125)

/-- Stored row `126` of the even family `3`. -/
def evFam3_126 : ℕ :=
  nat_literal_priv% (evenFamRow 3 126)

/-- Stored row `127` of the even family `3`. -/
def evFam3_127 : ℕ :=
  nat_literal_priv% (evenFamRow 3 127)

/-- Stored row `128` of the even family `3`. -/
def evFam3_128 : ℕ :=
  nat_literal_priv% (evenFamRow 3 128)

/-- Stored row `129` of the even family `3`. -/
def evFam3_129 : ℕ :=
  nat_literal_priv% (evenFamRow 3 129)

/-- Stored row `130` of the even family `3`. -/
def evFam3_130 : ℕ :=
  nat_literal_priv% (evenFamRow 3 130)

/-- Stored row `131` of the even family `3`. -/
def evFam3_131 : ℕ :=
  nat_literal_priv% (evenFamRow 3 131)

/-- Stored row `132` of the even family `3`. -/
def evFam3_132 : ℕ :=
  nat_literal_priv% (evenFamRow 3 132)

/-- Stored row `133` of the even family `3`. -/
def evFam3_133 : ℕ :=
  nat_literal_priv% (evenFamRow 3 133)

/-- Stored row `134` of the even family `3`. -/
def evFam3_134 : ℕ :=
  nat_literal_priv% (evenFamRow 3 134)

/-- Stored row `135` of the even family `3`. -/
def evFam3_135 : ℕ :=
  nat_literal_priv% (evenFamRow 3 135)

/-- Stored row `136` of the even family `3`. -/
def evFam3_136 : ℕ :=
  nat_literal_priv% (evenFamRow 3 136)

/-- Stored row `137` of the even family `3`. -/
def evFam3_137 : ℕ :=
  nat_literal_priv% (evenFamRow 3 137)

/-- Stored row `138` of the even family `3`. -/
def evFam3_138 : ℕ :=
  nat_literal_priv% (evenFamRow 3 138)

/-- Stored row `139` of the even family `3`. -/
def evFam3_139 : ℕ :=
  nat_literal_priv% (evenFamRow 3 139)

/-- Stored row `140` of the even family `3`. -/
def evFam3_140 : ℕ :=
  nat_literal_priv% (evenFamRow 3 140)

/-- Stored row `141` of the even family `3`. -/
def evFam3_141 : ℕ :=
  nat_literal_priv% (evenFamRow 3 141)

/-- Stored row `142` of the even family `3`. -/
def evFam3_142 : ℕ :=
  nat_literal_priv% (evenFamRow 3 142)

/-- Stored row `143` of the even family `3`. -/
def evFam3_143 : ℕ :=
  nat_literal_priv% (evenFamRow 3 143)

/-- Stored row `144` of the even family `3`. -/
def evFam3_144 : ℕ :=
  nat_literal_priv% (evenFamRow 3 144)

/-- Stored row `145` of the even family `3`. -/
def evFam3_145 : ℕ :=
  nat_literal_priv% (evenFamRow 3 145)

/-- Stored row `146` of the even family `3`. -/
def evFam3_146 : ℕ :=
  nat_literal_priv% (evenFamRow 3 146)

/-- Stored row `147` of the even family `3`. -/
def evFam3_147 : ℕ :=
  nat_literal_priv% (evenFamRow 3 147)

/-- Stored row `148` of the even family `3`. -/
def evFam3_148 : ℕ :=
  nat_literal_priv% (evenFamRow 3 148)

/-- Stored row `149` of the even family `3`. -/
def evFam3_149 : ℕ :=
  nat_literal_priv% (evenFamRow 3 149)

/-- The stored rows of the even family `3` from the first. -/
def evFamList3 : List ℕ :=
  [evFam3_0, evFam3_1, evFam3_2, evFam3_3, evFam3_4, evFam3_5, evFam3_6, evFam3_7, evFam3_8,
    evFam3_9, evFam3_10, evFam3_11, evFam3_12, evFam3_13, evFam3_14, evFam3_15, evFam3_16,
    evFam3_17, evFam3_18, evFam3_19, evFam3_20, evFam3_21, evFam3_22, evFam3_23, evFam3_24,
    evFam3_25, evFam3_26, evFam3_27, evFam3_28, evFam3_29, evFam3_30, evFam3_31, evFam3_32,
    evFam3_33, evFam3_34, evFam3_35, evFam3_36, evFam3_37, evFam3_38, evFam3_39, evFam3_40,
    evFam3_41, evFam3_42, evFam3_43, evFam3_44, evFam3_45, evFam3_46, evFam3_47, evFam3_48,
    evFam3_49, evFam3_50, evFam3_51, evFam3_52, evFam3_53, evFam3_54, evFam3_55, evFam3_56,
    evFam3_57, evFam3_58, evFam3_59, evFam3_60, evFam3_61, evFam3_62, evFam3_63, evFam3_64,
    evFam3_65, evFam3_66, evFam3_67, evFam3_68, evFam3_69, evFam3_70, evFam3_71, evFam3_72,
    evFam3_73, evFam3_74, evFam3_75, evFam3_76, evFam3_77, evFam3_78, evFam3_79, evFam3_80,
    evFam3_81, evFam3_82, evFam3_83, evFam3_84, evFam3_85, evFam3_86, evFam3_87, evFam3_88,
    evFam3_89, evFam3_90, evFam3_91, evFam3_92, evFam3_93, evFam3_94, evFam3_95, evFam3_96,
    evFam3_97, evFam3_98, evFam3_99, evFam3_100, evFam3_101, evFam3_102, evFam3_103, evFam3_104,
    evFam3_105, evFam3_106, evFam3_107, evFam3_108, evFam3_109, evFam3_110, evFam3_111, evFam3_112,
    evFam3_113, evFam3_114, evFam3_115, evFam3_116, evFam3_117, evFam3_118, evFam3_119, evFam3_120,
    evFam3_121, evFam3_122, evFam3_123, evFam3_124, evFam3_125, evFam3_126, evFam3_127, evFam3_128,
    evFam3_129, evFam3_130, evFam3_131, evFam3_132, evFam3_133, evFam3_134, evFam3_135, evFam3_136,
    evFam3_137, evFam3_138, evFam3_139, evFam3_140, evFam3_141, evFam3_142, evFam3_143, evFam3_144,
    evFam3_145, evFam3_146, evFam3_147, evFam3_148, evFam3_149]

/-- The sum of the stored rows of the even family `3`. -/
def evFamSum3 : ℕ :=
  nat_literal_priv% (listRowSum evFamList3)

end NavierStokes.Nonuniqueness.EvenResidual
