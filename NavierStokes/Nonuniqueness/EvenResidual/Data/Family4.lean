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
# Stored angular rows of the even residual kernel, family 4

The 150 packed rows `evenFamRow 4 l`, `l < 150`, of the even family `4` (the pressure derivative
rows), computed during elaboration, their list from the first and its sum. Written by
`Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored row `0` of the even family `4`. -/
def evFam4_0 : ℕ :=
  nat_literal_priv% (evenFamRow 4 0)

/-- Stored row `1` of the even family `4`. -/
def evFam4_1 : ℕ :=
  nat_literal_priv% (evenFamRow 4 1)

/-- Stored row `2` of the even family `4`. -/
def evFam4_2 : ℕ :=
  nat_literal_priv% (evenFamRow 4 2)

/-- Stored row `3` of the even family `4`. -/
def evFam4_3 : ℕ :=
  nat_literal_priv% (evenFamRow 4 3)

/-- Stored row `4` of the even family `4`. -/
def evFam4_4 : ℕ :=
  nat_literal_priv% (evenFamRow 4 4)

/-- Stored row `5` of the even family `4`. -/
def evFam4_5 : ℕ :=
  nat_literal_priv% (evenFamRow 4 5)

/-- Stored row `6` of the even family `4`. -/
def evFam4_6 : ℕ :=
  nat_literal_priv% (evenFamRow 4 6)

/-- Stored row `7` of the even family `4`. -/
def evFam4_7 : ℕ :=
  nat_literal_priv% (evenFamRow 4 7)

/-- Stored row `8` of the even family `4`. -/
def evFam4_8 : ℕ :=
  nat_literal_priv% (evenFamRow 4 8)

/-- Stored row `9` of the even family `4`. -/
def evFam4_9 : ℕ :=
  nat_literal_priv% (evenFamRow 4 9)

/-- Stored row `10` of the even family `4`. -/
def evFam4_10 : ℕ :=
  nat_literal_priv% (evenFamRow 4 10)

/-- Stored row `11` of the even family `4`. -/
def evFam4_11 : ℕ :=
  nat_literal_priv% (evenFamRow 4 11)

/-- Stored row `12` of the even family `4`. -/
def evFam4_12 : ℕ :=
  nat_literal_priv% (evenFamRow 4 12)

/-- Stored row `13` of the even family `4`. -/
def evFam4_13 : ℕ :=
  nat_literal_priv% (evenFamRow 4 13)

/-- Stored row `14` of the even family `4`. -/
def evFam4_14 : ℕ :=
  nat_literal_priv% (evenFamRow 4 14)

/-- Stored row `15` of the even family `4`. -/
def evFam4_15 : ℕ :=
  nat_literal_priv% (evenFamRow 4 15)

/-- Stored row `16` of the even family `4`. -/
def evFam4_16 : ℕ :=
  nat_literal_priv% (evenFamRow 4 16)

/-- Stored row `17` of the even family `4`. -/
def evFam4_17 : ℕ :=
  nat_literal_priv% (evenFamRow 4 17)

/-- Stored row `18` of the even family `4`. -/
def evFam4_18 : ℕ :=
  nat_literal_priv% (evenFamRow 4 18)

/-- Stored row `19` of the even family `4`. -/
def evFam4_19 : ℕ :=
  nat_literal_priv% (evenFamRow 4 19)

/-- Stored row `20` of the even family `4`. -/
def evFam4_20 : ℕ :=
  nat_literal_priv% (evenFamRow 4 20)

/-- Stored row `21` of the even family `4`. -/
def evFam4_21 : ℕ :=
  nat_literal_priv% (evenFamRow 4 21)

/-- Stored row `22` of the even family `4`. -/
def evFam4_22 : ℕ :=
  nat_literal_priv% (evenFamRow 4 22)

/-- Stored row `23` of the even family `4`. -/
def evFam4_23 : ℕ :=
  nat_literal_priv% (evenFamRow 4 23)

/-- Stored row `24` of the even family `4`. -/
def evFam4_24 : ℕ :=
  nat_literal_priv% (evenFamRow 4 24)

/-- Stored row `25` of the even family `4`. -/
def evFam4_25 : ℕ :=
  nat_literal_priv% (evenFamRow 4 25)

/-- Stored row `26` of the even family `4`. -/
def evFam4_26 : ℕ :=
  nat_literal_priv% (evenFamRow 4 26)

/-- Stored row `27` of the even family `4`. -/
def evFam4_27 : ℕ :=
  nat_literal_priv% (evenFamRow 4 27)

/-- Stored row `28` of the even family `4`. -/
def evFam4_28 : ℕ :=
  nat_literal_priv% (evenFamRow 4 28)

/-- Stored row `29` of the even family `4`. -/
def evFam4_29 : ℕ :=
  nat_literal_priv% (evenFamRow 4 29)

/-- Stored row `30` of the even family `4`. -/
def evFam4_30 : ℕ :=
  nat_literal_priv% (evenFamRow 4 30)

/-- Stored row `31` of the even family `4`. -/
def evFam4_31 : ℕ :=
  nat_literal_priv% (evenFamRow 4 31)

/-- Stored row `32` of the even family `4`. -/
def evFam4_32 : ℕ :=
  nat_literal_priv% (evenFamRow 4 32)

/-- Stored row `33` of the even family `4`. -/
def evFam4_33 : ℕ :=
  nat_literal_priv% (evenFamRow 4 33)

/-- Stored row `34` of the even family `4`. -/
def evFam4_34 : ℕ :=
  nat_literal_priv% (evenFamRow 4 34)

/-- Stored row `35` of the even family `4`. -/
def evFam4_35 : ℕ :=
  nat_literal_priv% (evenFamRow 4 35)

/-- Stored row `36` of the even family `4`. -/
def evFam4_36 : ℕ :=
  nat_literal_priv% (evenFamRow 4 36)

/-- Stored row `37` of the even family `4`. -/
def evFam4_37 : ℕ :=
  nat_literal_priv% (evenFamRow 4 37)

/-- Stored row `38` of the even family `4`. -/
def evFam4_38 : ℕ :=
  nat_literal_priv% (evenFamRow 4 38)

/-- Stored row `39` of the even family `4`. -/
def evFam4_39 : ℕ :=
  nat_literal_priv% (evenFamRow 4 39)

/-- Stored row `40` of the even family `4`. -/
def evFam4_40 : ℕ :=
  nat_literal_priv% (evenFamRow 4 40)

/-- Stored row `41` of the even family `4`. -/
def evFam4_41 : ℕ :=
  nat_literal_priv% (evenFamRow 4 41)

/-- Stored row `42` of the even family `4`. -/
def evFam4_42 : ℕ :=
  nat_literal_priv% (evenFamRow 4 42)

/-- Stored row `43` of the even family `4`. -/
def evFam4_43 : ℕ :=
  nat_literal_priv% (evenFamRow 4 43)

/-- Stored row `44` of the even family `4`. -/
def evFam4_44 : ℕ :=
  nat_literal_priv% (evenFamRow 4 44)

/-- Stored row `45` of the even family `4`. -/
def evFam4_45 : ℕ :=
  nat_literal_priv% (evenFamRow 4 45)

/-- Stored row `46` of the even family `4`. -/
def evFam4_46 : ℕ :=
  nat_literal_priv% (evenFamRow 4 46)

/-- Stored row `47` of the even family `4`. -/
def evFam4_47 : ℕ :=
  nat_literal_priv% (evenFamRow 4 47)

/-- Stored row `48` of the even family `4`. -/
def evFam4_48 : ℕ :=
  nat_literal_priv% (evenFamRow 4 48)

/-- Stored row `49` of the even family `4`. -/
def evFam4_49 : ℕ :=
  nat_literal_priv% (evenFamRow 4 49)

/-- Stored row `50` of the even family `4`. -/
def evFam4_50 : ℕ :=
  nat_literal_priv% (evenFamRow 4 50)

/-- Stored row `51` of the even family `4`. -/
def evFam4_51 : ℕ :=
  nat_literal_priv% (evenFamRow 4 51)

/-- Stored row `52` of the even family `4`. -/
def evFam4_52 : ℕ :=
  nat_literal_priv% (evenFamRow 4 52)

/-- Stored row `53` of the even family `4`. -/
def evFam4_53 : ℕ :=
  nat_literal_priv% (evenFamRow 4 53)

/-- Stored row `54` of the even family `4`. -/
def evFam4_54 : ℕ :=
  nat_literal_priv% (evenFamRow 4 54)

/-- Stored row `55` of the even family `4`. -/
def evFam4_55 : ℕ :=
  nat_literal_priv% (evenFamRow 4 55)

/-- Stored row `56` of the even family `4`. -/
def evFam4_56 : ℕ :=
  nat_literal_priv% (evenFamRow 4 56)

/-- Stored row `57` of the even family `4`. -/
def evFam4_57 : ℕ :=
  nat_literal_priv% (evenFamRow 4 57)

/-- Stored row `58` of the even family `4`. -/
def evFam4_58 : ℕ :=
  nat_literal_priv% (evenFamRow 4 58)

/-- Stored row `59` of the even family `4`. -/
def evFam4_59 : ℕ :=
  nat_literal_priv% (evenFamRow 4 59)

/-- Stored row `60` of the even family `4`. -/
def evFam4_60 : ℕ :=
  nat_literal_priv% (evenFamRow 4 60)

/-- Stored row `61` of the even family `4`. -/
def evFam4_61 : ℕ :=
  nat_literal_priv% (evenFamRow 4 61)

/-- Stored row `62` of the even family `4`. -/
def evFam4_62 : ℕ :=
  nat_literal_priv% (evenFamRow 4 62)

/-- Stored row `63` of the even family `4`. -/
def evFam4_63 : ℕ :=
  nat_literal_priv% (evenFamRow 4 63)

/-- Stored row `64` of the even family `4`. -/
def evFam4_64 : ℕ :=
  nat_literal_priv% (evenFamRow 4 64)

/-- Stored row `65` of the even family `4`. -/
def evFam4_65 : ℕ :=
  nat_literal_priv% (evenFamRow 4 65)

/-- Stored row `66` of the even family `4`. -/
def evFam4_66 : ℕ :=
  nat_literal_priv% (evenFamRow 4 66)

/-- Stored row `67` of the even family `4`. -/
def evFam4_67 : ℕ :=
  nat_literal_priv% (evenFamRow 4 67)

/-- Stored row `68` of the even family `4`. -/
def evFam4_68 : ℕ :=
  nat_literal_priv% (evenFamRow 4 68)

/-- Stored row `69` of the even family `4`. -/
def evFam4_69 : ℕ :=
  nat_literal_priv% (evenFamRow 4 69)

/-- Stored row `70` of the even family `4`. -/
def evFam4_70 : ℕ :=
  nat_literal_priv% (evenFamRow 4 70)

/-- Stored row `71` of the even family `4`. -/
def evFam4_71 : ℕ :=
  nat_literal_priv% (evenFamRow 4 71)

/-- Stored row `72` of the even family `4`. -/
def evFam4_72 : ℕ :=
  nat_literal_priv% (evenFamRow 4 72)

/-- Stored row `73` of the even family `4`. -/
def evFam4_73 : ℕ :=
  nat_literal_priv% (evenFamRow 4 73)

/-- Stored row `74` of the even family `4`. -/
def evFam4_74 : ℕ :=
  nat_literal_priv% (evenFamRow 4 74)

/-- Stored row `75` of the even family `4`. -/
def evFam4_75 : ℕ :=
  nat_literal_priv% (evenFamRow 4 75)

/-- Stored row `76` of the even family `4`. -/
def evFam4_76 : ℕ :=
  nat_literal_priv% (evenFamRow 4 76)

/-- Stored row `77` of the even family `4`. -/
def evFam4_77 : ℕ :=
  nat_literal_priv% (evenFamRow 4 77)

/-- Stored row `78` of the even family `4`. -/
def evFam4_78 : ℕ :=
  nat_literal_priv% (evenFamRow 4 78)

/-- Stored row `79` of the even family `4`. -/
def evFam4_79 : ℕ :=
  nat_literal_priv% (evenFamRow 4 79)

/-- Stored row `80` of the even family `4`. -/
def evFam4_80 : ℕ :=
  nat_literal_priv% (evenFamRow 4 80)

/-- Stored row `81` of the even family `4`. -/
def evFam4_81 : ℕ :=
  nat_literal_priv% (evenFamRow 4 81)

/-- Stored row `82` of the even family `4`. -/
def evFam4_82 : ℕ :=
  nat_literal_priv% (evenFamRow 4 82)

/-- Stored row `83` of the even family `4`. -/
def evFam4_83 : ℕ :=
  nat_literal_priv% (evenFamRow 4 83)

/-- Stored row `84` of the even family `4`. -/
def evFam4_84 : ℕ :=
  nat_literal_priv% (evenFamRow 4 84)

/-- Stored row `85` of the even family `4`. -/
def evFam4_85 : ℕ :=
  nat_literal_priv% (evenFamRow 4 85)

/-- Stored row `86` of the even family `4`. -/
def evFam4_86 : ℕ :=
  nat_literal_priv% (evenFamRow 4 86)

/-- Stored row `87` of the even family `4`. -/
def evFam4_87 : ℕ :=
  nat_literal_priv% (evenFamRow 4 87)

/-- Stored row `88` of the even family `4`. -/
def evFam4_88 : ℕ :=
  nat_literal_priv% (evenFamRow 4 88)

/-- Stored row `89` of the even family `4`. -/
def evFam4_89 : ℕ :=
  nat_literal_priv% (evenFamRow 4 89)

/-- Stored row `90` of the even family `4`. -/
def evFam4_90 : ℕ :=
  nat_literal_priv% (evenFamRow 4 90)

/-- Stored row `91` of the even family `4`. -/
def evFam4_91 : ℕ :=
  nat_literal_priv% (evenFamRow 4 91)

/-- Stored row `92` of the even family `4`. -/
def evFam4_92 : ℕ :=
  nat_literal_priv% (evenFamRow 4 92)

/-- Stored row `93` of the even family `4`. -/
def evFam4_93 : ℕ :=
  nat_literal_priv% (evenFamRow 4 93)

/-- Stored row `94` of the even family `4`. -/
def evFam4_94 : ℕ :=
  nat_literal_priv% (evenFamRow 4 94)

/-- Stored row `95` of the even family `4`. -/
def evFam4_95 : ℕ :=
  nat_literal_priv% (evenFamRow 4 95)

/-- Stored row `96` of the even family `4`. -/
def evFam4_96 : ℕ :=
  nat_literal_priv% (evenFamRow 4 96)

/-- Stored row `97` of the even family `4`. -/
def evFam4_97 : ℕ :=
  nat_literal_priv% (evenFamRow 4 97)

/-- Stored row `98` of the even family `4`. -/
def evFam4_98 : ℕ :=
  nat_literal_priv% (evenFamRow 4 98)

/-- Stored row `99` of the even family `4`. -/
def evFam4_99 : ℕ :=
  nat_literal_priv% (evenFamRow 4 99)

/-- Stored row `100` of the even family `4`. -/
def evFam4_100 : ℕ :=
  nat_literal_priv% (evenFamRow 4 100)

/-- Stored row `101` of the even family `4`. -/
def evFam4_101 : ℕ :=
  nat_literal_priv% (evenFamRow 4 101)

/-- Stored row `102` of the even family `4`. -/
def evFam4_102 : ℕ :=
  nat_literal_priv% (evenFamRow 4 102)

/-- Stored row `103` of the even family `4`. -/
def evFam4_103 : ℕ :=
  nat_literal_priv% (evenFamRow 4 103)

/-- Stored row `104` of the even family `4`. -/
def evFam4_104 : ℕ :=
  nat_literal_priv% (evenFamRow 4 104)

/-- Stored row `105` of the even family `4`. -/
def evFam4_105 : ℕ :=
  nat_literal_priv% (evenFamRow 4 105)

/-- Stored row `106` of the even family `4`. -/
def evFam4_106 : ℕ :=
  nat_literal_priv% (evenFamRow 4 106)

/-- Stored row `107` of the even family `4`. -/
def evFam4_107 : ℕ :=
  nat_literal_priv% (evenFamRow 4 107)

/-- Stored row `108` of the even family `4`. -/
def evFam4_108 : ℕ :=
  nat_literal_priv% (evenFamRow 4 108)

/-- Stored row `109` of the even family `4`. -/
def evFam4_109 : ℕ :=
  nat_literal_priv% (evenFamRow 4 109)

/-- Stored row `110` of the even family `4`. -/
def evFam4_110 : ℕ :=
  nat_literal_priv% (evenFamRow 4 110)

/-- Stored row `111` of the even family `4`. -/
def evFam4_111 : ℕ :=
  nat_literal_priv% (evenFamRow 4 111)

/-- Stored row `112` of the even family `4`. -/
def evFam4_112 : ℕ :=
  nat_literal_priv% (evenFamRow 4 112)

/-- Stored row `113` of the even family `4`. -/
def evFam4_113 : ℕ :=
  nat_literal_priv% (evenFamRow 4 113)

/-- Stored row `114` of the even family `4`. -/
def evFam4_114 : ℕ :=
  nat_literal_priv% (evenFamRow 4 114)

/-- Stored row `115` of the even family `4`. -/
def evFam4_115 : ℕ :=
  nat_literal_priv% (evenFamRow 4 115)

/-- Stored row `116` of the even family `4`. -/
def evFam4_116 : ℕ :=
  nat_literal_priv% (evenFamRow 4 116)

/-- Stored row `117` of the even family `4`. -/
def evFam4_117 : ℕ :=
  nat_literal_priv% (evenFamRow 4 117)

/-- Stored row `118` of the even family `4`. -/
def evFam4_118 : ℕ :=
  nat_literal_priv% (evenFamRow 4 118)

/-- Stored row `119` of the even family `4`. -/
def evFam4_119 : ℕ :=
  nat_literal_priv% (evenFamRow 4 119)

/-- Stored row `120` of the even family `4`. -/
def evFam4_120 : ℕ :=
  nat_literal_priv% (evenFamRow 4 120)

/-- Stored row `121` of the even family `4`. -/
def evFam4_121 : ℕ :=
  nat_literal_priv% (evenFamRow 4 121)

/-- Stored row `122` of the even family `4`. -/
def evFam4_122 : ℕ :=
  nat_literal_priv% (evenFamRow 4 122)

/-- Stored row `123` of the even family `4`. -/
def evFam4_123 : ℕ :=
  nat_literal_priv% (evenFamRow 4 123)

/-- Stored row `124` of the even family `4`. -/
def evFam4_124 : ℕ :=
  nat_literal_priv% (evenFamRow 4 124)

/-- Stored row `125` of the even family `4`. -/
def evFam4_125 : ℕ :=
  nat_literal_priv% (evenFamRow 4 125)

/-- Stored row `126` of the even family `4`. -/
def evFam4_126 : ℕ :=
  nat_literal_priv% (evenFamRow 4 126)

/-- Stored row `127` of the even family `4`. -/
def evFam4_127 : ℕ :=
  nat_literal_priv% (evenFamRow 4 127)

/-- Stored row `128` of the even family `4`. -/
def evFam4_128 : ℕ :=
  nat_literal_priv% (evenFamRow 4 128)

/-- Stored row `129` of the even family `4`. -/
def evFam4_129 : ℕ :=
  nat_literal_priv% (evenFamRow 4 129)

/-- Stored row `130` of the even family `4`. -/
def evFam4_130 : ℕ :=
  nat_literal_priv% (evenFamRow 4 130)

/-- Stored row `131` of the even family `4`. -/
def evFam4_131 : ℕ :=
  nat_literal_priv% (evenFamRow 4 131)

/-- Stored row `132` of the even family `4`. -/
def evFam4_132 : ℕ :=
  nat_literal_priv% (evenFamRow 4 132)

/-- Stored row `133` of the even family `4`. -/
def evFam4_133 : ℕ :=
  nat_literal_priv% (evenFamRow 4 133)

/-- Stored row `134` of the even family `4`. -/
def evFam4_134 : ℕ :=
  nat_literal_priv% (evenFamRow 4 134)

/-- Stored row `135` of the even family `4`. -/
def evFam4_135 : ℕ :=
  nat_literal_priv% (evenFamRow 4 135)

/-- Stored row `136` of the even family `4`. -/
def evFam4_136 : ℕ :=
  nat_literal_priv% (evenFamRow 4 136)

/-- Stored row `137` of the even family `4`. -/
def evFam4_137 : ℕ :=
  nat_literal_priv% (evenFamRow 4 137)

/-- Stored row `138` of the even family `4`. -/
def evFam4_138 : ℕ :=
  nat_literal_priv% (evenFamRow 4 138)

/-- Stored row `139` of the even family `4`. -/
def evFam4_139 : ℕ :=
  nat_literal_priv% (evenFamRow 4 139)

/-- Stored row `140` of the even family `4`. -/
def evFam4_140 : ℕ :=
  nat_literal_priv% (evenFamRow 4 140)

/-- Stored row `141` of the even family `4`. -/
def evFam4_141 : ℕ :=
  nat_literal_priv% (evenFamRow 4 141)

/-- Stored row `142` of the even family `4`. -/
def evFam4_142 : ℕ :=
  nat_literal_priv% (evenFamRow 4 142)

/-- Stored row `143` of the even family `4`. -/
def evFam4_143 : ℕ :=
  nat_literal_priv% (evenFamRow 4 143)

/-- Stored row `144` of the even family `4`. -/
def evFam4_144 : ℕ :=
  nat_literal_priv% (evenFamRow 4 144)

/-- Stored row `145` of the even family `4`. -/
def evFam4_145 : ℕ :=
  nat_literal_priv% (evenFamRow 4 145)

/-- Stored row `146` of the even family `4`. -/
def evFam4_146 : ℕ :=
  nat_literal_priv% (evenFamRow 4 146)

/-- Stored row `147` of the even family `4`. -/
def evFam4_147 : ℕ :=
  nat_literal_priv% (evenFamRow 4 147)

/-- Stored row `148` of the even family `4`. -/
def evFam4_148 : ℕ :=
  nat_literal_priv% (evenFamRow 4 148)

/-- Stored row `149` of the even family `4`. -/
def evFam4_149 : ℕ :=
  nat_literal_priv% (evenFamRow 4 149)

/-- The stored rows of the even family `4` from the first. -/
def evFamList4 : List ℕ :=
  [evFam4_0, evFam4_1, evFam4_2, evFam4_3, evFam4_4, evFam4_5, evFam4_6, evFam4_7, evFam4_8,
    evFam4_9, evFam4_10, evFam4_11, evFam4_12, evFam4_13, evFam4_14, evFam4_15, evFam4_16,
    evFam4_17, evFam4_18, evFam4_19, evFam4_20, evFam4_21, evFam4_22, evFam4_23, evFam4_24,
    evFam4_25, evFam4_26, evFam4_27, evFam4_28, evFam4_29, evFam4_30, evFam4_31, evFam4_32,
    evFam4_33, evFam4_34, evFam4_35, evFam4_36, evFam4_37, evFam4_38, evFam4_39, evFam4_40,
    evFam4_41, evFam4_42, evFam4_43, evFam4_44, evFam4_45, evFam4_46, evFam4_47, evFam4_48,
    evFam4_49, evFam4_50, evFam4_51, evFam4_52, evFam4_53, evFam4_54, evFam4_55, evFam4_56,
    evFam4_57, evFam4_58, evFam4_59, evFam4_60, evFam4_61, evFam4_62, evFam4_63, evFam4_64,
    evFam4_65, evFam4_66, evFam4_67, evFam4_68, evFam4_69, evFam4_70, evFam4_71, evFam4_72,
    evFam4_73, evFam4_74, evFam4_75, evFam4_76, evFam4_77, evFam4_78, evFam4_79, evFam4_80,
    evFam4_81, evFam4_82, evFam4_83, evFam4_84, evFam4_85, evFam4_86, evFam4_87, evFam4_88,
    evFam4_89, evFam4_90, evFam4_91, evFam4_92, evFam4_93, evFam4_94, evFam4_95, evFam4_96,
    evFam4_97, evFam4_98, evFam4_99, evFam4_100, evFam4_101, evFam4_102, evFam4_103, evFam4_104,
    evFam4_105, evFam4_106, evFam4_107, evFam4_108, evFam4_109, evFam4_110, evFam4_111, evFam4_112,
    evFam4_113, evFam4_114, evFam4_115, evFam4_116, evFam4_117, evFam4_118, evFam4_119, evFam4_120,
    evFam4_121, evFam4_122, evFam4_123, evFam4_124, evFam4_125, evFam4_126, evFam4_127, evFam4_128,
    evFam4_129, evFam4_130, evFam4_131, evFam4_132, evFam4_133, evFam4_134, evFam4_135, evFam4_136,
    evFam4_137, evFam4_138, evFam4_139, evFam4_140, evFam4_141, evFam4_142, evFam4_143, evFam4_144,
    evFam4_145, evFam4_146, evFam4_147, evFam4_148, evFam4_149]

/-- The sum of the stored rows of the even family `4`. -/
def evFamSum4 : ℕ :=
  nat_literal_priv% (listRowSum evFamList4)

end NavierStokes.Nonuniqueness.EvenResidual
