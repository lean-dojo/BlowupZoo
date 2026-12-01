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
# Stored angular rows of the even residual kernel, family 1

The 150 packed rows `evenFamRow 1 l`, `l < 150`, of the even family `1` (μ times the polar rows over
-2μ), computed during elaboration, their list from the first and its sum. Written by
`Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored row `0` of the even family `1`. -/
def evFam1_0 : ℕ :=
  nat_literal_priv% (evenFamRow 1 0)

/-- Stored row `1` of the even family `1`. -/
def evFam1_1 : ℕ :=
  nat_literal_priv% (evenFamRow 1 1)

/-- Stored row `2` of the even family `1`. -/
def evFam1_2 : ℕ :=
  nat_literal_priv% (evenFamRow 1 2)

/-- Stored row `3` of the even family `1`. -/
def evFam1_3 : ℕ :=
  nat_literal_priv% (evenFamRow 1 3)

/-- Stored row `4` of the even family `1`. -/
def evFam1_4 : ℕ :=
  nat_literal_priv% (evenFamRow 1 4)

/-- Stored row `5` of the even family `1`. -/
def evFam1_5 : ℕ :=
  nat_literal_priv% (evenFamRow 1 5)

/-- Stored row `6` of the even family `1`. -/
def evFam1_6 : ℕ :=
  nat_literal_priv% (evenFamRow 1 6)

/-- Stored row `7` of the even family `1`. -/
def evFam1_7 : ℕ :=
  nat_literal_priv% (evenFamRow 1 7)

/-- Stored row `8` of the even family `1`. -/
def evFam1_8 : ℕ :=
  nat_literal_priv% (evenFamRow 1 8)

/-- Stored row `9` of the even family `1`. -/
def evFam1_9 : ℕ :=
  nat_literal_priv% (evenFamRow 1 9)

/-- Stored row `10` of the even family `1`. -/
def evFam1_10 : ℕ :=
  nat_literal_priv% (evenFamRow 1 10)

/-- Stored row `11` of the even family `1`. -/
def evFam1_11 : ℕ :=
  nat_literal_priv% (evenFamRow 1 11)

/-- Stored row `12` of the even family `1`. -/
def evFam1_12 : ℕ :=
  nat_literal_priv% (evenFamRow 1 12)

/-- Stored row `13` of the even family `1`. -/
def evFam1_13 : ℕ :=
  nat_literal_priv% (evenFamRow 1 13)

/-- Stored row `14` of the even family `1`. -/
def evFam1_14 : ℕ :=
  nat_literal_priv% (evenFamRow 1 14)

/-- Stored row `15` of the even family `1`. -/
def evFam1_15 : ℕ :=
  nat_literal_priv% (evenFamRow 1 15)

/-- Stored row `16` of the even family `1`. -/
def evFam1_16 : ℕ :=
  nat_literal_priv% (evenFamRow 1 16)

/-- Stored row `17` of the even family `1`. -/
def evFam1_17 : ℕ :=
  nat_literal_priv% (evenFamRow 1 17)

/-- Stored row `18` of the even family `1`. -/
def evFam1_18 : ℕ :=
  nat_literal_priv% (evenFamRow 1 18)

/-- Stored row `19` of the even family `1`. -/
def evFam1_19 : ℕ :=
  nat_literal_priv% (evenFamRow 1 19)

/-- Stored row `20` of the even family `1`. -/
def evFam1_20 : ℕ :=
  nat_literal_priv% (evenFamRow 1 20)

/-- Stored row `21` of the even family `1`. -/
def evFam1_21 : ℕ :=
  nat_literal_priv% (evenFamRow 1 21)

/-- Stored row `22` of the even family `1`. -/
def evFam1_22 : ℕ :=
  nat_literal_priv% (evenFamRow 1 22)

/-- Stored row `23` of the even family `1`. -/
def evFam1_23 : ℕ :=
  nat_literal_priv% (evenFamRow 1 23)

/-- Stored row `24` of the even family `1`. -/
def evFam1_24 : ℕ :=
  nat_literal_priv% (evenFamRow 1 24)

/-- Stored row `25` of the even family `1`. -/
def evFam1_25 : ℕ :=
  nat_literal_priv% (evenFamRow 1 25)

/-- Stored row `26` of the even family `1`. -/
def evFam1_26 : ℕ :=
  nat_literal_priv% (evenFamRow 1 26)

/-- Stored row `27` of the even family `1`. -/
def evFam1_27 : ℕ :=
  nat_literal_priv% (evenFamRow 1 27)

/-- Stored row `28` of the even family `1`. -/
def evFam1_28 : ℕ :=
  nat_literal_priv% (evenFamRow 1 28)

/-- Stored row `29` of the even family `1`. -/
def evFam1_29 : ℕ :=
  nat_literal_priv% (evenFamRow 1 29)

/-- Stored row `30` of the even family `1`. -/
def evFam1_30 : ℕ :=
  nat_literal_priv% (evenFamRow 1 30)

/-- Stored row `31` of the even family `1`. -/
def evFam1_31 : ℕ :=
  nat_literal_priv% (evenFamRow 1 31)

/-- Stored row `32` of the even family `1`. -/
def evFam1_32 : ℕ :=
  nat_literal_priv% (evenFamRow 1 32)

/-- Stored row `33` of the even family `1`. -/
def evFam1_33 : ℕ :=
  nat_literal_priv% (evenFamRow 1 33)

/-- Stored row `34` of the even family `1`. -/
def evFam1_34 : ℕ :=
  nat_literal_priv% (evenFamRow 1 34)

/-- Stored row `35` of the even family `1`. -/
def evFam1_35 : ℕ :=
  nat_literal_priv% (evenFamRow 1 35)

/-- Stored row `36` of the even family `1`. -/
def evFam1_36 : ℕ :=
  nat_literal_priv% (evenFamRow 1 36)

/-- Stored row `37` of the even family `1`. -/
def evFam1_37 : ℕ :=
  nat_literal_priv% (evenFamRow 1 37)

/-- Stored row `38` of the even family `1`. -/
def evFam1_38 : ℕ :=
  nat_literal_priv% (evenFamRow 1 38)

/-- Stored row `39` of the even family `1`. -/
def evFam1_39 : ℕ :=
  nat_literal_priv% (evenFamRow 1 39)

/-- Stored row `40` of the even family `1`. -/
def evFam1_40 : ℕ :=
  nat_literal_priv% (evenFamRow 1 40)

/-- Stored row `41` of the even family `1`. -/
def evFam1_41 : ℕ :=
  nat_literal_priv% (evenFamRow 1 41)

/-- Stored row `42` of the even family `1`. -/
def evFam1_42 : ℕ :=
  nat_literal_priv% (evenFamRow 1 42)

/-- Stored row `43` of the even family `1`. -/
def evFam1_43 : ℕ :=
  nat_literal_priv% (evenFamRow 1 43)

/-- Stored row `44` of the even family `1`. -/
def evFam1_44 : ℕ :=
  nat_literal_priv% (evenFamRow 1 44)

/-- Stored row `45` of the even family `1`. -/
def evFam1_45 : ℕ :=
  nat_literal_priv% (evenFamRow 1 45)

/-- Stored row `46` of the even family `1`. -/
def evFam1_46 : ℕ :=
  nat_literal_priv% (evenFamRow 1 46)

/-- Stored row `47` of the even family `1`. -/
def evFam1_47 : ℕ :=
  nat_literal_priv% (evenFamRow 1 47)

/-- Stored row `48` of the even family `1`. -/
def evFam1_48 : ℕ :=
  nat_literal_priv% (evenFamRow 1 48)

/-- Stored row `49` of the even family `1`. -/
def evFam1_49 : ℕ :=
  nat_literal_priv% (evenFamRow 1 49)

/-- Stored row `50` of the even family `1`. -/
def evFam1_50 : ℕ :=
  nat_literal_priv% (evenFamRow 1 50)

/-- Stored row `51` of the even family `1`. -/
def evFam1_51 : ℕ :=
  nat_literal_priv% (evenFamRow 1 51)

/-- Stored row `52` of the even family `1`. -/
def evFam1_52 : ℕ :=
  nat_literal_priv% (evenFamRow 1 52)

/-- Stored row `53` of the even family `1`. -/
def evFam1_53 : ℕ :=
  nat_literal_priv% (evenFamRow 1 53)

/-- Stored row `54` of the even family `1`. -/
def evFam1_54 : ℕ :=
  nat_literal_priv% (evenFamRow 1 54)

/-- Stored row `55` of the even family `1`. -/
def evFam1_55 : ℕ :=
  nat_literal_priv% (evenFamRow 1 55)

/-- Stored row `56` of the even family `1`. -/
def evFam1_56 : ℕ :=
  nat_literal_priv% (evenFamRow 1 56)

/-- Stored row `57` of the even family `1`. -/
def evFam1_57 : ℕ :=
  nat_literal_priv% (evenFamRow 1 57)

/-- Stored row `58` of the even family `1`. -/
def evFam1_58 : ℕ :=
  nat_literal_priv% (evenFamRow 1 58)

/-- Stored row `59` of the even family `1`. -/
def evFam1_59 : ℕ :=
  nat_literal_priv% (evenFamRow 1 59)

/-- Stored row `60` of the even family `1`. -/
def evFam1_60 : ℕ :=
  nat_literal_priv% (evenFamRow 1 60)

/-- Stored row `61` of the even family `1`. -/
def evFam1_61 : ℕ :=
  nat_literal_priv% (evenFamRow 1 61)

/-- Stored row `62` of the even family `1`. -/
def evFam1_62 : ℕ :=
  nat_literal_priv% (evenFamRow 1 62)

/-- Stored row `63` of the even family `1`. -/
def evFam1_63 : ℕ :=
  nat_literal_priv% (evenFamRow 1 63)

/-- Stored row `64` of the even family `1`. -/
def evFam1_64 : ℕ :=
  nat_literal_priv% (evenFamRow 1 64)

/-- Stored row `65` of the even family `1`. -/
def evFam1_65 : ℕ :=
  nat_literal_priv% (evenFamRow 1 65)

/-- Stored row `66` of the even family `1`. -/
def evFam1_66 : ℕ :=
  nat_literal_priv% (evenFamRow 1 66)

/-- Stored row `67` of the even family `1`. -/
def evFam1_67 : ℕ :=
  nat_literal_priv% (evenFamRow 1 67)

/-- Stored row `68` of the even family `1`. -/
def evFam1_68 : ℕ :=
  nat_literal_priv% (evenFamRow 1 68)

/-- Stored row `69` of the even family `1`. -/
def evFam1_69 : ℕ :=
  nat_literal_priv% (evenFamRow 1 69)

/-- Stored row `70` of the even family `1`. -/
def evFam1_70 : ℕ :=
  nat_literal_priv% (evenFamRow 1 70)

/-- Stored row `71` of the even family `1`. -/
def evFam1_71 : ℕ :=
  nat_literal_priv% (evenFamRow 1 71)

/-- Stored row `72` of the even family `1`. -/
def evFam1_72 : ℕ :=
  nat_literal_priv% (evenFamRow 1 72)

/-- Stored row `73` of the even family `1`. -/
def evFam1_73 : ℕ :=
  nat_literal_priv% (evenFamRow 1 73)

/-- Stored row `74` of the even family `1`. -/
def evFam1_74 : ℕ :=
  nat_literal_priv% (evenFamRow 1 74)

/-- Stored row `75` of the even family `1`. -/
def evFam1_75 : ℕ :=
  nat_literal_priv% (evenFamRow 1 75)

/-- Stored row `76` of the even family `1`. -/
def evFam1_76 : ℕ :=
  nat_literal_priv% (evenFamRow 1 76)

/-- Stored row `77` of the even family `1`. -/
def evFam1_77 : ℕ :=
  nat_literal_priv% (evenFamRow 1 77)

/-- Stored row `78` of the even family `1`. -/
def evFam1_78 : ℕ :=
  nat_literal_priv% (evenFamRow 1 78)

/-- Stored row `79` of the even family `1`. -/
def evFam1_79 : ℕ :=
  nat_literal_priv% (evenFamRow 1 79)

/-- Stored row `80` of the even family `1`. -/
def evFam1_80 : ℕ :=
  nat_literal_priv% (evenFamRow 1 80)

/-- Stored row `81` of the even family `1`. -/
def evFam1_81 : ℕ :=
  nat_literal_priv% (evenFamRow 1 81)

/-- Stored row `82` of the even family `1`. -/
def evFam1_82 : ℕ :=
  nat_literal_priv% (evenFamRow 1 82)

/-- Stored row `83` of the even family `1`. -/
def evFam1_83 : ℕ :=
  nat_literal_priv% (evenFamRow 1 83)

/-- Stored row `84` of the even family `1`. -/
def evFam1_84 : ℕ :=
  nat_literal_priv% (evenFamRow 1 84)

/-- Stored row `85` of the even family `1`. -/
def evFam1_85 : ℕ :=
  nat_literal_priv% (evenFamRow 1 85)

/-- Stored row `86` of the even family `1`. -/
def evFam1_86 : ℕ :=
  nat_literal_priv% (evenFamRow 1 86)

/-- Stored row `87` of the even family `1`. -/
def evFam1_87 : ℕ :=
  nat_literal_priv% (evenFamRow 1 87)

/-- Stored row `88` of the even family `1`. -/
def evFam1_88 : ℕ :=
  nat_literal_priv% (evenFamRow 1 88)

/-- Stored row `89` of the even family `1`. -/
def evFam1_89 : ℕ :=
  nat_literal_priv% (evenFamRow 1 89)

/-- Stored row `90` of the even family `1`. -/
def evFam1_90 : ℕ :=
  nat_literal_priv% (evenFamRow 1 90)

/-- Stored row `91` of the even family `1`. -/
def evFam1_91 : ℕ :=
  nat_literal_priv% (evenFamRow 1 91)

/-- Stored row `92` of the even family `1`. -/
def evFam1_92 : ℕ :=
  nat_literal_priv% (evenFamRow 1 92)

/-- Stored row `93` of the even family `1`. -/
def evFam1_93 : ℕ :=
  nat_literal_priv% (evenFamRow 1 93)

/-- Stored row `94` of the even family `1`. -/
def evFam1_94 : ℕ :=
  nat_literal_priv% (evenFamRow 1 94)

/-- Stored row `95` of the even family `1`. -/
def evFam1_95 : ℕ :=
  nat_literal_priv% (evenFamRow 1 95)

/-- Stored row `96` of the even family `1`. -/
def evFam1_96 : ℕ :=
  nat_literal_priv% (evenFamRow 1 96)

/-- Stored row `97` of the even family `1`. -/
def evFam1_97 : ℕ :=
  nat_literal_priv% (evenFamRow 1 97)

/-- Stored row `98` of the even family `1`. -/
def evFam1_98 : ℕ :=
  nat_literal_priv% (evenFamRow 1 98)

/-- Stored row `99` of the even family `1`. -/
def evFam1_99 : ℕ :=
  nat_literal_priv% (evenFamRow 1 99)

/-- Stored row `100` of the even family `1`. -/
def evFam1_100 : ℕ :=
  nat_literal_priv% (evenFamRow 1 100)

/-- Stored row `101` of the even family `1`. -/
def evFam1_101 : ℕ :=
  nat_literal_priv% (evenFamRow 1 101)

/-- Stored row `102` of the even family `1`. -/
def evFam1_102 : ℕ :=
  nat_literal_priv% (evenFamRow 1 102)

/-- Stored row `103` of the even family `1`. -/
def evFam1_103 : ℕ :=
  nat_literal_priv% (evenFamRow 1 103)

/-- Stored row `104` of the even family `1`. -/
def evFam1_104 : ℕ :=
  nat_literal_priv% (evenFamRow 1 104)

/-- Stored row `105` of the even family `1`. -/
def evFam1_105 : ℕ :=
  nat_literal_priv% (evenFamRow 1 105)

/-- Stored row `106` of the even family `1`. -/
def evFam1_106 : ℕ :=
  nat_literal_priv% (evenFamRow 1 106)

/-- Stored row `107` of the even family `1`. -/
def evFam1_107 : ℕ :=
  nat_literal_priv% (evenFamRow 1 107)

/-- Stored row `108` of the even family `1`. -/
def evFam1_108 : ℕ :=
  nat_literal_priv% (evenFamRow 1 108)

/-- Stored row `109` of the even family `1`. -/
def evFam1_109 : ℕ :=
  nat_literal_priv% (evenFamRow 1 109)

/-- Stored row `110` of the even family `1`. -/
def evFam1_110 : ℕ :=
  nat_literal_priv% (evenFamRow 1 110)

/-- Stored row `111` of the even family `1`. -/
def evFam1_111 : ℕ :=
  nat_literal_priv% (evenFamRow 1 111)

/-- Stored row `112` of the even family `1`. -/
def evFam1_112 : ℕ :=
  nat_literal_priv% (evenFamRow 1 112)

/-- Stored row `113` of the even family `1`. -/
def evFam1_113 : ℕ :=
  nat_literal_priv% (evenFamRow 1 113)

/-- Stored row `114` of the even family `1`. -/
def evFam1_114 : ℕ :=
  nat_literal_priv% (evenFamRow 1 114)

/-- Stored row `115` of the even family `1`. -/
def evFam1_115 : ℕ :=
  nat_literal_priv% (evenFamRow 1 115)

/-- Stored row `116` of the even family `1`. -/
def evFam1_116 : ℕ :=
  nat_literal_priv% (evenFamRow 1 116)

/-- Stored row `117` of the even family `1`. -/
def evFam1_117 : ℕ :=
  nat_literal_priv% (evenFamRow 1 117)

/-- Stored row `118` of the even family `1`. -/
def evFam1_118 : ℕ :=
  nat_literal_priv% (evenFamRow 1 118)

/-- Stored row `119` of the even family `1`. -/
def evFam1_119 : ℕ :=
  nat_literal_priv% (evenFamRow 1 119)

/-- Stored row `120` of the even family `1`. -/
def evFam1_120 : ℕ :=
  nat_literal_priv% (evenFamRow 1 120)

/-- Stored row `121` of the even family `1`. -/
def evFam1_121 : ℕ :=
  nat_literal_priv% (evenFamRow 1 121)

/-- Stored row `122` of the even family `1`. -/
def evFam1_122 : ℕ :=
  nat_literal_priv% (evenFamRow 1 122)

/-- Stored row `123` of the even family `1`. -/
def evFam1_123 : ℕ :=
  nat_literal_priv% (evenFamRow 1 123)

/-- Stored row `124` of the even family `1`. -/
def evFam1_124 : ℕ :=
  nat_literal_priv% (evenFamRow 1 124)

/-- Stored row `125` of the even family `1`. -/
def evFam1_125 : ℕ :=
  nat_literal_priv% (evenFamRow 1 125)

/-- Stored row `126` of the even family `1`. -/
def evFam1_126 : ℕ :=
  nat_literal_priv% (evenFamRow 1 126)

/-- Stored row `127` of the even family `1`. -/
def evFam1_127 : ℕ :=
  nat_literal_priv% (evenFamRow 1 127)

/-- Stored row `128` of the even family `1`. -/
def evFam1_128 : ℕ :=
  nat_literal_priv% (evenFamRow 1 128)

/-- Stored row `129` of the even family `1`. -/
def evFam1_129 : ℕ :=
  nat_literal_priv% (evenFamRow 1 129)

/-- Stored row `130` of the even family `1`. -/
def evFam1_130 : ℕ :=
  nat_literal_priv% (evenFamRow 1 130)

/-- Stored row `131` of the even family `1`. -/
def evFam1_131 : ℕ :=
  nat_literal_priv% (evenFamRow 1 131)

/-- Stored row `132` of the even family `1`. -/
def evFam1_132 : ℕ :=
  nat_literal_priv% (evenFamRow 1 132)

/-- Stored row `133` of the even family `1`. -/
def evFam1_133 : ℕ :=
  nat_literal_priv% (evenFamRow 1 133)

/-- Stored row `134` of the even family `1`. -/
def evFam1_134 : ℕ :=
  nat_literal_priv% (evenFamRow 1 134)

/-- Stored row `135` of the even family `1`. -/
def evFam1_135 : ℕ :=
  nat_literal_priv% (evenFamRow 1 135)

/-- Stored row `136` of the even family `1`. -/
def evFam1_136 : ℕ :=
  nat_literal_priv% (evenFamRow 1 136)

/-- Stored row `137` of the even family `1`. -/
def evFam1_137 : ℕ :=
  nat_literal_priv% (evenFamRow 1 137)

/-- Stored row `138` of the even family `1`. -/
def evFam1_138 : ℕ :=
  nat_literal_priv% (evenFamRow 1 138)

/-- Stored row `139` of the even family `1`. -/
def evFam1_139 : ℕ :=
  nat_literal_priv% (evenFamRow 1 139)

/-- Stored row `140` of the even family `1`. -/
def evFam1_140 : ℕ :=
  nat_literal_priv% (evenFamRow 1 140)

/-- Stored row `141` of the even family `1`. -/
def evFam1_141 : ℕ :=
  nat_literal_priv% (evenFamRow 1 141)

/-- Stored row `142` of the even family `1`. -/
def evFam1_142 : ℕ :=
  nat_literal_priv% (evenFamRow 1 142)

/-- Stored row `143` of the even family `1`. -/
def evFam1_143 : ℕ :=
  nat_literal_priv% (evenFamRow 1 143)

/-- Stored row `144` of the even family `1`. -/
def evFam1_144 : ℕ :=
  nat_literal_priv% (evenFamRow 1 144)

/-- Stored row `145` of the even family `1`. -/
def evFam1_145 : ℕ :=
  nat_literal_priv% (evenFamRow 1 145)

/-- Stored row `146` of the even family `1`. -/
def evFam1_146 : ℕ :=
  nat_literal_priv% (evenFamRow 1 146)

/-- Stored row `147` of the even family `1`. -/
def evFam1_147 : ℕ :=
  nat_literal_priv% (evenFamRow 1 147)

/-- Stored row `148` of the even family `1`. -/
def evFam1_148 : ℕ :=
  nat_literal_priv% (evenFamRow 1 148)

/-- Stored row `149` of the even family `1`. -/
def evFam1_149 : ℕ :=
  nat_literal_priv% (evenFamRow 1 149)

/-- The stored rows of the even family `1` from the first. -/
def evFamList1 : List ℕ :=
  [evFam1_0, evFam1_1, evFam1_2, evFam1_3, evFam1_4, evFam1_5, evFam1_6, evFam1_7, evFam1_8,
    evFam1_9, evFam1_10, evFam1_11, evFam1_12, evFam1_13, evFam1_14, evFam1_15, evFam1_16,
    evFam1_17, evFam1_18, evFam1_19, evFam1_20, evFam1_21, evFam1_22, evFam1_23, evFam1_24,
    evFam1_25, evFam1_26, evFam1_27, evFam1_28, evFam1_29, evFam1_30, evFam1_31, evFam1_32,
    evFam1_33, evFam1_34, evFam1_35, evFam1_36, evFam1_37, evFam1_38, evFam1_39, evFam1_40,
    evFam1_41, evFam1_42, evFam1_43, evFam1_44, evFam1_45, evFam1_46, evFam1_47, evFam1_48,
    evFam1_49, evFam1_50, evFam1_51, evFam1_52, evFam1_53, evFam1_54, evFam1_55, evFam1_56,
    evFam1_57, evFam1_58, evFam1_59, evFam1_60, evFam1_61, evFam1_62, evFam1_63, evFam1_64,
    evFam1_65, evFam1_66, evFam1_67, evFam1_68, evFam1_69, evFam1_70, evFam1_71, evFam1_72,
    evFam1_73, evFam1_74, evFam1_75, evFam1_76, evFam1_77, evFam1_78, evFam1_79, evFam1_80,
    evFam1_81, evFam1_82, evFam1_83, evFam1_84, evFam1_85, evFam1_86, evFam1_87, evFam1_88,
    evFam1_89, evFam1_90, evFam1_91, evFam1_92, evFam1_93, evFam1_94, evFam1_95, evFam1_96,
    evFam1_97, evFam1_98, evFam1_99, evFam1_100, evFam1_101, evFam1_102, evFam1_103, evFam1_104,
    evFam1_105, evFam1_106, evFam1_107, evFam1_108, evFam1_109, evFam1_110, evFam1_111, evFam1_112,
    evFam1_113, evFam1_114, evFam1_115, evFam1_116, evFam1_117, evFam1_118, evFam1_119, evFam1_120,
    evFam1_121, evFam1_122, evFam1_123, evFam1_124, evFam1_125, evFam1_126, evFam1_127, evFam1_128,
    evFam1_129, evFam1_130, evFam1_131, evFam1_132, evFam1_133, evFam1_134, evFam1_135, evFam1_136,
    evFam1_137, evFam1_138, evFam1_139, evFam1_140, evFam1_141, evFam1_142, evFam1_143, evFam1_144,
    evFam1_145, evFam1_146, evFam1_147, evFam1_148, evFam1_149]

/-- The sum of the stored rows of the even family `1`. -/
def evFamSum1 : ℕ :=
  nat_literal_priv% (listRowSum evFamList1)

end NavierStokes.Nonuniqueness.EvenResidual
