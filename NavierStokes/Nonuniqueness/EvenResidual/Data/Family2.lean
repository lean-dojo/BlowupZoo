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
# Stored angular rows of the even residual kernel, family 2

The 150 packed rows `evenFamRow 2 l`, `l < 150`, of the even family `2` (the angular Laplacian rows
of the swirl), computed during elaboration, their list from the first and its sum. Written by
`Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored row `0` of the even family `2`. -/
def evFam2_0 : ℕ :=
  nat_literal_priv% (evenFamRow 2 0)

/-- Stored row `1` of the even family `2`. -/
def evFam2_1 : ℕ :=
  nat_literal_priv% (evenFamRow 2 1)

/-- Stored row `2` of the even family `2`. -/
def evFam2_2 : ℕ :=
  nat_literal_priv% (evenFamRow 2 2)

/-- Stored row `3` of the even family `2`. -/
def evFam2_3 : ℕ :=
  nat_literal_priv% (evenFamRow 2 3)

/-- Stored row `4` of the even family `2`. -/
def evFam2_4 : ℕ :=
  nat_literal_priv% (evenFamRow 2 4)

/-- Stored row `5` of the even family `2`. -/
def evFam2_5 : ℕ :=
  nat_literal_priv% (evenFamRow 2 5)

/-- Stored row `6` of the even family `2`. -/
def evFam2_6 : ℕ :=
  nat_literal_priv% (evenFamRow 2 6)

/-- Stored row `7` of the even family `2`. -/
def evFam2_7 : ℕ :=
  nat_literal_priv% (evenFamRow 2 7)

/-- Stored row `8` of the even family `2`. -/
def evFam2_8 : ℕ :=
  nat_literal_priv% (evenFamRow 2 8)

/-- Stored row `9` of the even family `2`. -/
def evFam2_9 : ℕ :=
  nat_literal_priv% (evenFamRow 2 9)

/-- Stored row `10` of the even family `2`. -/
def evFam2_10 : ℕ :=
  nat_literal_priv% (evenFamRow 2 10)

/-- Stored row `11` of the even family `2`. -/
def evFam2_11 : ℕ :=
  nat_literal_priv% (evenFamRow 2 11)

/-- Stored row `12` of the even family `2`. -/
def evFam2_12 : ℕ :=
  nat_literal_priv% (evenFamRow 2 12)

/-- Stored row `13` of the even family `2`. -/
def evFam2_13 : ℕ :=
  nat_literal_priv% (evenFamRow 2 13)

/-- Stored row `14` of the even family `2`. -/
def evFam2_14 : ℕ :=
  nat_literal_priv% (evenFamRow 2 14)

/-- Stored row `15` of the even family `2`. -/
def evFam2_15 : ℕ :=
  nat_literal_priv% (evenFamRow 2 15)

/-- Stored row `16` of the even family `2`. -/
def evFam2_16 : ℕ :=
  nat_literal_priv% (evenFamRow 2 16)

/-- Stored row `17` of the even family `2`. -/
def evFam2_17 : ℕ :=
  nat_literal_priv% (evenFamRow 2 17)

/-- Stored row `18` of the even family `2`. -/
def evFam2_18 : ℕ :=
  nat_literal_priv% (evenFamRow 2 18)

/-- Stored row `19` of the even family `2`. -/
def evFam2_19 : ℕ :=
  nat_literal_priv% (evenFamRow 2 19)

/-- Stored row `20` of the even family `2`. -/
def evFam2_20 : ℕ :=
  nat_literal_priv% (evenFamRow 2 20)

/-- Stored row `21` of the even family `2`. -/
def evFam2_21 : ℕ :=
  nat_literal_priv% (evenFamRow 2 21)

/-- Stored row `22` of the even family `2`. -/
def evFam2_22 : ℕ :=
  nat_literal_priv% (evenFamRow 2 22)

/-- Stored row `23` of the even family `2`. -/
def evFam2_23 : ℕ :=
  nat_literal_priv% (evenFamRow 2 23)

/-- Stored row `24` of the even family `2`. -/
def evFam2_24 : ℕ :=
  nat_literal_priv% (evenFamRow 2 24)

/-- Stored row `25` of the even family `2`. -/
def evFam2_25 : ℕ :=
  nat_literal_priv% (evenFamRow 2 25)

/-- Stored row `26` of the even family `2`. -/
def evFam2_26 : ℕ :=
  nat_literal_priv% (evenFamRow 2 26)

/-- Stored row `27` of the even family `2`. -/
def evFam2_27 : ℕ :=
  nat_literal_priv% (evenFamRow 2 27)

/-- Stored row `28` of the even family `2`. -/
def evFam2_28 : ℕ :=
  nat_literal_priv% (evenFamRow 2 28)

/-- Stored row `29` of the even family `2`. -/
def evFam2_29 : ℕ :=
  nat_literal_priv% (evenFamRow 2 29)

/-- Stored row `30` of the even family `2`. -/
def evFam2_30 : ℕ :=
  nat_literal_priv% (evenFamRow 2 30)

/-- Stored row `31` of the even family `2`. -/
def evFam2_31 : ℕ :=
  nat_literal_priv% (evenFamRow 2 31)

/-- Stored row `32` of the even family `2`. -/
def evFam2_32 : ℕ :=
  nat_literal_priv% (evenFamRow 2 32)

/-- Stored row `33` of the even family `2`. -/
def evFam2_33 : ℕ :=
  nat_literal_priv% (evenFamRow 2 33)

/-- Stored row `34` of the even family `2`. -/
def evFam2_34 : ℕ :=
  nat_literal_priv% (evenFamRow 2 34)

/-- Stored row `35` of the even family `2`. -/
def evFam2_35 : ℕ :=
  nat_literal_priv% (evenFamRow 2 35)

/-- Stored row `36` of the even family `2`. -/
def evFam2_36 : ℕ :=
  nat_literal_priv% (evenFamRow 2 36)

/-- Stored row `37` of the even family `2`. -/
def evFam2_37 : ℕ :=
  nat_literal_priv% (evenFamRow 2 37)

/-- Stored row `38` of the even family `2`. -/
def evFam2_38 : ℕ :=
  nat_literal_priv% (evenFamRow 2 38)

/-- Stored row `39` of the even family `2`. -/
def evFam2_39 : ℕ :=
  nat_literal_priv% (evenFamRow 2 39)

/-- Stored row `40` of the even family `2`. -/
def evFam2_40 : ℕ :=
  nat_literal_priv% (evenFamRow 2 40)

/-- Stored row `41` of the even family `2`. -/
def evFam2_41 : ℕ :=
  nat_literal_priv% (evenFamRow 2 41)

/-- Stored row `42` of the even family `2`. -/
def evFam2_42 : ℕ :=
  nat_literal_priv% (evenFamRow 2 42)

/-- Stored row `43` of the even family `2`. -/
def evFam2_43 : ℕ :=
  nat_literal_priv% (evenFamRow 2 43)

/-- Stored row `44` of the even family `2`. -/
def evFam2_44 : ℕ :=
  nat_literal_priv% (evenFamRow 2 44)

/-- Stored row `45` of the even family `2`. -/
def evFam2_45 : ℕ :=
  nat_literal_priv% (evenFamRow 2 45)

/-- Stored row `46` of the even family `2`. -/
def evFam2_46 : ℕ :=
  nat_literal_priv% (evenFamRow 2 46)

/-- Stored row `47` of the even family `2`. -/
def evFam2_47 : ℕ :=
  nat_literal_priv% (evenFamRow 2 47)

/-- Stored row `48` of the even family `2`. -/
def evFam2_48 : ℕ :=
  nat_literal_priv% (evenFamRow 2 48)

/-- Stored row `49` of the even family `2`. -/
def evFam2_49 : ℕ :=
  nat_literal_priv% (evenFamRow 2 49)

/-- Stored row `50` of the even family `2`. -/
def evFam2_50 : ℕ :=
  nat_literal_priv% (evenFamRow 2 50)

/-- Stored row `51` of the even family `2`. -/
def evFam2_51 : ℕ :=
  nat_literal_priv% (evenFamRow 2 51)

/-- Stored row `52` of the even family `2`. -/
def evFam2_52 : ℕ :=
  nat_literal_priv% (evenFamRow 2 52)

/-- Stored row `53` of the even family `2`. -/
def evFam2_53 : ℕ :=
  nat_literal_priv% (evenFamRow 2 53)

/-- Stored row `54` of the even family `2`. -/
def evFam2_54 : ℕ :=
  nat_literal_priv% (evenFamRow 2 54)

/-- Stored row `55` of the even family `2`. -/
def evFam2_55 : ℕ :=
  nat_literal_priv% (evenFamRow 2 55)

/-- Stored row `56` of the even family `2`. -/
def evFam2_56 : ℕ :=
  nat_literal_priv% (evenFamRow 2 56)

/-- Stored row `57` of the even family `2`. -/
def evFam2_57 : ℕ :=
  nat_literal_priv% (evenFamRow 2 57)

/-- Stored row `58` of the even family `2`. -/
def evFam2_58 : ℕ :=
  nat_literal_priv% (evenFamRow 2 58)

/-- Stored row `59` of the even family `2`. -/
def evFam2_59 : ℕ :=
  nat_literal_priv% (evenFamRow 2 59)

/-- Stored row `60` of the even family `2`. -/
def evFam2_60 : ℕ :=
  nat_literal_priv% (evenFamRow 2 60)

/-- Stored row `61` of the even family `2`. -/
def evFam2_61 : ℕ :=
  nat_literal_priv% (evenFamRow 2 61)

/-- Stored row `62` of the even family `2`. -/
def evFam2_62 : ℕ :=
  nat_literal_priv% (evenFamRow 2 62)

/-- Stored row `63` of the even family `2`. -/
def evFam2_63 : ℕ :=
  nat_literal_priv% (evenFamRow 2 63)

/-- Stored row `64` of the even family `2`. -/
def evFam2_64 : ℕ :=
  nat_literal_priv% (evenFamRow 2 64)

/-- Stored row `65` of the even family `2`. -/
def evFam2_65 : ℕ :=
  nat_literal_priv% (evenFamRow 2 65)

/-- Stored row `66` of the even family `2`. -/
def evFam2_66 : ℕ :=
  nat_literal_priv% (evenFamRow 2 66)

/-- Stored row `67` of the even family `2`. -/
def evFam2_67 : ℕ :=
  nat_literal_priv% (evenFamRow 2 67)

/-- Stored row `68` of the even family `2`. -/
def evFam2_68 : ℕ :=
  nat_literal_priv% (evenFamRow 2 68)

/-- Stored row `69` of the even family `2`. -/
def evFam2_69 : ℕ :=
  nat_literal_priv% (evenFamRow 2 69)

/-- Stored row `70` of the even family `2`. -/
def evFam2_70 : ℕ :=
  nat_literal_priv% (evenFamRow 2 70)

/-- Stored row `71` of the even family `2`. -/
def evFam2_71 : ℕ :=
  nat_literal_priv% (evenFamRow 2 71)

/-- Stored row `72` of the even family `2`. -/
def evFam2_72 : ℕ :=
  nat_literal_priv% (evenFamRow 2 72)

/-- Stored row `73` of the even family `2`. -/
def evFam2_73 : ℕ :=
  nat_literal_priv% (evenFamRow 2 73)

/-- Stored row `74` of the even family `2`. -/
def evFam2_74 : ℕ :=
  nat_literal_priv% (evenFamRow 2 74)

/-- Stored row `75` of the even family `2`. -/
def evFam2_75 : ℕ :=
  nat_literal_priv% (evenFamRow 2 75)

/-- Stored row `76` of the even family `2`. -/
def evFam2_76 : ℕ :=
  nat_literal_priv% (evenFamRow 2 76)

/-- Stored row `77` of the even family `2`. -/
def evFam2_77 : ℕ :=
  nat_literal_priv% (evenFamRow 2 77)

/-- Stored row `78` of the even family `2`. -/
def evFam2_78 : ℕ :=
  nat_literal_priv% (evenFamRow 2 78)

/-- Stored row `79` of the even family `2`. -/
def evFam2_79 : ℕ :=
  nat_literal_priv% (evenFamRow 2 79)

/-- Stored row `80` of the even family `2`. -/
def evFam2_80 : ℕ :=
  nat_literal_priv% (evenFamRow 2 80)

/-- Stored row `81` of the even family `2`. -/
def evFam2_81 : ℕ :=
  nat_literal_priv% (evenFamRow 2 81)

/-- Stored row `82` of the even family `2`. -/
def evFam2_82 : ℕ :=
  nat_literal_priv% (evenFamRow 2 82)

/-- Stored row `83` of the even family `2`. -/
def evFam2_83 : ℕ :=
  nat_literal_priv% (evenFamRow 2 83)

/-- Stored row `84` of the even family `2`. -/
def evFam2_84 : ℕ :=
  nat_literal_priv% (evenFamRow 2 84)

/-- Stored row `85` of the even family `2`. -/
def evFam2_85 : ℕ :=
  nat_literal_priv% (evenFamRow 2 85)

/-- Stored row `86` of the even family `2`. -/
def evFam2_86 : ℕ :=
  nat_literal_priv% (evenFamRow 2 86)

/-- Stored row `87` of the even family `2`. -/
def evFam2_87 : ℕ :=
  nat_literal_priv% (evenFamRow 2 87)

/-- Stored row `88` of the even family `2`. -/
def evFam2_88 : ℕ :=
  nat_literal_priv% (evenFamRow 2 88)

/-- Stored row `89` of the even family `2`. -/
def evFam2_89 : ℕ :=
  nat_literal_priv% (evenFamRow 2 89)

/-- Stored row `90` of the even family `2`. -/
def evFam2_90 : ℕ :=
  nat_literal_priv% (evenFamRow 2 90)

/-- Stored row `91` of the even family `2`. -/
def evFam2_91 : ℕ :=
  nat_literal_priv% (evenFamRow 2 91)

/-- Stored row `92` of the even family `2`. -/
def evFam2_92 : ℕ :=
  nat_literal_priv% (evenFamRow 2 92)

/-- Stored row `93` of the even family `2`. -/
def evFam2_93 : ℕ :=
  nat_literal_priv% (evenFamRow 2 93)

/-- Stored row `94` of the even family `2`. -/
def evFam2_94 : ℕ :=
  nat_literal_priv% (evenFamRow 2 94)

/-- Stored row `95` of the even family `2`. -/
def evFam2_95 : ℕ :=
  nat_literal_priv% (evenFamRow 2 95)

/-- Stored row `96` of the even family `2`. -/
def evFam2_96 : ℕ :=
  nat_literal_priv% (evenFamRow 2 96)

/-- Stored row `97` of the even family `2`. -/
def evFam2_97 : ℕ :=
  nat_literal_priv% (evenFamRow 2 97)

/-- Stored row `98` of the even family `2`. -/
def evFam2_98 : ℕ :=
  nat_literal_priv% (evenFamRow 2 98)

/-- Stored row `99` of the even family `2`. -/
def evFam2_99 : ℕ :=
  nat_literal_priv% (evenFamRow 2 99)

/-- Stored row `100` of the even family `2`. -/
def evFam2_100 : ℕ :=
  nat_literal_priv% (evenFamRow 2 100)

/-- Stored row `101` of the even family `2`. -/
def evFam2_101 : ℕ :=
  nat_literal_priv% (evenFamRow 2 101)

/-- Stored row `102` of the even family `2`. -/
def evFam2_102 : ℕ :=
  nat_literal_priv% (evenFamRow 2 102)

/-- Stored row `103` of the even family `2`. -/
def evFam2_103 : ℕ :=
  nat_literal_priv% (evenFamRow 2 103)

/-- Stored row `104` of the even family `2`. -/
def evFam2_104 : ℕ :=
  nat_literal_priv% (evenFamRow 2 104)

/-- Stored row `105` of the even family `2`. -/
def evFam2_105 : ℕ :=
  nat_literal_priv% (evenFamRow 2 105)

/-- Stored row `106` of the even family `2`. -/
def evFam2_106 : ℕ :=
  nat_literal_priv% (evenFamRow 2 106)

/-- Stored row `107` of the even family `2`. -/
def evFam2_107 : ℕ :=
  nat_literal_priv% (evenFamRow 2 107)

/-- Stored row `108` of the even family `2`. -/
def evFam2_108 : ℕ :=
  nat_literal_priv% (evenFamRow 2 108)

/-- Stored row `109` of the even family `2`. -/
def evFam2_109 : ℕ :=
  nat_literal_priv% (evenFamRow 2 109)

/-- Stored row `110` of the even family `2`. -/
def evFam2_110 : ℕ :=
  nat_literal_priv% (evenFamRow 2 110)

/-- Stored row `111` of the even family `2`. -/
def evFam2_111 : ℕ :=
  nat_literal_priv% (evenFamRow 2 111)

/-- Stored row `112` of the even family `2`. -/
def evFam2_112 : ℕ :=
  nat_literal_priv% (evenFamRow 2 112)

/-- Stored row `113` of the even family `2`. -/
def evFam2_113 : ℕ :=
  nat_literal_priv% (evenFamRow 2 113)

/-- Stored row `114` of the even family `2`. -/
def evFam2_114 : ℕ :=
  nat_literal_priv% (evenFamRow 2 114)

/-- Stored row `115` of the even family `2`. -/
def evFam2_115 : ℕ :=
  nat_literal_priv% (evenFamRow 2 115)

/-- Stored row `116` of the even family `2`. -/
def evFam2_116 : ℕ :=
  nat_literal_priv% (evenFamRow 2 116)

/-- Stored row `117` of the even family `2`. -/
def evFam2_117 : ℕ :=
  nat_literal_priv% (evenFamRow 2 117)

/-- Stored row `118` of the even family `2`. -/
def evFam2_118 : ℕ :=
  nat_literal_priv% (evenFamRow 2 118)

/-- Stored row `119` of the even family `2`. -/
def evFam2_119 : ℕ :=
  nat_literal_priv% (evenFamRow 2 119)

/-- Stored row `120` of the even family `2`. -/
def evFam2_120 : ℕ :=
  nat_literal_priv% (evenFamRow 2 120)

/-- Stored row `121` of the even family `2`. -/
def evFam2_121 : ℕ :=
  nat_literal_priv% (evenFamRow 2 121)

/-- Stored row `122` of the even family `2`. -/
def evFam2_122 : ℕ :=
  nat_literal_priv% (evenFamRow 2 122)

/-- Stored row `123` of the even family `2`. -/
def evFam2_123 : ℕ :=
  nat_literal_priv% (evenFamRow 2 123)

/-- Stored row `124` of the even family `2`. -/
def evFam2_124 : ℕ :=
  nat_literal_priv% (evenFamRow 2 124)

/-- Stored row `125` of the even family `2`. -/
def evFam2_125 : ℕ :=
  nat_literal_priv% (evenFamRow 2 125)

/-- Stored row `126` of the even family `2`. -/
def evFam2_126 : ℕ :=
  nat_literal_priv% (evenFamRow 2 126)

/-- Stored row `127` of the even family `2`. -/
def evFam2_127 : ℕ :=
  nat_literal_priv% (evenFamRow 2 127)

/-- Stored row `128` of the even family `2`. -/
def evFam2_128 : ℕ :=
  nat_literal_priv% (evenFamRow 2 128)

/-- Stored row `129` of the even family `2`. -/
def evFam2_129 : ℕ :=
  nat_literal_priv% (evenFamRow 2 129)

/-- Stored row `130` of the even family `2`. -/
def evFam2_130 : ℕ :=
  nat_literal_priv% (evenFamRow 2 130)

/-- Stored row `131` of the even family `2`. -/
def evFam2_131 : ℕ :=
  nat_literal_priv% (evenFamRow 2 131)

/-- Stored row `132` of the even family `2`. -/
def evFam2_132 : ℕ :=
  nat_literal_priv% (evenFamRow 2 132)

/-- Stored row `133` of the even family `2`. -/
def evFam2_133 : ℕ :=
  nat_literal_priv% (evenFamRow 2 133)

/-- Stored row `134` of the even family `2`. -/
def evFam2_134 : ℕ :=
  nat_literal_priv% (evenFamRow 2 134)

/-- Stored row `135` of the even family `2`. -/
def evFam2_135 : ℕ :=
  nat_literal_priv% (evenFamRow 2 135)

/-- Stored row `136` of the even family `2`. -/
def evFam2_136 : ℕ :=
  nat_literal_priv% (evenFamRow 2 136)

/-- Stored row `137` of the even family `2`. -/
def evFam2_137 : ℕ :=
  nat_literal_priv% (evenFamRow 2 137)

/-- Stored row `138` of the even family `2`. -/
def evFam2_138 : ℕ :=
  nat_literal_priv% (evenFamRow 2 138)

/-- Stored row `139` of the even family `2`. -/
def evFam2_139 : ℕ :=
  nat_literal_priv% (evenFamRow 2 139)

/-- Stored row `140` of the even family `2`. -/
def evFam2_140 : ℕ :=
  nat_literal_priv% (evenFamRow 2 140)

/-- Stored row `141` of the even family `2`. -/
def evFam2_141 : ℕ :=
  nat_literal_priv% (evenFamRow 2 141)

/-- Stored row `142` of the even family `2`. -/
def evFam2_142 : ℕ :=
  nat_literal_priv% (evenFamRow 2 142)

/-- Stored row `143` of the even family `2`. -/
def evFam2_143 : ℕ :=
  nat_literal_priv% (evenFamRow 2 143)

/-- Stored row `144` of the even family `2`. -/
def evFam2_144 : ℕ :=
  nat_literal_priv% (evenFamRow 2 144)

/-- Stored row `145` of the even family `2`. -/
def evFam2_145 : ℕ :=
  nat_literal_priv% (evenFamRow 2 145)

/-- Stored row `146` of the even family `2`. -/
def evFam2_146 : ℕ :=
  nat_literal_priv% (evenFamRow 2 146)

/-- Stored row `147` of the even family `2`. -/
def evFam2_147 : ℕ :=
  nat_literal_priv% (evenFamRow 2 147)

/-- Stored row `148` of the even family `2`. -/
def evFam2_148 : ℕ :=
  nat_literal_priv% (evenFamRow 2 148)

/-- Stored row `149` of the even family `2`. -/
def evFam2_149 : ℕ :=
  nat_literal_priv% (evenFamRow 2 149)

/-- The stored rows of the even family `2` from the first. -/
def evFamList2 : List ℕ :=
  [evFam2_0, evFam2_1, evFam2_2, evFam2_3, evFam2_4, evFam2_5, evFam2_6, evFam2_7, evFam2_8,
    evFam2_9, evFam2_10, evFam2_11, evFam2_12, evFam2_13, evFam2_14, evFam2_15, evFam2_16,
    evFam2_17, evFam2_18, evFam2_19, evFam2_20, evFam2_21, evFam2_22, evFam2_23, evFam2_24,
    evFam2_25, evFam2_26, evFam2_27, evFam2_28, evFam2_29, evFam2_30, evFam2_31, evFam2_32,
    evFam2_33, evFam2_34, evFam2_35, evFam2_36, evFam2_37, evFam2_38, evFam2_39, evFam2_40,
    evFam2_41, evFam2_42, evFam2_43, evFam2_44, evFam2_45, evFam2_46, evFam2_47, evFam2_48,
    evFam2_49, evFam2_50, evFam2_51, evFam2_52, evFam2_53, evFam2_54, evFam2_55, evFam2_56,
    evFam2_57, evFam2_58, evFam2_59, evFam2_60, evFam2_61, evFam2_62, evFam2_63, evFam2_64,
    evFam2_65, evFam2_66, evFam2_67, evFam2_68, evFam2_69, evFam2_70, evFam2_71, evFam2_72,
    evFam2_73, evFam2_74, evFam2_75, evFam2_76, evFam2_77, evFam2_78, evFam2_79, evFam2_80,
    evFam2_81, evFam2_82, evFam2_83, evFam2_84, evFam2_85, evFam2_86, evFam2_87, evFam2_88,
    evFam2_89, evFam2_90, evFam2_91, evFam2_92, evFam2_93, evFam2_94, evFam2_95, evFam2_96,
    evFam2_97, evFam2_98, evFam2_99, evFam2_100, evFam2_101, evFam2_102, evFam2_103, evFam2_104,
    evFam2_105, evFam2_106, evFam2_107, evFam2_108, evFam2_109, evFam2_110, evFam2_111, evFam2_112,
    evFam2_113, evFam2_114, evFam2_115, evFam2_116, evFam2_117, evFam2_118, evFam2_119, evFam2_120,
    evFam2_121, evFam2_122, evFam2_123, evFam2_124, evFam2_125, evFam2_126, evFam2_127, evFam2_128,
    evFam2_129, evFam2_130, evFam2_131, evFam2_132, evFam2_133, evFam2_134, evFam2_135, evFam2_136,
    evFam2_137, evFam2_138, evFam2_139, evFam2_140, evFam2_141, evFam2_142, evFam2_143, evFam2_144,
    evFam2_145, evFam2_146, evFam2_147, evFam2_148, evFam2_149]

/-- The sum of the stored rows of the even family `2`. -/
def evFamSum2 : ℕ :=
  nat_literal_priv% (listRowSum evFamList2)

end NavierStokes.Nonuniqueness.EvenResidual
