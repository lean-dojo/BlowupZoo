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
# Stored angular rows of the even residual kernel, family 0

The 150 packed rows `evenFamRow 0 l`, `l < 150`, of the even family `0` (μ times the scalar rows),
computed during elaboration, their list from the first and its sum. Written by
`Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored row `0` of the even family `0`. -/
def evFam0_0 : ℕ :=
  nat_literal_priv% (evenFamRow 0 0)

/-- Stored row `1` of the even family `0`. -/
def evFam0_1 : ℕ :=
  nat_literal_priv% (evenFamRow 0 1)

/-- Stored row `2` of the even family `0`. -/
def evFam0_2 : ℕ :=
  nat_literal_priv% (evenFamRow 0 2)

/-- Stored row `3` of the even family `0`. -/
def evFam0_3 : ℕ :=
  nat_literal_priv% (evenFamRow 0 3)

/-- Stored row `4` of the even family `0`. -/
def evFam0_4 : ℕ :=
  nat_literal_priv% (evenFamRow 0 4)

/-- Stored row `5` of the even family `0`. -/
def evFam0_5 : ℕ :=
  nat_literal_priv% (evenFamRow 0 5)

/-- Stored row `6` of the even family `0`. -/
def evFam0_6 : ℕ :=
  nat_literal_priv% (evenFamRow 0 6)

/-- Stored row `7` of the even family `0`. -/
def evFam0_7 : ℕ :=
  nat_literal_priv% (evenFamRow 0 7)

/-- Stored row `8` of the even family `0`. -/
def evFam0_8 : ℕ :=
  nat_literal_priv% (evenFamRow 0 8)

/-- Stored row `9` of the even family `0`. -/
def evFam0_9 : ℕ :=
  nat_literal_priv% (evenFamRow 0 9)

/-- Stored row `10` of the even family `0`. -/
def evFam0_10 : ℕ :=
  nat_literal_priv% (evenFamRow 0 10)

/-- Stored row `11` of the even family `0`. -/
def evFam0_11 : ℕ :=
  nat_literal_priv% (evenFamRow 0 11)

/-- Stored row `12` of the even family `0`. -/
def evFam0_12 : ℕ :=
  nat_literal_priv% (evenFamRow 0 12)

/-- Stored row `13` of the even family `0`. -/
def evFam0_13 : ℕ :=
  nat_literal_priv% (evenFamRow 0 13)

/-- Stored row `14` of the even family `0`. -/
def evFam0_14 : ℕ :=
  nat_literal_priv% (evenFamRow 0 14)

/-- Stored row `15` of the even family `0`. -/
def evFam0_15 : ℕ :=
  nat_literal_priv% (evenFamRow 0 15)

/-- Stored row `16` of the even family `0`. -/
def evFam0_16 : ℕ :=
  nat_literal_priv% (evenFamRow 0 16)

/-- Stored row `17` of the even family `0`. -/
def evFam0_17 : ℕ :=
  nat_literal_priv% (evenFamRow 0 17)

/-- Stored row `18` of the even family `0`. -/
def evFam0_18 : ℕ :=
  nat_literal_priv% (evenFamRow 0 18)

/-- Stored row `19` of the even family `0`. -/
def evFam0_19 : ℕ :=
  nat_literal_priv% (evenFamRow 0 19)

/-- Stored row `20` of the even family `0`. -/
def evFam0_20 : ℕ :=
  nat_literal_priv% (evenFamRow 0 20)

/-- Stored row `21` of the even family `0`. -/
def evFam0_21 : ℕ :=
  nat_literal_priv% (evenFamRow 0 21)

/-- Stored row `22` of the even family `0`. -/
def evFam0_22 : ℕ :=
  nat_literal_priv% (evenFamRow 0 22)

/-- Stored row `23` of the even family `0`. -/
def evFam0_23 : ℕ :=
  nat_literal_priv% (evenFamRow 0 23)

/-- Stored row `24` of the even family `0`. -/
def evFam0_24 : ℕ :=
  nat_literal_priv% (evenFamRow 0 24)

/-- Stored row `25` of the even family `0`. -/
def evFam0_25 : ℕ :=
  nat_literal_priv% (evenFamRow 0 25)

/-- Stored row `26` of the even family `0`. -/
def evFam0_26 : ℕ :=
  nat_literal_priv% (evenFamRow 0 26)

/-- Stored row `27` of the even family `0`. -/
def evFam0_27 : ℕ :=
  nat_literal_priv% (evenFamRow 0 27)

/-- Stored row `28` of the even family `0`. -/
def evFam0_28 : ℕ :=
  nat_literal_priv% (evenFamRow 0 28)

/-- Stored row `29` of the even family `0`. -/
def evFam0_29 : ℕ :=
  nat_literal_priv% (evenFamRow 0 29)

/-- Stored row `30` of the even family `0`. -/
def evFam0_30 : ℕ :=
  nat_literal_priv% (evenFamRow 0 30)

/-- Stored row `31` of the even family `0`. -/
def evFam0_31 : ℕ :=
  nat_literal_priv% (evenFamRow 0 31)

/-- Stored row `32` of the even family `0`. -/
def evFam0_32 : ℕ :=
  nat_literal_priv% (evenFamRow 0 32)

/-- Stored row `33` of the even family `0`. -/
def evFam0_33 : ℕ :=
  nat_literal_priv% (evenFamRow 0 33)

/-- Stored row `34` of the even family `0`. -/
def evFam0_34 : ℕ :=
  nat_literal_priv% (evenFamRow 0 34)

/-- Stored row `35` of the even family `0`. -/
def evFam0_35 : ℕ :=
  nat_literal_priv% (evenFamRow 0 35)

/-- Stored row `36` of the even family `0`. -/
def evFam0_36 : ℕ :=
  nat_literal_priv% (evenFamRow 0 36)

/-- Stored row `37` of the even family `0`. -/
def evFam0_37 : ℕ :=
  nat_literal_priv% (evenFamRow 0 37)

/-- Stored row `38` of the even family `0`. -/
def evFam0_38 : ℕ :=
  nat_literal_priv% (evenFamRow 0 38)

/-- Stored row `39` of the even family `0`. -/
def evFam0_39 : ℕ :=
  nat_literal_priv% (evenFamRow 0 39)

/-- Stored row `40` of the even family `0`. -/
def evFam0_40 : ℕ :=
  nat_literal_priv% (evenFamRow 0 40)

/-- Stored row `41` of the even family `0`. -/
def evFam0_41 : ℕ :=
  nat_literal_priv% (evenFamRow 0 41)

/-- Stored row `42` of the even family `0`. -/
def evFam0_42 : ℕ :=
  nat_literal_priv% (evenFamRow 0 42)

/-- Stored row `43` of the even family `0`. -/
def evFam0_43 : ℕ :=
  nat_literal_priv% (evenFamRow 0 43)

/-- Stored row `44` of the even family `0`. -/
def evFam0_44 : ℕ :=
  nat_literal_priv% (evenFamRow 0 44)

/-- Stored row `45` of the even family `0`. -/
def evFam0_45 : ℕ :=
  nat_literal_priv% (evenFamRow 0 45)

/-- Stored row `46` of the even family `0`. -/
def evFam0_46 : ℕ :=
  nat_literal_priv% (evenFamRow 0 46)

/-- Stored row `47` of the even family `0`. -/
def evFam0_47 : ℕ :=
  nat_literal_priv% (evenFamRow 0 47)

/-- Stored row `48` of the even family `0`. -/
def evFam0_48 : ℕ :=
  nat_literal_priv% (evenFamRow 0 48)

/-- Stored row `49` of the even family `0`. -/
def evFam0_49 : ℕ :=
  nat_literal_priv% (evenFamRow 0 49)

/-- Stored row `50` of the even family `0`. -/
def evFam0_50 : ℕ :=
  nat_literal_priv% (evenFamRow 0 50)

/-- Stored row `51` of the even family `0`. -/
def evFam0_51 : ℕ :=
  nat_literal_priv% (evenFamRow 0 51)

/-- Stored row `52` of the even family `0`. -/
def evFam0_52 : ℕ :=
  nat_literal_priv% (evenFamRow 0 52)

/-- Stored row `53` of the even family `0`. -/
def evFam0_53 : ℕ :=
  nat_literal_priv% (evenFamRow 0 53)

/-- Stored row `54` of the even family `0`. -/
def evFam0_54 : ℕ :=
  nat_literal_priv% (evenFamRow 0 54)

/-- Stored row `55` of the even family `0`. -/
def evFam0_55 : ℕ :=
  nat_literal_priv% (evenFamRow 0 55)

/-- Stored row `56` of the even family `0`. -/
def evFam0_56 : ℕ :=
  nat_literal_priv% (evenFamRow 0 56)

/-- Stored row `57` of the even family `0`. -/
def evFam0_57 : ℕ :=
  nat_literal_priv% (evenFamRow 0 57)

/-- Stored row `58` of the even family `0`. -/
def evFam0_58 : ℕ :=
  nat_literal_priv% (evenFamRow 0 58)

/-- Stored row `59` of the even family `0`. -/
def evFam0_59 : ℕ :=
  nat_literal_priv% (evenFamRow 0 59)

/-- Stored row `60` of the even family `0`. -/
def evFam0_60 : ℕ :=
  nat_literal_priv% (evenFamRow 0 60)

/-- Stored row `61` of the even family `0`. -/
def evFam0_61 : ℕ :=
  nat_literal_priv% (evenFamRow 0 61)

/-- Stored row `62` of the even family `0`. -/
def evFam0_62 : ℕ :=
  nat_literal_priv% (evenFamRow 0 62)

/-- Stored row `63` of the even family `0`. -/
def evFam0_63 : ℕ :=
  nat_literal_priv% (evenFamRow 0 63)

/-- Stored row `64` of the even family `0`. -/
def evFam0_64 : ℕ :=
  nat_literal_priv% (evenFamRow 0 64)

/-- Stored row `65` of the even family `0`. -/
def evFam0_65 : ℕ :=
  nat_literal_priv% (evenFamRow 0 65)

/-- Stored row `66` of the even family `0`. -/
def evFam0_66 : ℕ :=
  nat_literal_priv% (evenFamRow 0 66)

/-- Stored row `67` of the even family `0`. -/
def evFam0_67 : ℕ :=
  nat_literal_priv% (evenFamRow 0 67)

/-- Stored row `68` of the even family `0`. -/
def evFam0_68 : ℕ :=
  nat_literal_priv% (evenFamRow 0 68)

/-- Stored row `69` of the even family `0`. -/
def evFam0_69 : ℕ :=
  nat_literal_priv% (evenFamRow 0 69)

/-- Stored row `70` of the even family `0`. -/
def evFam0_70 : ℕ :=
  nat_literal_priv% (evenFamRow 0 70)

/-- Stored row `71` of the even family `0`. -/
def evFam0_71 : ℕ :=
  nat_literal_priv% (evenFamRow 0 71)

/-- Stored row `72` of the even family `0`. -/
def evFam0_72 : ℕ :=
  nat_literal_priv% (evenFamRow 0 72)

/-- Stored row `73` of the even family `0`. -/
def evFam0_73 : ℕ :=
  nat_literal_priv% (evenFamRow 0 73)

/-- Stored row `74` of the even family `0`. -/
def evFam0_74 : ℕ :=
  nat_literal_priv% (evenFamRow 0 74)

/-- Stored row `75` of the even family `0`. -/
def evFam0_75 : ℕ :=
  nat_literal_priv% (evenFamRow 0 75)

/-- Stored row `76` of the even family `0`. -/
def evFam0_76 : ℕ :=
  nat_literal_priv% (evenFamRow 0 76)

/-- Stored row `77` of the even family `0`. -/
def evFam0_77 : ℕ :=
  nat_literal_priv% (evenFamRow 0 77)

/-- Stored row `78` of the even family `0`. -/
def evFam0_78 : ℕ :=
  nat_literal_priv% (evenFamRow 0 78)

/-- Stored row `79` of the even family `0`. -/
def evFam0_79 : ℕ :=
  nat_literal_priv% (evenFamRow 0 79)

/-- Stored row `80` of the even family `0`. -/
def evFam0_80 : ℕ :=
  nat_literal_priv% (evenFamRow 0 80)

/-- Stored row `81` of the even family `0`. -/
def evFam0_81 : ℕ :=
  nat_literal_priv% (evenFamRow 0 81)

/-- Stored row `82` of the even family `0`. -/
def evFam0_82 : ℕ :=
  nat_literal_priv% (evenFamRow 0 82)

/-- Stored row `83` of the even family `0`. -/
def evFam0_83 : ℕ :=
  nat_literal_priv% (evenFamRow 0 83)

/-- Stored row `84` of the even family `0`. -/
def evFam0_84 : ℕ :=
  nat_literal_priv% (evenFamRow 0 84)

/-- Stored row `85` of the even family `0`. -/
def evFam0_85 : ℕ :=
  nat_literal_priv% (evenFamRow 0 85)

/-- Stored row `86` of the even family `0`. -/
def evFam0_86 : ℕ :=
  nat_literal_priv% (evenFamRow 0 86)

/-- Stored row `87` of the even family `0`. -/
def evFam0_87 : ℕ :=
  nat_literal_priv% (evenFamRow 0 87)

/-- Stored row `88` of the even family `0`. -/
def evFam0_88 : ℕ :=
  nat_literal_priv% (evenFamRow 0 88)

/-- Stored row `89` of the even family `0`. -/
def evFam0_89 : ℕ :=
  nat_literal_priv% (evenFamRow 0 89)

/-- Stored row `90` of the even family `0`. -/
def evFam0_90 : ℕ :=
  nat_literal_priv% (evenFamRow 0 90)

/-- Stored row `91` of the even family `0`. -/
def evFam0_91 : ℕ :=
  nat_literal_priv% (evenFamRow 0 91)

/-- Stored row `92` of the even family `0`. -/
def evFam0_92 : ℕ :=
  nat_literal_priv% (evenFamRow 0 92)

/-- Stored row `93` of the even family `0`. -/
def evFam0_93 : ℕ :=
  nat_literal_priv% (evenFamRow 0 93)

/-- Stored row `94` of the even family `0`. -/
def evFam0_94 : ℕ :=
  nat_literal_priv% (evenFamRow 0 94)

/-- Stored row `95` of the even family `0`. -/
def evFam0_95 : ℕ :=
  nat_literal_priv% (evenFamRow 0 95)

/-- Stored row `96` of the even family `0`. -/
def evFam0_96 : ℕ :=
  nat_literal_priv% (evenFamRow 0 96)

/-- Stored row `97` of the even family `0`. -/
def evFam0_97 : ℕ :=
  nat_literal_priv% (evenFamRow 0 97)

/-- Stored row `98` of the even family `0`. -/
def evFam0_98 : ℕ :=
  nat_literal_priv% (evenFamRow 0 98)

/-- Stored row `99` of the even family `0`. -/
def evFam0_99 : ℕ :=
  nat_literal_priv% (evenFamRow 0 99)

/-- Stored row `100` of the even family `0`. -/
def evFam0_100 : ℕ :=
  nat_literal_priv% (evenFamRow 0 100)

/-- Stored row `101` of the even family `0`. -/
def evFam0_101 : ℕ :=
  nat_literal_priv% (evenFamRow 0 101)

/-- Stored row `102` of the even family `0`. -/
def evFam0_102 : ℕ :=
  nat_literal_priv% (evenFamRow 0 102)

/-- Stored row `103` of the even family `0`. -/
def evFam0_103 : ℕ :=
  nat_literal_priv% (evenFamRow 0 103)

/-- Stored row `104` of the even family `0`. -/
def evFam0_104 : ℕ :=
  nat_literal_priv% (evenFamRow 0 104)

/-- Stored row `105` of the even family `0`. -/
def evFam0_105 : ℕ :=
  nat_literal_priv% (evenFamRow 0 105)

/-- Stored row `106` of the even family `0`. -/
def evFam0_106 : ℕ :=
  nat_literal_priv% (evenFamRow 0 106)

/-- Stored row `107` of the even family `0`. -/
def evFam0_107 : ℕ :=
  nat_literal_priv% (evenFamRow 0 107)

/-- Stored row `108` of the even family `0`. -/
def evFam0_108 : ℕ :=
  nat_literal_priv% (evenFamRow 0 108)

/-- Stored row `109` of the even family `0`. -/
def evFam0_109 : ℕ :=
  nat_literal_priv% (evenFamRow 0 109)

/-- Stored row `110` of the even family `0`. -/
def evFam0_110 : ℕ :=
  nat_literal_priv% (evenFamRow 0 110)

/-- Stored row `111` of the even family `0`. -/
def evFam0_111 : ℕ :=
  nat_literal_priv% (evenFamRow 0 111)

/-- Stored row `112` of the even family `0`. -/
def evFam0_112 : ℕ :=
  nat_literal_priv% (evenFamRow 0 112)

/-- Stored row `113` of the even family `0`. -/
def evFam0_113 : ℕ :=
  nat_literal_priv% (evenFamRow 0 113)

/-- Stored row `114` of the even family `0`. -/
def evFam0_114 : ℕ :=
  nat_literal_priv% (evenFamRow 0 114)

/-- Stored row `115` of the even family `0`. -/
def evFam0_115 : ℕ :=
  nat_literal_priv% (evenFamRow 0 115)

/-- Stored row `116` of the even family `0`. -/
def evFam0_116 : ℕ :=
  nat_literal_priv% (evenFamRow 0 116)

/-- Stored row `117` of the even family `0`. -/
def evFam0_117 : ℕ :=
  nat_literal_priv% (evenFamRow 0 117)

/-- Stored row `118` of the even family `0`. -/
def evFam0_118 : ℕ :=
  nat_literal_priv% (evenFamRow 0 118)

/-- Stored row `119` of the even family `0`. -/
def evFam0_119 : ℕ :=
  nat_literal_priv% (evenFamRow 0 119)

/-- Stored row `120` of the even family `0`. -/
def evFam0_120 : ℕ :=
  nat_literal_priv% (evenFamRow 0 120)

/-- Stored row `121` of the even family `0`. -/
def evFam0_121 : ℕ :=
  nat_literal_priv% (evenFamRow 0 121)

/-- Stored row `122` of the even family `0`. -/
def evFam0_122 : ℕ :=
  nat_literal_priv% (evenFamRow 0 122)

/-- Stored row `123` of the even family `0`. -/
def evFam0_123 : ℕ :=
  nat_literal_priv% (evenFamRow 0 123)

/-- Stored row `124` of the even family `0`. -/
def evFam0_124 : ℕ :=
  nat_literal_priv% (evenFamRow 0 124)

/-- Stored row `125` of the even family `0`. -/
def evFam0_125 : ℕ :=
  nat_literal_priv% (evenFamRow 0 125)

/-- Stored row `126` of the even family `0`. -/
def evFam0_126 : ℕ :=
  nat_literal_priv% (evenFamRow 0 126)

/-- Stored row `127` of the even family `0`. -/
def evFam0_127 : ℕ :=
  nat_literal_priv% (evenFamRow 0 127)

/-- Stored row `128` of the even family `0`. -/
def evFam0_128 : ℕ :=
  nat_literal_priv% (evenFamRow 0 128)

/-- Stored row `129` of the even family `0`. -/
def evFam0_129 : ℕ :=
  nat_literal_priv% (evenFamRow 0 129)

/-- Stored row `130` of the even family `0`. -/
def evFam0_130 : ℕ :=
  nat_literal_priv% (evenFamRow 0 130)

/-- Stored row `131` of the even family `0`. -/
def evFam0_131 : ℕ :=
  nat_literal_priv% (evenFamRow 0 131)

/-- Stored row `132` of the even family `0`. -/
def evFam0_132 : ℕ :=
  nat_literal_priv% (evenFamRow 0 132)

/-- Stored row `133` of the even family `0`. -/
def evFam0_133 : ℕ :=
  nat_literal_priv% (evenFamRow 0 133)

/-- Stored row `134` of the even family `0`. -/
def evFam0_134 : ℕ :=
  nat_literal_priv% (evenFamRow 0 134)

/-- Stored row `135` of the even family `0`. -/
def evFam0_135 : ℕ :=
  nat_literal_priv% (evenFamRow 0 135)

/-- Stored row `136` of the even family `0`. -/
def evFam0_136 : ℕ :=
  nat_literal_priv% (evenFamRow 0 136)

/-- Stored row `137` of the even family `0`. -/
def evFam0_137 : ℕ :=
  nat_literal_priv% (evenFamRow 0 137)

/-- Stored row `138` of the even family `0`. -/
def evFam0_138 : ℕ :=
  nat_literal_priv% (evenFamRow 0 138)

/-- Stored row `139` of the even family `0`. -/
def evFam0_139 : ℕ :=
  nat_literal_priv% (evenFamRow 0 139)

/-- Stored row `140` of the even family `0`. -/
def evFam0_140 : ℕ :=
  nat_literal_priv% (evenFamRow 0 140)

/-- Stored row `141` of the even family `0`. -/
def evFam0_141 : ℕ :=
  nat_literal_priv% (evenFamRow 0 141)

/-- Stored row `142` of the even family `0`. -/
def evFam0_142 : ℕ :=
  nat_literal_priv% (evenFamRow 0 142)

/-- Stored row `143` of the even family `0`. -/
def evFam0_143 : ℕ :=
  nat_literal_priv% (evenFamRow 0 143)

/-- Stored row `144` of the even family `0`. -/
def evFam0_144 : ℕ :=
  nat_literal_priv% (evenFamRow 0 144)

/-- Stored row `145` of the even family `0`. -/
def evFam0_145 : ℕ :=
  nat_literal_priv% (evenFamRow 0 145)

/-- Stored row `146` of the even family `0`. -/
def evFam0_146 : ℕ :=
  nat_literal_priv% (evenFamRow 0 146)

/-- Stored row `147` of the even family `0`. -/
def evFam0_147 : ℕ :=
  nat_literal_priv% (evenFamRow 0 147)

/-- Stored row `148` of the even family `0`. -/
def evFam0_148 : ℕ :=
  nat_literal_priv% (evenFamRow 0 148)

/-- Stored row `149` of the even family `0`. -/
def evFam0_149 : ℕ :=
  nat_literal_priv% (evenFamRow 0 149)

/-- The stored rows of the even family `0` from the first. -/
def evFamList0 : List ℕ :=
  [evFam0_0, evFam0_1, evFam0_2, evFam0_3, evFam0_4, evFam0_5, evFam0_6, evFam0_7, evFam0_8,
    evFam0_9, evFam0_10, evFam0_11, evFam0_12, evFam0_13, evFam0_14, evFam0_15, evFam0_16,
    evFam0_17, evFam0_18, evFam0_19, evFam0_20, evFam0_21, evFam0_22, evFam0_23, evFam0_24,
    evFam0_25, evFam0_26, evFam0_27, evFam0_28, evFam0_29, evFam0_30, evFam0_31, evFam0_32,
    evFam0_33, evFam0_34, evFam0_35, evFam0_36, evFam0_37, evFam0_38, evFam0_39, evFam0_40,
    evFam0_41, evFam0_42, evFam0_43, evFam0_44, evFam0_45, evFam0_46, evFam0_47, evFam0_48,
    evFam0_49, evFam0_50, evFam0_51, evFam0_52, evFam0_53, evFam0_54, evFam0_55, evFam0_56,
    evFam0_57, evFam0_58, evFam0_59, evFam0_60, evFam0_61, evFam0_62, evFam0_63, evFam0_64,
    evFam0_65, evFam0_66, evFam0_67, evFam0_68, evFam0_69, evFam0_70, evFam0_71, evFam0_72,
    evFam0_73, evFam0_74, evFam0_75, evFam0_76, evFam0_77, evFam0_78, evFam0_79, evFam0_80,
    evFam0_81, evFam0_82, evFam0_83, evFam0_84, evFam0_85, evFam0_86, evFam0_87, evFam0_88,
    evFam0_89, evFam0_90, evFam0_91, evFam0_92, evFam0_93, evFam0_94, evFam0_95, evFam0_96,
    evFam0_97, evFam0_98, evFam0_99, evFam0_100, evFam0_101, evFam0_102, evFam0_103, evFam0_104,
    evFam0_105, evFam0_106, evFam0_107, evFam0_108, evFam0_109, evFam0_110, evFam0_111, evFam0_112,
    evFam0_113, evFam0_114, evFam0_115, evFam0_116, evFam0_117, evFam0_118, evFam0_119, evFam0_120,
    evFam0_121, evFam0_122, evFam0_123, evFam0_124, evFam0_125, evFam0_126, evFam0_127, evFam0_128,
    evFam0_129, evFam0_130, evFam0_131, evFam0_132, evFam0_133, evFam0_134, evFam0_135, evFam0_136,
    evFam0_137, evFam0_138, evFam0_139, evFam0_140, evFam0_141, evFam0_142, evFam0_143, evFam0_144,
    evFam0_145, evFam0_146, evFam0_147, evFam0_148, evFam0_149]

/-- The sum of the stored rows of the even family `0`. -/
def evFamSum0 : ℕ :=
  nat_literal_priv% (listRowSum evFamList0)

end NavierStokes.Nonuniqueness.EvenResidual
