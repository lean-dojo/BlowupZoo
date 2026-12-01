/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.EnergyRowPack
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Determinant.EnergyRowPack -- shake: keep

/-!
# Stored angular rows of the energy kernel, family 6

The 150 packed rows `energyRowPack 496 150 64 6 l`, `l < 150`, of the family `6` (601
slots of 496 bits), computed during elaboration, and their lookup `energyRows6At` by a balanced
tree of comparisons. `Certificates.EnergyRows6` compares them with their definition. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `6`. -/
def energyRows6_0 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 0)

/-- Stored row `1` of family `6`. -/
def energyRows6_1 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 1)

/-- Stored row `2` of family `6`. -/
def energyRows6_2 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 2)

/-- Stored row `3` of family `6`. -/
def energyRows6_3 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 3)

/-- Stored row `4` of family `6`. -/
def energyRows6_4 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 4)

/-- Stored row `5` of family `6`. -/
def energyRows6_5 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 5)

/-- Stored row `6` of family `6`. -/
def energyRows6_6 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 6)

/-- Stored row `7` of family `6`. -/
def energyRows6_7 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 7)

/-- Stored row `8` of family `6`. -/
def energyRows6_8 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 8)

/-- Stored row `9` of family `6`. -/
def energyRows6_9 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 9)

/-- Stored row `10` of family `6`. -/
def energyRows6_10 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 10)

/-- Stored row `11` of family `6`. -/
def energyRows6_11 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 11)

/-- Stored row `12` of family `6`. -/
def energyRows6_12 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 12)

/-- Stored row `13` of family `6`. -/
def energyRows6_13 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 13)

/-- Stored row `14` of family `6`. -/
def energyRows6_14 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 14)

/-- Stored row `15` of family `6`. -/
def energyRows6_15 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 15)

/-- Stored row `16` of family `6`. -/
def energyRows6_16 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 16)

/-- Stored row `17` of family `6`. -/
def energyRows6_17 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 17)

/-- Stored row `18` of family `6`. -/
def energyRows6_18 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 18)

/-- Stored row `19` of family `6`. -/
def energyRows6_19 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 19)

/-- Stored row `20` of family `6`. -/
def energyRows6_20 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 20)

/-- Stored row `21` of family `6`. -/
def energyRows6_21 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 21)

/-- Stored row `22` of family `6`. -/
def energyRows6_22 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 22)

/-- Stored row `23` of family `6`. -/
def energyRows6_23 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 23)

/-- Stored row `24` of family `6`. -/
def energyRows6_24 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 24)

/-- Stored row `25` of family `6`. -/
def energyRows6_25 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 25)

/-- Stored row `26` of family `6`. -/
def energyRows6_26 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 26)

/-- Stored row `27` of family `6`. -/
def energyRows6_27 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 27)

/-- Stored row `28` of family `6`. -/
def energyRows6_28 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 28)

/-- Stored row `29` of family `6`. -/
def energyRows6_29 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 29)

/-- Stored row `30` of family `6`. -/
def energyRows6_30 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 30)

/-- Stored row `31` of family `6`. -/
def energyRows6_31 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 31)

/-- Stored row `32` of family `6`. -/
def energyRows6_32 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 32)

/-- Stored row `33` of family `6`. -/
def energyRows6_33 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 33)

/-- Stored row `34` of family `6`. -/
def energyRows6_34 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 34)

/-- Stored row `35` of family `6`. -/
def energyRows6_35 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 35)

/-- Stored row `36` of family `6`. -/
def energyRows6_36 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 36)

/-- Stored row `37` of family `6`. -/
def energyRows6_37 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 37)

/-- Stored row `38` of family `6`. -/
def energyRows6_38 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 38)

/-- Stored row `39` of family `6`. -/
def energyRows6_39 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 39)

/-- Stored row `40` of family `6`. -/
def energyRows6_40 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 40)

/-- Stored row `41` of family `6`. -/
def energyRows6_41 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 41)

/-- Stored row `42` of family `6`. -/
def energyRows6_42 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 42)

/-- Stored row `43` of family `6`. -/
def energyRows6_43 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 43)

/-- Stored row `44` of family `6`. -/
def energyRows6_44 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 44)

/-- Stored row `45` of family `6`. -/
def energyRows6_45 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 45)

/-- Stored row `46` of family `6`. -/
def energyRows6_46 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 46)

/-- Stored row `47` of family `6`. -/
def energyRows6_47 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 47)

/-- Stored row `48` of family `6`. -/
def energyRows6_48 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 48)

/-- Stored row `49` of family `6`. -/
def energyRows6_49 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 49)

/-- Stored row `50` of family `6`. -/
def energyRows6_50 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 50)

/-- Stored row `51` of family `6`. -/
def energyRows6_51 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 51)

/-- Stored row `52` of family `6`. -/
def energyRows6_52 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 52)

/-- Stored row `53` of family `6`. -/
def energyRows6_53 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 53)

/-- Stored row `54` of family `6`. -/
def energyRows6_54 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 54)

/-- Stored row `55` of family `6`. -/
def energyRows6_55 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 55)

/-- Stored row `56` of family `6`. -/
def energyRows6_56 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 56)

/-- Stored row `57` of family `6`. -/
def energyRows6_57 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 57)

/-- Stored row `58` of family `6`. -/
def energyRows6_58 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 58)

/-- Stored row `59` of family `6`. -/
def energyRows6_59 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 59)

/-- Stored row `60` of family `6`. -/
def energyRows6_60 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 60)

/-- Stored row `61` of family `6`. -/
def energyRows6_61 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 61)

/-- Stored row `62` of family `6`. -/
def energyRows6_62 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 62)

/-- Stored row `63` of family `6`. -/
def energyRows6_63 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 63)

/-- Stored row `64` of family `6`. -/
def energyRows6_64 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 64)

/-- Stored row `65` of family `6`. -/
def energyRows6_65 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 65)

/-- Stored row `66` of family `6`. -/
def energyRows6_66 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 66)

/-- Stored row `67` of family `6`. -/
def energyRows6_67 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 67)

/-- Stored row `68` of family `6`. -/
def energyRows6_68 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 68)

/-- Stored row `69` of family `6`. -/
def energyRows6_69 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 69)

/-- Stored row `70` of family `6`. -/
def energyRows6_70 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 70)

/-- Stored row `71` of family `6`. -/
def energyRows6_71 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 71)

/-- Stored row `72` of family `6`. -/
def energyRows6_72 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 72)

/-- Stored row `73` of family `6`. -/
def energyRows6_73 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 73)

/-- Stored row `74` of family `6`. -/
def energyRows6_74 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 74)

/-- Stored row `75` of family `6`. -/
def energyRows6_75 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 75)

/-- Stored row `76` of family `6`. -/
def energyRows6_76 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 76)

/-- Stored row `77` of family `6`. -/
def energyRows6_77 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 77)

/-- Stored row `78` of family `6`. -/
def energyRows6_78 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 78)

/-- Stored row `79` of family `6`. -/
def energyRows6_79 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 79)

/-- Stored row `80` of family `6`. -/
def energyRows6_80 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 80)

/-- Stored row `81` of family `6`. -/
def energyRows6_81 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 81)

/-- Stored row `82` of family `6`. -/
def energyRows6_82 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 82)

/-- Stored row `83` of family `6`. -/
def energyRows6_83 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 83)

/-- Stored row `84` of family `6`. -/
def energyRows6_84 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 84)

/-- Stored row `85` of family `6`. -/
def energyRows6_85 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 85)

/-- Stored row `86` of family `6`. -/
def energyRows6_86 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 86)

/-- Stored row `87` of family `6`. -/
def energyRows6_87 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 87)

/-- Stored row `88` of family `6`. -/
def energyRows6_88 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 88)

/-- Stored row `89` of family `6`. -/
def energyRows6_89 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 89)

/-- Stored row `90` of family `6`. -/
def energyRows6_90 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 90)

/-- Stored row `91` of family `6`. -/
def energyRows6_91 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 91)

/-- Stored row `92` of family `6`. -/
def energyRows6_92 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 92)

/-- Stored row `93` of family `6`. -/
def energyRows6_93 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 93)

/-- Stored row `94` of family `6`. -/
def energyRows6_94 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 94)

/-- Stored row `95` of family `6`. -/
def energyRows6_95 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 95)

/-- Stored row `96` of family `6`. -/
def energyRows6_96 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 96)

/-- Stored row `97` of family `6`. -/
def energyRows6_97 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 97)

/-- Stored row `98` of family `6`. -/
def energyRows6_98 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 98)

/-- Stored row `99` of family `6`. -/
def energyRows6_99 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 99)

/-- Stored row `100` of family `6`. -/
def energyRows6_100 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 100)

/-- Stored row `101` of family `6`. -/
def energyRows6_101 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 101)

/-- Stored row `102` of family `6`. -/
def energyRows6_102 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 102)

/-- Stored row `103` of family `6`. -/
def energyRows6_103 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 103)

/-- Stored row `104` of family `6`. -/
def energyRows6_104 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 104)

/-- Stored row `105` of family `6`. -/
def energyRows6_105 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 105)

/-- Stored row `106` of family `6`. -/
def energyRows6_106 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 106)

/-- Stored row `107` of family `6`. -/
def energyRows6_107 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 107)

/-- Stored row `108` of family `6`. -/
def energyRows6_108 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 108)

/-- Stored row `109` of family `6`. -/
def energyRows6_109 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 109)

/-- Stored row `110` of family `6`. -/
def energyRows6_110 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 110)

/-- Stored row `111` of family `6`. -/
def energyRows6_111 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 111)

/-- Stored row `112` of family `6`. -/
def energyRows6_112 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 112)

/-- Stored row `113` of family `6`. -/
def energyRows6_113 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 113)

/-- Stored row `114` of family `6`. -/
def energyRows6_114 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 114)

/-- Stored row `115` of family `6`. -/
def energyRows6_115 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 115)

/-- Stored row `116` of family `6`. -/
def energyRows6_116 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 116)

/-- Stored row `117` of family `6`. -/
def energyRows6_117 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 117)

/-- Stored row `118` of family `6`. -/
def energyRows6_118 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 118)

/-- Stored row `119` of family `6`. -/
def energyRows6_119 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 119)

/-- Stored row `120` of family `6`. -/
def energyRows6_120 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 120)

/-- Stored row `121` of family `6`. -/
def energyRows6_121 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 121)

/-- Stored row `122` of family `6`. -/
def energyRows6_122 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 122)

/-- Stored row `123` of family `6`. -/
def energyRows6_123 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 123)

/-- Stored row `124` of family `6`. -/
def energyRows6_124 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 124)

/-- Stored row `125` of family `6`. -/
def energyRows6_125 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 125)

/-- Stored row `126` of family `6`. -/
def energyRows6_126 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 126)

/-- Stored row `127` of family `6`. -/
def energyRows6_127 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 127)

/-- Stored row `128` of family `6`. -/
def energyRows6_128 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 128)

/-- Stored row `129` of family `6`. -/
def energyRows6_129 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 129)

/-- Stored row `130` of family `6`. -/
def energyRows6_130 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 130)

/-- Stored row `131` of family `6`. -/
def energyRows6_131 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 131)

/-- Stored row `132` of family `6`. -/
def energyRows6_132 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 132)

/-- Stored row `133` of family `6`. -/
def energyRows6_133 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 133)

/-- Stored row `134` of family `6`. -/
def energyRows6_134 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 134)

/-- Stored row `135` of family `6`. -/
def energyRows6_135 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 135)

/-- Stored row `136` of family `6`. -/
def energyRows6_136 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 136)

/-- Stored row `137` of family `6`. -/
def energyRows6_137 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 137)

/-- Stored row `138` of family `6`. -/
def energyRows6_138 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 138)

/-- Stored row `139` of family `6`. -/
def energyRows6_139 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 139)

/-- Stored row `140` of family `6`. -/
def energyRows6_140 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 140)

/-- Stored row `141` of family `6`. -/
def energyRows6_141 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 141)

/-- Stored row `142` of family `6`. -/
def energyRows6_142 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 142)

/-- Stored row `143` of family `6`. -/
def energyRows6_143 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 143)

/-- Stored row `144` of family `6`. -/
def energyRows6_144 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 144)

/-- Stored row `145` of family `6`. -/
def energyRows6_145 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 145)

/-- Stored row `146` of family `6`. -/
def energyRows6_146 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 146)

/-- Stored row `147` of family `6`. -/
def energyRows6_147 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 147)

/-- Stored row `148` of family `6`. -/
def energyRows6_148 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 148)

/-- Stored row `149` of family `6`. -/
def energyRows6_149 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 6 149)

/-- The stored row `l` of family `6`. -/
def energyRows6At (l : ℕ) : ℕ :=
  if l < 75 then
    if l < 37 then
      if l < 18 then
        if l < 9 then
          if l < 4 then
            if l < 2 then
              if l < 1 then
                energyRows6_0
              else
                energyRows6_1
            else
              if l < 3 then
                energyRows6_2
              else
                energyRows6_3
          else
            if l < 6 then
              if l < 5 then
                energyRows6_4
              else
                energyRows6_5
            else
              if l < 7 then
                energyRows6_6
              else
                if l < 8 then
                  energyRows6_7
                else
                  energyRows6_8
        else
          if l < 13 then
            if l < 11 then
              if l < 10 then
                energyRows6_9
              else
                energyRows6_10
            else
              if l < 12 then
                energyRows6_11
              else
                energyRows6_12
          else
            if l < 15 then
              if l < 14 then
                energyRows6_13
              else
                energyRows6_14
            else
              if l < 16 then
                energyRows6_15
              else
                if l < 17 then
                  energyRows6_16
                else
                  energyRows6_17
      else
        if l < 27 then
          if l < 22 then
            if l < 20 then
              if l < 19 then
                energyRows6_18
              else
                energyRows6_19
            else
              if l < 21 then
                energyRows6_20
              else
                energyRows6_21
          else
            if l < 24 then
              if l < 23 then
                energyRows6_22
              else
                energyRows6_23
            else
              if l < 25 then
                energyRows6_24
              else
                if l < 26 then
                  energyRows6_25
                else
                  energyRows6_26
        else
          if l < 32 then
            if l < 29 then
              if l < 28 then
                energyRows6_27
              else
                energyRows6_28
            else
              if l < 30 then
                energyRows6_29
              else
                if l < 31 then
                  energyRows6_30
                else
                  energyRows6_31
          else
            if l < 34 then
              if l < 33 then
                energyRows6_32
              else
                energyRows6_33
            else
              if l < 35 then
                energyRows6_34
              else
                if l < 36 then
                  energyRows6_35
                else
                  energyRows6_36
    else
      if l < 56 then
        if l < 46 then
          if l < 41 then
            if l < 39 then
              if l < 38 then
                energyRows6_37
              else
                energyRows6_38
            else
              if l < 40 then
                energyRows6_39
              else
                energyRows6_40
          else
            if l < 43 then
              if l < 42 then
                energyRows6_41
              else
                energyRows6_42
            else
              if l < 44 then
                energyRows6_43
              else
                if l < 45 then
                  energyRows6_44
                else
                  energyRows6_45
        else
          if l < 51 then
            if l < 48 then
              if l < 47 then
                energyRows6_46
              else
                energyRows6_47
            else
              if l < 49 then
                energyRows6_48
              else
                if l < 50 then
                  energyRows6_49
                else
                  energyRows6_50
          else
            if l < 53 then
              if l < 52 then
                energyRows6_51
              else
                energyRows6_52
            else
              if l < 54 then
                energyRows6_53
              else
                if l < 55 then
                  energyRows6_54
                else
                  energyRows6_55
      else
        if l < 65 then
          if l < 60 then
            if l < 58 then
              if l < 57 then
                energyRows6_56
              else
                energyRows6_57
            else
              if l < 59 then
                energyRows6_58
              else
                energyRows6_59
          else
            if l < 62 then
              if l < 61 then
                energyRows6_60
              else
                energyRows6_61
            else
              if l < 63 then
                energyRows6_62
              else
                if l < 64 then
                  energyRows6_63
                else
                  energyRows6_64
        else
          if l < 70 then
            if l < 67 then
              if l < 66 then
                energyRows6_65
              else
                energyRows6_66
            else
              if l < 68 then
                energyRows6_67
              else
                if l < 69 then
                  energyRows6_68
                else
                  energyRows6_69
          else
            if l < 72 then
              if l < 71 then
                energyRows6_70
              else
                energyRows6_71
            else
              if l < 73 then
                energyRows6_72
              else
                if l < 74 then
                  energyRows6_73
                else
                  energyRows6_74
  else
    if l < 112 then
      if l < 93 then
        if l < 84 then
          if l < 79 then
            if l < 77 then
              if l < 76 then
                energyRows6_75
              else
                energyRows6_76
            else
              if l < 78 then
                energyRows6_77
              else
                energyRows6_78
          else
            if l < 81 then
              if l < 80 then
                energyRows6_79
              else
                energyRows6_80
            else
              if l < 82 then
                energyRows6_81
              else
                if l < 83 then
                  energyRows6_82
                else
                  energyRows6_83
        else
          if l < 88 then
            if l < 86 then
              if l < 85 then
                energyRows6_84
              else
                energyRows6_85
            else
              if l < 87 then
                energyRows6_86
              else
                energyRows6_87
          else
            if l < 90 then
              if l < 89 then
                energyRows6_88
              else
                energyRows6_89
            else
              if l < 91 then
                energyRows6_90
              else
                if l < 92 then
                  energyRows6_91
                else
                  energyRows6_92
      else
        if l < 102 then
          if l < 97 then
            if l < 95 then
              if l < 94 then
                energyRows6_93
              else
                energyRows6_94
            else
              if l < 96 then
                energyRows6_95
              else
                energyRows6_96
          else
            if l < 99 then
              if l < 98 then
                energyRows6_97
              else
                energyRows6_98
            else
              if l < 100 then
                energyRows6_99
              else
                if l < 101 then
                  energyRows6_100
                else
                  energyRows6_101
        else
          if l < 107 then
            if l < 104 then
              if l < 103 then
                energyRows6_102
              else
                energyRows6_103
            else
              if l < 105 then
                energyRows6_104
              else
                if l < 106 then
                  energyRows6_105
                else
                  energyRows6_106
          else
            if l < 109 then
              if l < 108 then
                energyRows6_107
              else
                energyRows6_108
            else
              if l < 110 then
                energyRows6_109
              else
                if l < 111 then
                  energyRows6_110
                else
                  energyRows6_111
    else
      if l < 131 then
        if l < 121 then
          if l < 116 then
            if l < 114 then
              if l < 113 then
                energyRows6_112
              else
                energyRows6_113
            else
              if l < 115 then
                energyRows6_114
              else
                energyRows6_115
          else
            if l < 118 then
              if l < 117 then
                energyRows6_116
              else
                energyRows6_117
            else
              if l < 119 then
                energyRows6_118
              else
                if l < 120 then
                  energyRows6_119
                else
                  energyRows6_120
        else
          if l < 126 then
            if l < 123 then
              if l < 122 then
                energyRows6_121
              else
                energyRows6_122
            else
              if l < 124 then
                energyRows6_123
              else
                if l < 125 then
                  energyRows6_124
                else
                  energyRows6_125
          else
            if l < 128 then
              if l < 127 then
                energyRows6_126
              else
                energyRows6_127
            else
              if l < 129 then
                energyRows6_128
              else
                if l < 130 then
                  energyRows6_129
                else
                  energyRows6_130
      else
        if l < 140 then
          if l < 135 then
            if l < 133 then
              if l < 132 then
                energyRows6_131
              else
                energyRows6_132
            else
              if l < 134 then
                energyRows6_133
              else
                energyRows6_134
          else
            if l < 137 then
              if l < 136 then
                energyRows6_135
              else
                energyRows6_136
            else
              if l < 138 then
                energyRows6_137
              else
                if l < 139 then
                  energyRows6_138
                else
                  energyRows6_139
        else
          if l < 145 then
            if l < 142 then
              if l < 141 then
                energyRows6_140
              else
                energyRows6_141
            else
              if l < 143 then
                energyRows6_142
              else
                if l < 144 then
                  energyRows6_143
                else
                  energyRows6_144
          else
            if l < 147 then
              if l < 146 then
                energyRows6_145
              else
                energyRows6_146
            else
              if l < 148 then
                energyRows6_147
              else
                if l < 149 then
                  energyRows6_148
                else
                  energyRows6_149

end NavierStokes.Nonuniqueness.Determinant
