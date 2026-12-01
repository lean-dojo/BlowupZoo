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
# Stored angular rows of the energy kernel, family 7

The 150 packed rows `energyRowPack 496 150 64 7 l`, `l < 150`, of the family `7` (601
slots of 496 bits), computed during elaboration, and their lookup `energyRows7At` by a balanced
tree of comparisons. `Certificates.EnergyRows7` compares them with their definition. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `7`. -/
def energyRows7_0 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 0)

/-- Stored row `1` of family `7`. -/
def energyRows7_1 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 1)

/-- Stored row `2` of family `7`. -/
def energyRows7_2 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 2)

/-- Stored row `3` of family `7`. -/
def energyRows7_3 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 3)

/-- Stored row `4` of family `7`. -/
def energyRows7_4 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 4)

/-- Stored row `5` of family `7`. -/
def energyRows7_5 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 5)

/-- Stored row `6` of family `7`. -/
def energyRows7_6 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 6)

/-- Stored row `7` of family `7`. -/
def energyRows7_7 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 7)

/-- Stored row `8` of family `7`. -/
def energyRows7_8 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 8)

/-- Stored row `9` of family `7`. -/
def energyRows7_9 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 9)

/-- Stored row `10` of family `7`. -/
def energyRows7_10 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 10)

/-- Stored row `11` of family `7`. -/
def energyRows7_11 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 11)

/-- Stored row `12` of family `7`. -/
def energyRows7_12 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 12)

/-- Stored row `13` of family `7`. -/
def energyRows7_13 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 13)

/-- Stored row `14` of family `7`. -/
def energyRows7_14 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 14)

/-- Stored row `15` of family `7`. -/
def energyRows7_15 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 15)

/-- Stored row `16` of family `7`. -/
def energyRows7_16 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 16)

/-- Stored row `17` of family `7`. -/
def energyRows7_17 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 17)

/-- Stored row `18` of family `7`. -/
def energyRows7_18 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 18)

/-- Stored row `19` of family `7`. -/
def energyRows7_19 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 19)

/-- Stored row `20` of family `7`. -/
def energyRows7_20 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 20)

/-- Stored row `21` of family `7`. -/
def energyRows7_21 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 21)

/-- Stored row `22` of family `7`. -/
def energyRows7_22 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 22)

/-- Stored row `23` of family `7`. -/
def energyRows7_23 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 23)

/-- Stored row `24` of family `7`. -/
def energyRows7_24 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 24)

/-- Stored row `25` of family `7`. -/
def energyRows7_25 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 25)

/-- Stored row `26` of family `7`. -/
def energyRows7_26 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 26)

/-- Stored row `27` of family `7`. -/
def energyRows7_27 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 27)

/-- Stored row `28` of family `7`. -/
def energyRows7_28 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 28)

/-- Stored row `29` of family `7`. -/
def energyRows7_29 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 29)

/-- Stored row `30` of family `7`. -/
def energyRows7_30 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 30)

/-- Stored row `31` of family `7`. -/
def energyRows7_31 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 31)

/-- Stored row `32` of family `7`. -/
def energyRows7_32 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 32)

/-- Stored row `33` of family `7`. -/
def energyRows7_33 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 33)

/-- Stored row `34` of family `7`. -/
def energyRows7_34 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 34)

/-- Stored row `35` of family `7`. -/
def energyRows7_35 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 35)

/-- Stored row `36` of family `7`. -/
def energyRows7_36 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 36)

/-- Stored row `37` of family `7`. -/
def energyRows7_37 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 37)

/-- Stored row `38` of family `7`. -/
def energyRows7_38 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 38)

/-- Stored row `39` of family `7`. -/
def energyRows7_39 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 39)

/-- Stored row `40` of family `7`. -/
def energyRows7_40 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 40)

/-- Stored row `41` of family `7`. -/
def energyRows7_41 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 41)

/-- Stored row `42` of family `7`. -/
def energyRows7_42 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 42)

/-- Stored row `43` of family `7`. -/
def energyRows7_43 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 43)

/-- Stored row `44` of family `7`. -/
def energyRows7_44 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 44)

/-- Stored row `45` of family `7`. -/
def energyRows7_45 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 45)

/-- Stored row `46` of family `7`. -/
def energyRows7_46 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 46)

/-- Stored row `47` of family `7`. -/
def energyRows7_47 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 47)

/-- Stored row `48` of family `7`. -/
def energyRows7_48 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 48)

/-- Stored row `49` of family `7`. -/
def energyRows7_49 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 49)

/-- Stored row `50` of family `7`. -/
def energyRows7_50 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 50)

/-- Stored row `51` of family `7`. -/
def energyRows7_51 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 51)

/-- Stored row `52` of family `7`. -/
def energyRows7_52 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 52)

/-- Stored row `53` of family `7`. -/
def energyRows7_53 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 53)

/-- Stored row `54` of family `7`. -/
def energyRows7_54 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 54)

/-- Stored row `55` of family `7`. -/
def energyRows7_55 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 55)

/-- Stored row `56` of family `7`. -/
def energyRows7_56 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 56)

/-- Stored row `57` of family `7`. -/
def energyRows7_57 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 57)

/-- Stored row `58` of family `7`. -/
def energyRows7_58 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 58)

/-- Stored row `59` of family `7`. -/
def energyRows7_59 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 59)

/-- Stored row `60` of family `7`. -/
def energyRows7_60 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 60)

/-- Stored row `61` of family `7`. -/
def energyRows7_61 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 61)

/-- Stored row `62` of family `7`. -/
def energyRows7_62 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 62)

/-- Stored row `63` of family `7`. -/
def energyRows7_63 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 63)

/-- Stored row `64` of family `7`. -/
def energyRows7_64 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 64)

/-- Stored row `65` of family `7`. -/
def energyRows7_65 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 65)

/-- Stored row `66` of family `7`. -/
def energyRows7_66 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 66)

/-- Stored row `67` of family `7`. -/
def energyRows7_67 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 67)

/-- Stored row `68` of family `7`. -/
def energyRows7_68 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 68)

/-- Stored row `69` of family `7`. -/
def energyRows7_69 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 69)

/-- Stored row `70` of family `7`. -/
def energyRows7_70 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 70)

/-- Stored row `71` of family `7`. -/
def energyRows7_71 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 71)

/-- Stored row `72` of family `7`. -/
def energyRows7_72 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 72)

/-- Stored row `73` of family `7`. -/
def energyRows7_73 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 73)

/-- Stored row `74` of family `7`. -/
def energyRows7_74 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 74)

/-- Stored row `75` of family `7`. -/
def energyRows7_75 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 75)

/-- Stored row `76` of family `7`. -/
def energyRows7_76 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 76)

/-- Stored row `77` of family `7`. -/
def energyRows7_77 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 77)

/-- Stored row `78` of family `7`. -/
def energyRows7_78 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 78)

/-- Stored row `79` of family `7`. -/
def energyRows7_79 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 79)

/-- Stored row `80` of family `7`. -/
def energyRows7_80 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 80)

/-- Stored row `81` of family `7`. -/
def energyRows7_81 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 81)

/-- Stored row `82` of family `7`. -/
def energyRows7_82 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 82)

/-- Stored row `83` of family `7`. -/
def energyRows7_83 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 83)

/-- Stored row `84` of family `7`. -/
def energyRows7_84 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 84)

/-- Stored row `85` of family `7`. -/
def energyRows7_85 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 85)

/-- Stored row `86` of family `7`. -/
def energyRows7_86 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 86)

/-- Stored row `87` of family `7`. -/
def energyRows7_87 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 87)

/-- Stored row `88` of family `7`. -/
def energyRows7_88 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 88)

/-- Stored row `89` of family `7`. -/
def energyRows7_89 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 89)

/-- Stored row `90` of family `7`. -/
def energyRows7_90 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 90)

/-- Stored row `91` of family `7`. -/
def energyRows7_91 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 91)

/-- Stored row `92` of family `7`. -/
def energyRows7_92 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 92)

/-- Stored row `93` of family `7`. -/
def energyRows7_93 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 93)

/-- Stored row `94` of family `7`. -/
def energyRows7_94 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 94)

/-- Stored row `95` of family `7`. -/
def energyRows7_95 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 95)

/-- Stored row `96` of family `7`. -/
def energyRows7_96 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 96)

/-- Stored row `97` of family `7`. -/
def energyRows7_97 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 97)

/-- Stored row `98` of family `7`. -/
def energyRows7_98 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 98)

/-- Stored row `99` of family `7`. -/
def energyRows7_99 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 99)

/-- Stored row `100` of family `7`. -/
def energyRows7_100 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 100)

/-- Stored row `101` of family `7`. -/
def energyRows7_101 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 101)

/-- Stored row `102` of family `7`. -/
def energyRows7_102 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 102)

/-- Stored row `103` of family `7`. -/
def energyRows7_103 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 103)

/-- Stored row `104` of family `7`. -/
def energyRows7_104 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 104)

/-- Stored row `105` of family `7`. -/
def energyRows7_105 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 105)

/-- Stored row `106` of family `7`. -/
def energyRows7_106 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 106)

/-- Stored row `107` of family `7`. -/
def energyRows7_107 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 107)

/-- Stored row `108` of family `7`. -/
def energyRows7_108 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 108)

/-- Stored row `109` of family `7`. -/
def energyRows7_109 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 109)

/-- Stored row `110` of family `7`. -/
def energyRows7_110 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 110)

/-- Stored row `111` of family `7`. -/
def energyRows7_111 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 111)

/-- Stored row `112` of family `7`. -/
def energyRows7_112 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 112)

/-- Stored row `113` of family `7`. -/
def energyRows7_113 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 113)

/-- Stored row `114` of family `7`. -/
def energyRows7_114 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 114)

/-- Stored row `115` of family `7`. -/
def energyRows7_115 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 115)

/-- Stored row `116` of family `7`. -/
def energyRows7_116 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 116)

/-- Stored row `117` of family `7`. -/
def energyRows7_117 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 117)

/-- Stored row `118` of family `7`. -/
def energyRows7_118 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 118)

/-- Stored row `119` of family `7`. -/
def energyRows7_119 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 119)

/-- Stored row `120` of family `7`. -/
def energyRows7_120 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 120)

/-- Stored row `121` of family `7`. -/
def energyRows7_121 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 121)

/-- Stored row `122` of family `7`. -/
def energyRows7_122 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 122)

/-- Stored row `123` of family `7`. -/
def energyRows7_123 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 123)

/-- Stored row `124` of family `7`. -/
def energyRows7_124 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 124)

/-- Stored row `125` of family `7`. -/
def energyRows7_125 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 125)

/-- Stored row `126` of family `7`. -/
def energyRows7_126 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 126)

/-- Stored row `127` of family `7`. -/
def energyRows7_127 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 127)

/-- Stored row `128` of family `7`. -/
def energyRows7_128 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 128)

/-- Stored row `129` of family `7`. -/
def energyRows7_129 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 129)

/-- Stored row `130` of family `7`. -/
def energyRows7_130 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 130)

/-- Stored row `131` of family `7`. -/
def energyRows7_131 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 131)

/-- Stored row `132` of family `7`. -/
def energyRows7_132 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 132)

/-- Stored row `133` of family `7`. -/
def energyRows7_133 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 133)

/-- Stored row `134` of family `7`. -/
def energyRows7_134 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 134)

/-- Stored row `135` of family `7`. -/
def energyRows7_135 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 135)

/-- Stored row `136` of family `7`. -/
def energyRows7_136 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 136)

/-- Stored row `137` of family `7`. -/
def energyRows7_137 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 137)

/-- Stored row `138` of family `7`. -/
def energyRows7_138 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 138)

/-- Stored row `139` of family `7`. -/
def energyRows7_139 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 139)

/-- Stored row `140` of family `7`. -/
def energyRows7_140 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 140)

/-- Stored row `141` of family `7`. -/
def energyRows7_141 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 141)

/-- Stored row `142` of family `7`. -/
def energyRows7_142 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 142)

/-- Stored row `143` of family `7`. -/
def energyRows7_143 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 143)

/-- Stored row `144` of family `7`. -/
def energyRows7_144 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 144)

/-- Stored row `145` of family `7`. -/
def energyRows7_145 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 145)

/-- Stored row `146` of family `7`. -/
def energyRows7_146 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 146)

/-- Stored row `147` of family `7`. -/
def energyRows7_147 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 147)

/-- Stored row `148` of family `7`. -/
def energyRows7_148 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 148)

/-- Stored row `149` of family `7`. -/
def energyRows7_149 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 7 149)

/-- The stored row `l` of family `7`. -/
def energyRows7At (l : ℕ) : ℕ :=
  if l < 75 then
    if l < 37 then
      if l < 18 then
        if l < 9 then
          if l < 4 then
            if l < 2 then
              if l < 1 then
                energyRows7_0
              else
                energyRows7_1
            else
              if l < 3 then
                energyRows7_2
              else
                energyRows7_3
          else
            if l < 6 then
              if l < 5 then
                energyRows7_4
              else
                energyRows7_5
            else
              if l < 7 then
                energyRows7_6
              else
                if l < 8 then
                  energyRows7_7
                else
                  energyRows7_8
        else
          if l < 13 then
            if l < 11 then
              if l < 10 then
                energyRows7_9
              else
                energyRows7_10
            else
              if l < 12 then
                energyRows7_11
              else
                energyRows7_12
          else
            if l < 15 then
              if l < 14 then
                energyRows7_13
              else
                energyRows7_14
            else
              if l < 16 then
                energyRows7_15
              else
                if l < 17 then
                  energyRows7_16
                else
                  energyRows7_17
      else
        if l < 27 then
          if l < 22 then
            if l < 20 then
              if l < 19 then
                energyRows7_18
              else
                energyRows7_19
            else
              if l < 21 then
                energyRows7_20
              else
                energyRows7_21
          else
            if l < 24 then
              if l < 23 then
                energyRows7_22
              else
                energyRows7_23
            else
              if l < 25 then
                energyRows7_24
              else
                if l < 26 then
                  energyRows7_25
                else
                  energyRows7_26
        else
          if l < 32 then
            if l < 29 then
              if l < 28 then
                energyRows7_27
              else
                energyRows7_28
            else
              if l < 30 then
                energyRows7_29
              else
                if l < 31 then
                  energyRows7_30
                else
                  energyRows7_31
          else
            if l < 34 then
              if l < 33 then
                energyRows7_32
              else
                energyRows7_33
            else
              if l < 35 then
                energyRows7_34
              else
                if l < 36 then
                  energyRows7_35
                else
                  energyRows7_36
    else
      if l < 56 then
        if l < 46 then
          if l < 41 then
            if l < 39 then
              if l < 38 then
                energyRows7_37
              else
                energyRows7_38
            else
              if l < 40 then
                energyRows7_39
              else
                energyRows7_40
          else
            if l < 43 then
              if l < 42 then
                energyRows7_41
              else
                energyRows7_42
            else
              if l < 44 then
                energyRows7_43
              else
                if l < 45 then
                  energyRows7_44
                else
                  energyRows7_45
        else
          if l < 51 then
            if l < 48 then
              if l < 47 then
                energyRows7_46
              else
                energyRows7_47
            else
              if l < 49 then
                energyRows7_48
              else
                if l < 50 then
                  energyRows7_49
                else
                  energyRows7_50
          else
            if l < 53 then
              if l < 52 then
                energyRows7_51
              else
                energyRows7_52
            else
              if l < 54 then
                energyRows7_53
              else
                if l < 55 then
                  energyRows7_54
                else
                  energyRows7_55
      else
        if l < 65 then
          if l < 60 then
            if l < 58 then
              if l < 57 then
                energyRows7_56
              else
                energyRows7_57
            else
              if l < 59 then
                energyRows7_58
              else
                energyRows7_59
          else
            if l < 62 then
              if l < 61 then
                energyRows7_60
              else
                energyRows7_61
            else
              if l < 63 then
                energyRows7_62
              else
                if l < 64 then
                  energyRows7_63
                else
                  energyRows7_64
        else
          if l < 70 then
            if l < 67 then
              if l < 66 then
                energyRows7_65
              else
                energyRows7_66
            else
              if l < 68 then
                energyRows7_67
              else
                if l < 69 then
                  energyRows7_68
                else
                  energyRows7_69
          else
            if l < 72 then
              if l < 71 then
                energyRows7_70
              else
                energyRows7_71
            else
              if l < 73 then
                energyRows7_72
              else
                if l < 74 then
                  energyRows7_73
                else
                  energyRows7_74
  else
    if l < 112 then
      if l < 93 then
        if l < 84 then
          if l < 79 then
            if l < 77 then
              if l < 76 then
                energyRows7_75
              else
                energyRows7_76
            else
              if l < 78 then
                energyRows7_77
              else
                energyRows7_78
          else
            if l < 81 then
              if l < 80 then
                energyRows7_79
              else
                energyRows7_80
            else
              if l < 82 then
                energyRows7_81
              else
                if l < 83 then
                  energyRows7_82
                else
                  energyRows7_83
        else
          if l < 88 then
            if l < 86 then
              if l < 85 then
                energyRows7_84
              else
                energyRows7_85
            else
              if l < 87 then
                energyRows7_86
              else
                energyRows7_87
          else
            if l < 90 then
              if l < 89 then
                energyRows7_88
              else
                energyRows7_89
            else
              if l < 91 then
                energyRows7_90
              else
                if l < 92 then
                  energyRows7_91
                else
                  energyRows7_92
      else
        if l < 102 then
          if l < 97 then
            if l < 95 then
              if l < 94 then
                energyRows7_93
              else
                energyRows7_94
            else
              if l < 96 then
                energyRows7_95
              else
                energyRows7_96
          else
            if l < 99 then
              if l < 98 then
                energyRows7_97
              else
                energyRows7_98
            else
              if l < 100 then
                energyRows7_99
              else
                if l < 101 then
                  energyRows7_100
                else
                  energyRows7_101
        else
          if l < 107 then
            if l < 104 then
              if l < 103 then
                energyRows7_102
              else
                energyRows7_103
            else
              if l < 105 then
                energyRows7_104
              else
                if l < 106 then
                  energyRows7_105
                else
                  energyRows7_106
          else
            if l < 109 then
              if l < 108 then
                energyRows7_107
              else
                energyRows7_108
            else
              if l < 110 then
                energyRows7_109
              else
                if l < 111 then
                  energyRows7_110
                else
                  energyRows7_111
    else
      if l < 131 then
        if l < 121 then
          if l < 116 then
            if l < 114 then
              if l < 113 then
                energyRows7_112
              else
                energyRows7_113
            else
              if l < 115 then
                energyRows7_114
              else
                energyRows7_115
          else
            if l < 118 then
              if l < 117 then
                energyRows7_116
              else
                energyRows7_117
            else
              if l < 119 then
                energyRows7_118
              else
                if l < 120 then
                  energyRows7_119
                else
                  energyRows7_120
        else
          if l < 126 then
            if l < 123 then
              if l < 122 then
                energyRows7_121
              else
                energyRows7_122
            else
              if l < 124 then
                energyRows7_123
              else
                if l < 125 then
                  energyRows7_124
                else
                  energyRows7_125
          else
            if l < 128 then
              if l < 127 then
                energyRows7_126
              else
                energyRows7_127
            else
              if l < 129 then
                energyRows7_128
              else
                if l < 130 then
                  energyRows7_129
                else
                  energyRows7_130
      else
        if l < 140 then
          if l < 135 then
            if l < 133 then
              if l < 132 then
                energyRows7_131
              else
                energyRows7_132
            else
              if l < 134 then
                energyRows7_133
              else
                energyRows7_134
          else
            if l < 137 then
              if l < 136 then
                energyRows7_135
              else
                energyRows7_136
            else
              if l < 138 then
                energyRows7_137
              else
                if l < 139 then
                  energyRows7_138
                else
                  energyRows7_139
        else
          if l < 145 then
            if l < 142 then
              if l < 141 then
                energyRows7_140
              else
                energyRows7_141
            else
              if l < 143 then
                energyRows7_142
              else
                if l < 144 then
                  energyRows7_143
                else
                  energyRows7_144
          else
            if l < 147 then
              if l < 146 then
                energyRows7_145
              else
                energyRows7_146
            else
              if l < 148 then
                energyRows7_147
              else
                if l < 149 then
                  energyRows7_148
                else
                  energyRows7_149

end NavierStokes.Nonuniqueness.Determinant
