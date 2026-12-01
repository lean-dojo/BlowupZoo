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
# Stored angular rows of the energy kernel, family 4

The 150 packed rows `energyRowPack 496 150 64 4 l`, `l < 150`, of the family `4` (601
slots of 496 bits), computed during elaboration, and their lookup `energyRows4At` by a balanced
tree of comparisons. `Certificates.EnergyRows4` compares them with their definition. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `4`. -/
def energyRows4_0 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 0)

/-- Stored row `1` of family `4`. -/
def energyRows4_1 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 1)

/-- Stored row `2` of family `4`. -/
def energyRows4_2 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 2)

/-- Stored row `3` of family `4`. -/
def energyRows4_3 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 3)

/-- Stored row `4` of family `4`. -/
def energyRows4_4 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 4)

/-- Stored row `5` of family `4`. -/
def energyRows4_5 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 5)

/-- Stored row `6` of family `4`. -/
def energyRows4_6 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 6)

/-- Stored row `7` of family `4`. -/
def energyRows4_7 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 7)

/-- Stored row `8` of family `4`. -/
def energyRows4_8 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 8)

/-- Stored row `9` of family `4`. -/
def energyRows4_9 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 9)

/-- Stored row `10` of family `4`. -/
def energyRows4_10 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 10)

/-- Stored row `11` of family `4`. -/
def energyRows4_11 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 11)

/-- Stored row `12` of family `4`. -/
def energyRows4_12 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 12)

/-- Stored row `13` of family `4`. -/
def energyRows4_13 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 13)

/-- Stored row `14` of family `4`. -/
def energyRows4_14 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 14)

/-- Stored row `15` of family `4`. -/
def energyRows4_15 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 15)

/-- Stored row `16` of family `4`. -/
def energyRows4_16 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 16)

/-- Stored row `17` of family `4`. -/
def energyRows4_17 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 17)

/-- Stored row `18` of family `4`. -/
def energyRows4_18 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 18)

/-- Stored row `19` of family `4`. -/
def energyRows4_19 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 19)

/-- Stored row `20` of family `4`. -/
def energyRows4_20 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 20)

/-- Stored row `21` of family `4`. -/
def energyRows4_21 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 21)

/-- Stored row `22` of family `4`. -/
def energyRows4_22 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 22)

/-- Stored row `23` of family `4`. -/
def energyRows4_23 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 23)

/-- Stored row `24` of family `4`. -/
def energyRows4_24 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 24)

/-- Stored row `25` of family `4`. -/
def energyRows4_25 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 25)

/-- Stored row `26` of family `4`. -/
def energyRows4_26 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 26)

/-- Stored row `27` of family `4`. -/
def energyRows4_27 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 27)

/-- Stored row `28` of family `4`. -/
def energyRows4_28 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 28)

/-- Stored row `29` of family `4`. -/
def energyRows4_29 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 29)

/-- Stored row `30` of family `4`. -/
def energyRows4_30 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 30)

/-- Stored row `31` of family `4`. -/
def energyRows4_31 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 31)

/-- Stored row `32` of family `4`. -/
def energyRows4_32 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 32)

/-- Stored row `33` of family `4`. -/
def energyRows4_33 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 33)

/-- Stored row `34` of family `4`. -/
def energyRows4_34 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 34)

/-- Stored row `35` of family `4`. -/
def energyRows4_35 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 35)

/-- Stored row `36` of family `4`. -/
def energyRows4_36 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 36)

/-- Stored row `37` of family `4`. -/
def energyRows4_37 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 37)

/-- Stored row `38` of family `4`. -/
def energyRows4_38 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 38)

/-- Stored row `39` of family `4`. -/
def energyRows4_39 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 39)

/-- Stored row `40` of family `4`. -/
def energyRows4_40 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 40)

/-- Stored row `41` of family `4`. -/
def energyRows4_41 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 41)

/-- Stored row `42` of family `4`. -/
def energyRows4_42 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 42)

/-- Stored row `43` of family `4`. -/
def energyRows4_43 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 43)

/-- Stored row `44` of family `4`. -/
def energyRows4_44 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 44)

/-- Stored row `45` of family `4`. -/
def energyRows4_45 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 45)

/-- Stored row `46` of family `4`. -/
def energyRows4_46 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 46)

/-- Stored row `47` of family `4`. -/
def energyRows4_47 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 47)

/-- Stored row `48` of family `4`. -/
def energyRows4_48 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 48)

/-- Stored row `49` of family `4`. -/
def energyRows4_49 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 49)

/-- Stored row `50` of family `4`. -/
def energyRows4_50 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 50)

/-- Stored row `51` of family `4`. -/
def energyRows4_51 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 51)

/-- Stored row `52` of family `4`. -/
def energyRows4_52 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 52)

/-- Stored row `53` of family `4`. -/
def energyRows4_53 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 53)

/-- Stored row `54` of family `4`. -/
def energyRows4_54 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 54)

/-- Stored row `55` of family `4`. -/
def energyRows4_55 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 55)

/-- Stored row `56` of family `4`. -/
def energyRows4_56 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 56)

/-- Stored row `57` of family `4`. -/
def energyRows4_57 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 57)

/-- Stored row `58` of family `4`. -/
def energyRows4_58 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 58)

/-- Stored row `59` of family `4`. -/
def energyRows4_59 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 59)

/-- Stored row `60` of family `4`. -/
def energyRows4_60 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 60)

/-- Stored row `61` of family `4`. -/
def energyRows4_61 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 61)

/-- Stored row `62` of family `4`. -/
def energyRows4_62 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 62)

/-- Stored row `63` of family `4`. -/
def energyRows4_63 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 63)

/-- Stored row `64` of family `4`. -/
def energyRows4_64 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 64)

/-- Stored row `65` of family `4`. -/
def energyRows4_65 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 65)

/-- Stored row `66` of family `4`. -/
def energyRows4_66 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 66)

/-- Stored row `67` of family `4`. -/
def energyRows4_67 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 67)

/-- Stored row `68` of family `4`. -/
def energyRows4_68 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 68)

/-- Stored row `69` of family `4`. -/
def energyRows4_69 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 69)

/-- Stored row `70` of family `4`. -/
def energyRows4_70 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 70)

/-- Stored row `71` of family `4`. -/
def energyRows4_71 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 71)

/-- Stored row `72` of family `4`. -/
def energyRows4_72 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 72)

/-- Stored row `73` of family `4`. -/
def energyRows4_73 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 73)

/-- Stored row `74` of family `4`. -/
def energyRows4_74 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 74)

/-- Stored row `75` of family `4`. -/
def energyRows4_75 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 75)

/-- Stored row `76` of family `4`. -/
def energyRows4_76 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 76)

/-- Stored row `77` of family `4`. -/
def energyRows4_77 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 77)

/-- Stored row `78` of family `4`. -/
def energyRows4_78 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 78)

/-- Stored row `79` of family `4`. -/
def energyRows4_79 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 79)

/-- Stored row `80` of family `4`. -/
def energyRows4_80 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 80)

/-- Stored row `81` of family `4`. -/
def energyRows4_81 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 81)

/-- Stored row `82` of family `4`. -/
def energyRows4_82 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 82)

/-- Stored row `83` of family `4`. -/
def energyRows4_83 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 83)

/-- Stored row `84` of family `4`. -/
def energyRows4_84 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 84)

/-- Stored row `85` of family `4`. -/
def energyRows4_85 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 85)

/-- Stored row `86` of family `4`. -/
def energyRows4_86 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 86)

/-- Stored row `87` of family `4`. -/
def energyRows4_87 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 87)

/-- Stored row `88` of family `4`. -/
def energyRows4_88 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 88)

/-- Stored row `89` of family `4`. -/
def energyRows4_89 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 89)

/-- Stored row `90` of family `4`. -/
def energyRows4_90 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 90)

/-- Stored row `91` of family `4`. -/
def energyRows4_91 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 91)

/-- Stored row `92` of family `4`. -/
def energyRows4_92 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 92)

/-- Stored row `93` of family `4`. -/
def energyRows4_93 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 93)

/-- Stored row `94` of family `4`. -/
def energyRows4_94 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 94)

/-- Stored row `95` of family `4`. -/
def energyRows4_95 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 95)

/-- Stored row `96` of family `4`. -/
def energyRows4_96 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 96)

/-- Stored row `97` of family `4`. -/
def energyRows4_97 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 97)

/-- Stored row `98` of family `4`. -/
def energyRows4_98 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 98)

/-- Stored row `99` of family `4`. -/
def energyRows4_99 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 99)

/-- Stored row `100` of family `4`. -/
def energyRows4_100 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 100)

/-- Stored row `101` of family `4`. -/
def energyRows4_101 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 101)

/-- Stored row `102` of family `4`. -/
def energyRows4_102 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 102)

/-- Stored row `103` of family `4`. -/
def energyRows4_103 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 103)

/-- Stored row `104` of family `4`. -/
def energyRows4_104 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 104)

/-- Stored row `105` of family `4`. -/
def energyRows4_105 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 105)

/-- Stored row `106` of family `4`. -/
def energyRows4_106 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 106)

/-- Stored row `107` of family `4`. -/
def energyRows4_107 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 107)

/-- Stored row `108` of family `4`. -/
def energyRows4_108 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 108)

/-- Stored row `109` of family `4`. -/
def energyRows4_109 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 109)

/-- Stored row `110` of family `4`. -/
def energyRows4_110 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 110)

/-- Stored row `111` of family `4`. -/
def energyRows4_111 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 111)

/-- Stored row `112` of family `4`. -/
def energyRows4_112 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 112)

/-- Stored row `113` of family `4`. -/
def energyRows4_113 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 113)

/-- Stored row `114` of family `4`. -/
def energyRows4_114 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 114)

/-- Stored row `115` of family `4`. -/
def energyRows4_115 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 115)

/-- Stored row `116` of family `4`. -/
def energyRows4_116 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 116)

/-- Stored row `117` of family `4`. -/
def energyRows4_117 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 117)

/-- Stored row `118` of family `4`. -/
def energyRows4_118 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 118)

/-- Stored row `119` of family `4`. -/
def energyRows4_119 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 119)

/-- Stored row `120` of family `4`. -/
def energyRows4_120 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 120)

/-- Stored row `121` of family `4`. -/
def energyRows4_121 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 121)

/-- Stored row `122` of family `4`. -/
def energyRows4_122 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 122)

/-- Stored row `123` of family `4`. -/
def energyRows4_123 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 123)

/-- Stored row `124` of family `4`. -/
def energyRows4_124 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 124)

/-- Stored row `125` of family `4`. -/
def energyRows4_125 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 125)

/-- Stored row `126` of family `4`. -/
def energyRows4_126 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 126)

/-- Stored row `127` of family `4`. -/
def energyRows4_127 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 127)

/-- Stored row `128` of family `4`. -/
def energyRows4_128 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 128)

/-- Stored row `129` of family `4`. -/
def energyRows4_129 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 129)

/-- Stored row `130` of family `4`. -/
def energyRows4_130 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 130)

/-- Stored row `131` of family `4`. -/
def energyRows4_131 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 131)

/-- Stored row `132` of family `4`. -/
def energyRows4_132 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 132)

/-- Stored row `133` of family `4`. -/
def energyRows4_133 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 133)

/-- Stored row `134` of family `4`. -/
def energyRows4_134 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 134)

/-- Stored row `135` of family `4`. -/
def energyRows4_135 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 135)

/-- Stored row `136` of family `4`. -/
def energyRows4_136 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 136)

/-- Stored row `137` of family `4`. -/
def energyRows4_137 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 137)

/-- Stored row `138` of family `4`. -/
def energyRows4_138 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 138)

/-- Stored row `139` of family `4`. -/
def energyRows4_139 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 139)

/-- Stored row `140` of family `4`. -/
def energyRows4_140 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 140)

/-- Stored row `141` of family `4`. -/
def energyRows4_141 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 141)

/-- Stored row `142` of family `4`. -/
def energyRows4_142 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 142)

/-- Stored row `143` of family `4`. -/
def energyRows4_143 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 143)

/-- Stored row `144` of family `4`. -/
def energyRows4_144 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 144)

/-- Stored row `145` of family `4`. -/
def energyRows4_145 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 145)

/-- Stored row `146` of family `4`. -/
def energyRows4_146 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 146)

/-- Stored row `147` of family `4`. -/
def energyRows4_147 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 147)

/-- Stored row `148` of family `4`. -/
def energyRows4_148 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 148)

/-- Stored row `149` of family `4`. -/
def energyRows4_149 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 4 149)

/-- The stored row `l` of family `4`. -/
def energyRows4At (l : ℕ) : ℕ :=
  if l < 75 then
    if l < 37 then
      if l < 18 then
        if l < 9 then
          if l < 4 then
            if l < 2 then
              if l < 1 then
                energyRows4_0
              else
                energyRows4_1
            else
              if l < 3 then
                energyRows4_2
              else
                energyRows4_3
          else
            if l < 6 then
              if l < 5 then
                energyRows4_4
              else
                energyRows4_5
            else
              if l < 7 then
                energyRows4_6
              else
                if l < 8 then
                  energyRows4_7
                else
                  energyRows4_8
        else
          if l < 13 then
            if l < 11 then
              if l < 10 then
                energyRows4_9
              else
                energyRows4_10
            else
              if l < 12 then
                energyRows4_11
              else
                energyRows4_12
          else
            if l < 15 then
              if l < 14 then
                energyRows4_13
              else
                energyRows4_14
            else
              if l < 16 then
                energyRows4_15
              else
                if l < 17 then
                  energyRows4_16
                else
                  energyRows4_17
      else
        if l < 27 then
          if l < 22 then
            if l < 20 then
              if l < 19 then
                energyRows4_18
              else
                energyRows4_19
            else
              if l < 21 then
                energyRows4_20
              else
                energyRows4_21
          else
            if l < 24 then
              if l < 23 then
                energyRows4_22
              else
                energyRows4_23
            else
              if l < 25 then
                energyRows4_24
              else
                if l < 26 then
                  energyRows4_25
                else
                  energyRows4_26
        else
          if l < 32 then
            if l < 29 then
              if l < 28 then
                energyRows4_27
              else
                energyRows4_28
            else
              if l < 30 then
                energyRows4_29
              else
                if l < 31 then
                  energyRows4_30
                else
                  energyRows4_31
          else
            if l < 34 then
              if l < 33 then
                energyRows4_32
              else
                energyRows4_33
            else
              if l < 35 then
                energyRows4_34
              else
                if l < 36 then
                  energyRows4_35
                else
                  energyRows4_36
    else
      if l < 56 then
        if l < 46 then
          if l < 41 then
            if l < 39 then
              if l < 38 then
                energyRows4_37
              else
                energyRows4_38
            else
              if l < 40 then
                energyRows4_39
              else
                energyRows4_40
          else
            if l < 43 then
              if l < 42 then
                energyRows4_41
              else
                energyRows4_42
            else
              if l < 44 then
                energyRows4_43
              else
                if l < 45 then
                  energyRows4_44
                else
                  energyRows4_45
        else
          if l < 51 then
            if l < 48 then
              if l < 47 then
                energyRows4_46
              else
                energyRows4_47
            else
              if l < 49 then
                energyRows4_48
              else
                if l < 50 then
                  energyRows4_49
                else
                  energyRows4_50
          else
            if l < 53 then
              if l < 52 then
                energyRows4_51
              else
                energyRows4_52
            else
              if l < 54 then
                energyRows4_53
              else
                if l < 55 then
                  energyRows4_54
                else
                  energyRows4_55
      else
        if l < 65 then
          if l < 60 then
            if l < 58 then
              if l < 57 then
                energyRows4_56
              else
                energyRows4_57
            else
              if l < 59 then
                energyRows4_58
              else
                energyRows4_59
          else
            if l < 62 then
              if l < 61 then
                energyRows4_60
              else
                energyRows4_61
            else
              if l < 63 then
                energyRows4_62
              else
                if l < 64 then
                  energyRows4_63
                else
                  energyRows4_64
        else
          if l < 70 then
            if l < 67 then
              if l < 66 then
                energyRows4_65
              else
                energyRows4_66
            else
              if l < 68 then
                energyRows4_67
              else
                if l < 69 then
                  energyRows4_68
                else
                  energyRows4_69
          else
            if l < 72 then
              if l < 71 then
                energyRows4_70
              else
                energyRows4_71
            else
              if l < 73 then
                energyRows4_72
              else
                if l < 74 then
                  energyRows4_73
                else
                  energyRows4_74
  else
    if l < 112 then
      if l < 93 then
        if l < 84 then
          if l < 79 then
            if l < 77 then
              if l < 76 then
                energyRows4_75
              else
                energyRows4_76
            else
              if l < 78 then
                energyRows4_77
              else
                energyRows4_78
          else
            if l < 81 then
              if l < 80 then
                energyRows4_79
              else
                energyRows4_80
            else
              if l < 82 then
                energyRows4_81
              else
                if l < 83 then
                  energyRows4_82
                else
                  energyRows4_83
        else
          if l < 88 then
            if l < 86 then
              if l < 85 then
                energyRows4_84
              else
                energyRows4_85
            else
              if l < 87 then
                energyRows4_86
              else
                energyRows4_87
          else
            if l < 90 then
              if l < 89 then
                energyRows4_88
              else
                energyRows4_89
            else
              if l < 91 then
                energyRows4_90
              else
                if l < 92 then
                  energyRows4_91
                else
                  energyRows4_92
      else
        if l < 102 then
          if l < 97 then
            if l < 95 then
              if l < 94 then
                energyRows4_93
              else
                energyRows4_94
            else
              if l < 96 then
                energyRows4_95
              else
                energyRows4_96
          else
            if l < 99 then
              if l < 98 then
                energyRows4_97
              else
                energyRows4_98
            else
              if l < 100 then
                energyRows4_99
              else
                if l < 101 then
                  energyRows4_100
                else
                  energyRows4_101
        else
          if l < 107 then
            if l < 104 then
              if l < 103 then
                energyRows4_102
              else
                energyRows4_103
            else
              if l < 105 then
                energyRows4_104
              else
                if l < 106 then
                  energyRows4_105
                else
                  energyRows4_106
          else
            if l < 109 then
              if l < 108 then
                energyRows4_107
              else
                energyRows4_108
            else
              if l < 110 then
                energyRows4_109
              else
                if l < 111 then
                  energyRows4_110
                else
                  energyRows4_111
    else
      if l < 131 then
        if l < 121 then
          if l < 116 then
            if l < 114 then
              if l < 113 then
                energyRows4_112
              else
                energyRows4_113
            else
              if l < 115 then
                energyRows4_114
              else
                energyRows4_115
          else
            if l < 118 then
              if l < 117 then
                energyRows4_116
              else
                energyRows4_117
            else
              if l < 119 then
                energyRows4_118
              else
                if l < 120 then
                  energyRows4_119
                else
                  energyRows4_120
        else
          if l < 126 then
            if l < 123 then
              if l < 122 then
                energyRows4_121
              else
                energyRows4_122
            else
              if l < 124 then
                energyRows4_123
              else
                if l < 125 then
                  energyRows4_124
                else
                  energyRows4_125
          else
            if l < 128 then
              if l < 127 then
                energyRows4_126
              else
                energyRows4_127
            else
              if l < 129 then
                energyRows4_128
              else
                if l < 130 then
                  energyRows4_129
                else
                  energyRows4_130
      else
        if l < 140 then
          if l < 135 then
            if l < 133 then
              if l < 132 then
                energyRows4_131
              else
                energyRows4_132
            else
              if l < 134 then
                energyRows4_133
              else
                energyRows4_134
          else
            if l < 137 then
              if l < 136 then
                energyRows4_135
              else
                energyRows4_136
            else
              if l < 138 then
                energyRows4_137
              else
                if l < 139 then
                  energyRows4_138
                else
                  energyRows4_139
        else
          if l < 145 then
            if l < 142 then
              if l < 141 then
                energyRows4_140
              else
                energyRows4_141
            else
              if l < 143 then
                energyRows4_142
              else
                if l < 144 then
                  energyRows4_143
                else
                  energyRows4_144
          else
            if l < 147 then
              if l < 146 then
                energyRows4_145
              else
                energyRows4_146
            else
              if l < 148 then
                energyRows4_147
              else
                if l < 149 then
                  energyRows4_148
                else
                  energyRows4_149

end NavierStokes.Nonuniqueness.Determinant
