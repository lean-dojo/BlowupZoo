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
# Stored angular rows of the energy kernel, family 3

The 150 packed rows `energyRowPack 496 150 64 3 l`, `l < 150`, of the family `3` (601
slots of 496 bits), computed during elaboration, and their lookup `energyRows3At` by a balanced
tree of comparisons. `Certificates.EnergyRows3` compares them with their definition. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `3`. -/
def energyRows3_0 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 0)

/-- Stored row `1` of family `3`. -/
def energyRows3_1 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 1)

/-- Stored row `2` of family `3`. -/
def energyRows3_2 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 2)

/-- Stored row `3` of family `3`. -/
def energyRows3_3 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 3)

/-- Stored row `4` of family `3`. -/
def energyRows3_4 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 4)

/-- Stored row `5` of family `3`. -/
def energyRows3_5 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 5)

/-- Stored row `6` of family `3`. -/
def energyRows3_6 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 6)

/-- Stored row `7` of family `3`. -/
def energyRows3_7 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 7)

/-- Stored row `8` of family `3`. -/
def energyRows3_8 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 8)

/-- Stored row `9` of family `3`. -/
def energyRows3_9 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 9)

/-- Stored row `10` of family `3`. -/
def energyRows3_10 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 10)

/-- Stored row `11` of family `3`. -/
def energyRows3_11 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 11)

/-- Stored row `12` of family `3`. -/
def energyRows3_12 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 12)

/-- Stored row `13` of family `3`. -/
def energyRows3_13 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 13)

/-- Stored row `14` of family `3`. -/
def energyRows3_14 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 14)

/-- Stored row `15` of family `3`. -/
def energyRows3_15 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 15)

/-- Stored row `16` of family `3`. -/
def energyRows3_16 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 16)

/-- Stored row `17` of family `3`. -/
def energyRows3_17 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 17)

/-- Stored row `18` of family `3`. -/
def energyRows3_18 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 18)

/-- Stored row `19` of family `3`. -/
def energyRows3_19 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 19)

/-- Stored row `20` of family `3`. -/
def energyRows3_20 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 20)

/-- Stored row `21` of family `3`. -/
def energyRows3_21 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 21)

/-- Stored row `22` of family `3`. -/
def energyRows3_22 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 22)

/-- Stored row `23` of family `3`. -/
def energyRows3_23 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 23)

/-- Stored row `24` of family `3`. -/
def energyRows3_24 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 24)

/-- Stored row `25` of family `3`. -/
def energyRows3_25 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 25)

/-- Stored row `26` of family `3`. -/
def energyRows3_26 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 26)

/-- Stored row `27` of family `3`. -/
def energyRows3_27 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 27)

/-- Stored row `28` of family `3`. -/
def energyRows3_28 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 28)

/-- Stored row `29` of family `3`. -/
def energyRows3_29 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 29)

/-- Stored row `30` of family `3`. -/
def energyRows3_30 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 30)

/-- Stored row `31` of family `3`. -/
def energyRows3_31 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 31)

/-- Stored row `32` of family `3`. -/
def energyRows3_32 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 32)

/-- Stored row `33` of family `3`. -/
def energyRows3_33 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 33)

/-- Stored row `34` of family `3`. -/
def energyRows3_34 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 34)

/-- Stored row `35` of family `3`. -/
def energyRows3_35 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 35)

/-- Stored row `36` of family `3`. -/
def energyRows3_36 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 36)

/-- Stored row `37` of family `3`. -/
def energyRows3_37 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 37)

/-- Stored row `38` of family `3`. -/
def energyRows3_38 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 38)

/-- Stored row `39` of family `3`. -/
def energyRows3_39 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 39)

/-- Stored row `40` of family `3`. -/
def energyRows3_40 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 40)

/-- Stored row `41` of family `3`. -/
def energyRows3_41 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 41)

/-- Stored row `42` of family `3`. -/
def energyRows3_42 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 42)

/-- Stored row `43` of family `3`. -/
def energyRows3_43 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 43)

/-- Stored row `44` of family `3`. -/
def energyRows3_44 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 44)

/-- Stored row `45` of family `3`. -/
def energyRows3_45 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 45)

/-- Stored row `46` of family `3`. -/
def energyRows3_46 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 46)

/-- Stored row `47` of family `3`. -/
def energyRows3_47 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 47)

/-- Stored row `48` of family `3`. -/
def energyRows3_48 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 48)

/-- Stored row `49` of family `3`. -/
def energyRows3_49 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 49)

/-- Stored row `50` of family `3`. -/
def energyRows3_50 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 50)

/-- Stored row `51` of family `3`. -/
def energyRows3_51 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 51)

/-- Stored row `52` of family `3`. -/
def energyRows3_52 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 52)

/-- Stored row `53` of family `3`. -/
def energyRows3_53 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 53)

/-- Stored row `54` of family `3`. -/
def energyRows3_54 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 54)

/-- Stored row `55` of family `3`. -/
def energyRows3_55 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 55)

/-- Stored row `56` of family `3`. -/
def energyRows3_56 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 56)

/-- Stored row `57` of family `3`. -/
def energyRows3_57 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 57)

/-- Stored row `58` of family `3`. -/
def energyRows3_58 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 58)

/-- Stored row `59` of family `3`. -/
def energyRows3_59 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 59)

/-- Stored row `60` of family `3`. -/
def energyRows3_60 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 60)

/-- Stored row `61` of family `3`. -/
def energyRows3_61 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 61)

/-- Stored row `62` of family `3`. -/
def energyRows3_62 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 62)

/-- Stored row `63` of family `3`. -/
def energyRows3_63 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 63)

/-- Stored row `64` of family `3`. -/
def energyRows3_64 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 64)

/-- Stored row `65` of family `3`. -/
def energyRows3_65 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 65)

/-- Stored row `66` of family `3`. -/
def energyRows3_66 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 66)

/-- Stored row `67` of family `3`. -/
def energyRows3_67 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 67)

/-- Stored row `68` of family `3`. -/
def energyRows3_68 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 68)

/-- Stored row `69` of family `3`. -/
def energyRows3_69 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 69)

/-- Stored row `70` of family `3`. -/
def energyRows3_70 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 70)

/-- Stored row `71` of family `3`. -/
def energyRows3_71 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 71)

/-- Stored row `72` of family `3`. -/
def energyRows3_72 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 72)

/-- Stored row `73` of family `3`. -/
def energyRows3_73 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 73)

/-- Stored row `74` of family `3`. -/
def energyRows3_74 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 74)

/-- Stored row `75` of family `3`. -/
def energyRows3_75 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 75)

/-- Stored row `76` of family `3`. -/
def energyRows3_76 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 76)

/-- Stored row `77` of family `3`. -/
def energyRows3_77 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 77)

/-- Stored row `78` of family `3`. -/
def energyRows3_78 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 78)

/-- Stored row `79` of family `3`. -/
def energyRows3_79 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 79)

/-- Stored row `80` of family `3`. -/
def energyRows3_80 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 80)

/-- Stored row `81` of family `3`. -/
def energyRows3_81 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 81)

/-- Stored row `82` of family `3`. -/
def energyRows3_82 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 82)

/-- Stored row `83` of family `3`. -/
def energyRows3_83 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 83)

/-- Stored row `84` of family `3`. -/
def energyRows3_84 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 84)

/-- Stored row `85` of family `3`. -/
def energyRows3_85 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 85)

/-- Stored row `86` of family `3`. -/
def energyRows3_86 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 86)

/-- Stored row `87` of family `3`. -/
def energyRows3_87 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 87)

/-- Stored row `88` of family `3`. -/
def energyRows3_88 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 88)

/-- Stored row `89` of family `3`. -/
def energyRows3_89 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 89)

/-- Stored row `90` of family `3`. -/
def energyRows3_90 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 90)

/-- Stored row `91` of family `3`. -/
def energyRows3_91 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 91)

/-- Stored row `92` of family `3`. -/
def energyRows3_92 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 92)

/-- Stored row `93` of family `3`. -/
def energyRows3_93 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 93)

/-- Stored row `94` of family `3`. -/
def energyRows3_94 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 94)

/-- Stored row `95` of family `3`. -/
def energyRows3_95 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 95)

/-- Stored row `96` of family `3`. -/
def energyRows3_96 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 96)

/-- Stored row `97` of family `3`. -/
def energyRows3_97 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 97)

/-- Stored row `98` of family `3`. -/
def energyRows3_98 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 98)

/-- Stored row `99` of family `3`. -/
def energyRows3_99 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 99)

/-- Stored row `100` of family `3`. -/
def energyRows3_100 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 100)

/-- Stored row `101` of family `3`. -/
def energyRows3_101 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 101)

/-- Stored row `102` of family `3`. -/
def energyRows3_102 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 102)

/-- Stored row `103` of family `3`. -/
def energyRows3_103 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 103)

/-- Stored row `104` of family `3`. -/
def energyRows3_104 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 104)

/-- Stored row `105` of family `3`. -/
def energyRows3_105 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 105)

/-- Stored row `106` of family `3`. -/
def energyRows3_106 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 106)

/-- Stored row `107` of family `3`. -/
def energyRows3_107 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 107)

/-- Stored row `108` of family `3`. -/
def energyRows3_108 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 108)

/-- Stored row `109` of family `3`. -/
def energyRows3_109 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 109)

/-- Stored row `110` of family `3`. -/
def energyRows3_110 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 110)

/-- Stored row `111` of family `3`. -/
def energyRows3_111 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 111)

/-- Stored row `112` of family `3`. -/
def energyRows3_112 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 112)

/-- Stored row `113` of family `3`. -/
def energyRows3_113 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 113)

/-- Stored row `114` of family `3`. -/
def energyRows3_114 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 114)

/-- Stored row `115` of family `3`. -/
def energyRows3_115 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 115)

/-- Stored row `116` of family `3`. -/
def energyRows3_116 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 116)

/-- Stored row `117` of family `3`. -/
def energyRows3_117 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 117)

/-- Stored row `118` of family `3`. -/
def energyRows3_118 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 118)

/-- Stored row `119` of family `3`. -/
def energyRows3_119 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 119)

/-- Stored row `120` of family `3`. -/
def energyRows3_120 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 120)

/-- Stored row `121` of family `3`. -/
def energyRows3_121 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 121)

/-- Stored row `122` of family `3`. -/
def energyRows3_122 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 122)

/-- Stored row `123` of family `3`. -/
def energyRows3_123 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 123)

/-- Stored row `124` of family `3`. -/
def energyRows3_124 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 124)

/-- Stored row `125` of family `3`. -/
def energyRows3_125 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 125)

/-- Stored row `126` of family `3`. -/
def energyRows3_126 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 126)

/-- Stored row `127` of family `3`. -/
def energyRows3_127 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 127)

/-- Stored row `128` of family `3`. -/
def energyRows3_128 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 128)

/-- Stored row `129` of family `3`. -/
def energyRows3_129 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 129)

/-- Stored row `130` of family `3`. -/
def energyRows3_130 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 130)

/-- Stored row `131` of family `3`. -/
def energyRows3_131 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 131)

/-- Stored row `132` of family `3`. -/
def energyRows3_132 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 132)

/-- Stored row `133` of family `3`. -/
def energyRows3_133 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 133)

/-- Stored row `134` of family `3`. -/
def energyRows3_134 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 134)

/-- Stored row `135` of family `3`. -/
def energyRows3_135 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 135)

/-- Stored row `136` of family `3`. -/
def energyRows3_136 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 136)

/-- Stored row `137` of family `3`. -/
def energyRows3_137 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 137)

/-- Stored row `138` of family `3`. -/
def energyRows3_138 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 138)

/-- Stored row `139` of family `3`. -/
def energyRows3_139 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 139)

/-- Stored row `140` of family `3`. -/
def energyRows3_140 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 140)

/-- Stored row `141` of family `3`. -/
def energyRows3_141 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 141)

/-- Stored row `142` of family `3`. -/
def energyRows3_142 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 142)

/-- Stored row `143` of family `3`. -/
def energyRows3_143 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 143)

/-- Stored row `144` of family `3`. -/
def energyRows3_144 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 144)

/-- Stored row `145` of family `3`. -/
def energyRows3_145 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 145)

/-- Stored row `146` of family `3`. -/
def energyRows3_146 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 146)

/-- Stored row `147` of family `3`. -/
def energyRows3_147 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 147)

/-- Stored row `148` of family `3`. -/
def energyRows3_148 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 148)

/-- Stored row `149` of family `3`. -/
def energyRows3_149 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 3 149)

/-- The stored row `l` of family `3`. -/
def energyRows3At (l : ℕ) : ℕ :=
  if l < 75 then
    if l < 37 then
      if l < 18 then
        if l < 9 then
          if l < 4 then
            if l < 2 then
              if l < 1 then
                energyRows3_0
              else
                energyRows3_1
            else
              if l < 3 then
                energyRows3_2
              else
                energyRows3_3
          else
            if l < 6 then
              if l < 5 then
                energyRows3_4
              else
                energyRows3_5
            else
              if l < 7 then
                energyRows3_6
              else
                if l < 8 then
                  energyRows3_7
                else
                  energyRows3_8
        else
          if l < 13 then
            if l < 11 then
              if l < 10 then
                energyRows3_9
              else
                energyRows3_10
            else
              if l < 12 then
                energyRows3_11
              else
                energyRows3_12
          else
            if l < 15 then
              if l < 14 then
                energyRows3_13
              else
                energyRows3_14
            else
              if l < 16 then
                energyRows3_15
              else
                if l < 17 then
                  energyRows3_16
                else
                  energyRows3_17
      else
        if l < 27 then
          if l < 22 then
            if l < 20 then
              if l < 19 then
                energyRows3_18
              else
                energyRows3_19
            else
              if l < 21 then
                energyRows3_20
              else
                energyRows3_21
          else
            if l < 24 then
              if l < 23 then
                energyRows3_22
              else
                energyRows3_23
            else
              if l < 25 then
                energyRows3_24
              else
                if l < 26 then
                  energyRows3_25
                else
                  energyRows3_26
        else
          if l < 32 then
            if l < 29 then
              if l < 28 then
                energyRows3_27
              else
                energyRows3_28
            else
              if l < 30 then
                energyRows3_29
              else
                if l < 31 then
                  energyRows3_30
                else
                  energyRows3_31
          else
            if l < 34 then
              if l < 33 then
                energyRows3_32
              else
                energyRows3_33
            else
              if l < 35 then
                energyRows3_34
              else
                if l < 36 then
                  energyRows3_35
                else
                  energyRows3_36
    else
      if l < 56 then
        if l < 46 then
          if l < 41 then
            if l < 39 then
              if l < 38 then
                energyRows3_37
              else
                energyRows3_38
            else
              if l < 40 then
                energyRows3_39
              else
                energyRows3_40
          else
            if l < 43 then
              if l < 42 then
                energyRows3_41
              else
                energyRows3_42
            else
              if l < 44 then
                energyRows3_43
              else
                if l < 45 then
                  energyRows3_44
                else
                  energyRows3_45
        else
          if l < 51 then
            if l < 48 then
              if l < 47 then
                energyRows3_46
              else
                energyRows3_47
            else
              if l < 49 then
                energyRows3_48
              else
                if l < 50 then
                  energyRows3_49
                else
                  energyRows3_50
          else
            if l < 53 then
              if l < 52 then
                energyRows3_51
              else
                energyRows3_52
            else
              if l < 54 then
                energyRows3_53
              else
                if l < 55 then
                  energyRows3_54
                else
                  energyRows3_55
      else
        if l < 65 then
          if l < 60 then
            if l < 58 then
              if l < 57 then
                energyRows3_56
              else
                energyRows3_57
            else
              if l < 59 then
                energyRows3_58
              else
                energyRows3_59
          else
            if l < 62 then
              if l < 61 then
                energyRows3_60
              else
                energyRows3_61
            else
              if l < 63 then
                energyRows3_62
              else
                if l < 64 then
                  energyRows3_63
                else
                  energyRows3_64
        else
          if l < 70 then
            if l < 67 then
              if l < 66 then
                energyRows3_65
              else
                energyRows3_66
            else
              if l < 68 then
                energyRows3_67
              else
                if l < 69 then
                  energyRows3_68
                else
                  energyRows3_69
          else
            if l < 72 then
              if l < 71 then
                energyRows3_70
              else
                energyRows3_71
            else
              if l < 73 then
                energyRows3_72
              else
                if l < 74 then
                  energyRows3_73
                else
                  energyRows3_74
  else
    if l < 112 then
      if l < 93 then
        if l < 84 then
          if l < 79 then
            if l < 77 then
              if l < 76 then
                energyRows3_75
              else
                energyRows3_76
            else
              if l < 78 then
                energyRows3_77
              else
                energyRows3_78
          else
            if l < 81 then
              if l < 80 then
                energyRows3_79
              else
                energyRows3_80
            else
              if l < 82 then
                energyRows3_81
              else
                if l < 83 then
                  energyRows3_82
                else
                  energyRows3_83
        else
          if l < 88 then
            if l < 86 then
              if l < 85 then
                energyRows3_84
              else
                energyRows3_85
            else
              if l < 87 then
                energyRows3_86
              else
                energyRows3_87
          else
            if l < 90 then
              if l < 89 then
                energyRows3_88
              else
                energyRows3_89
            else
              if l < 91 then
                energyRows3_90
              else
                if l < 92 then
                  energyRows3_91
                else
                  energyRows3_92
      else
        if l < 102 then
          if l < 97 then
            if l < 95 then
              if l < 94 then
                energyRows3_93
              else
                energyRows3_94
            else
              if l < 96 then
                energyRows3_95
              else
                energyRows3_96
          else
            if l < 99 then
              if l < 98 then
                energyRows3_97
              else
                energyRows3_98
            else
              if l < 100 then
                energyRows3_99
              else
                if l < 101 then
                  energyRows3_100
                else
                  energyRows3_101
        else
          if l < 107 then
            if l < 104 then
              if l < 103 then
                energyRows3_102
              else
                energyRows3_103
            else
              if l < 105 then
                energyRows3_104
              else
                if l < 106 then
                  energyRows3_105
                else
                  energyRows3_106
          else
            if l < 109 then
              if l < 108 then
                energyRows3_107
              else
                energyRows3_108
            else
              if l < 110 then
                energyRows3_109
              else
                if l < 111 then
                  energyRows3_110
                else
                  energyRows3_111
    else
      if l < 131 then
        if l < 121 then
          if l < 116 then
            if l < 114 then
              if l < 113 then
                energyRows3_112
              else
                energyRows3_113
            else
              if l < 115 then
                energyRows3_114
              else
                energyRows3_115
          else
            if l < 118 then
              if l < 117 then
                energyRows3_116
              else
                energyRows3_117
            else
              if l < 119 then
                energyRows3_118
              else
                if l < 120 then
                  energyRows3_119
                else
                  energyRows3_120
        else
          if l < 126 then
            if l < 123 then
              if l < 122 then
                energyRows3_121
              else
                energyRows3_122
            else
              if l < 124 then
                energyRows3_123
              else
                if l < 125 then
                  energyRows3_124
                else
                  energyRows3_125
          else
            if l < 128 then
              if l < 127 then
                energyRows3_126
              else
                energyRows3_127
            else
              if l < 129 then
                energyRows3_128
              else
                if l < 130 then
                  energyRows3_129
                else
                  energyRows3_130
      else
        if l < 140 then
          if l < 135 then
            if l < 133 then
              if l < 132 then
                energyRows3_131
              else
                energyRows3_132
            else
              if l < 134 then
                energyRows3_133
              else
                energyRows3_134
          else
            if l < 137 then
              if l < 136 then
                energyRows3_135
              else
                energyRows3_136
            else
              if l < 138 then
                energyRows3_137
              else
                if l < 139 then
                  energyRows3_138
                else
                  energyRows3_139
        else
          if l < 145 then
            if l < 142 then
              if l < 141 then
                energyRows3_140
              else
                energyRows3_141
            else
              if l < 143 then
                energyRows3_142
              else
                if l < 144 then
                  energyRows3_143
                else
                  energyRows3_144
          else
            if l < 147 then
              if l < 146 then
                energyRows3_145
              else
                energyRows3_146
            else
              if l < 148 then
                energyRows3_147
              else
                if l < 149 then
                  energyRows3_148
                else
                  energyRows3_149

end NavierStokes.Nonuniqueness.Determinant
