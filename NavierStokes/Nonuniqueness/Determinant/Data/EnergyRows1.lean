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
# Stored angular rows of the energy kernel, family 1

The 150 packed rows `energyRowPack 496 150 64 1 l`, `l < 150`, of the family `1` (601
slots of 496 bits), computed during elaboration, and their lookup `energyRows1At` by a balanced
tree of comparisons. `Certificates.EnergyRows1` compares them with their definition. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `1`. -/
def energyRows1_0 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 0)

/-- Stored row `1` of family `1`. -/
def energyRows1_1 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 1)

/-- Stored row `2` of family `1`. -/
def energyRows1_2 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 2)

/-- Stored row `3` of family `1`. -/
def energyRows1_3 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 3)

/-- Stored row `4` of family `1`. -/
def energyRows1_4 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 4)

/-- Stored row `5` of family `1`. -/
def energyRows1_5 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 5)

/-- Stored row `6` of family `1`. -/
def energyRows1_6 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 6)

/-- Stored row `7` of family `1`. -/
def energyRows1_7 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 7)

/-- Stored row `8` of family `1`. -/
def energyRows1_8 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 8)

/-- Stored row `9` of family `1`. -/
def energyRows1_9 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 9)

/-- Stored row `10` of family `1`. -/
def energyRows1_10 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 10)

/-- Stored row `11` of family `1`. -/
def energyRows1_11 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 11)

/-- Stored row `12` of family `1`. -/
def energyRows1_12 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 12)

/-- Stored row `13` of family `1`. -/
def energyRows1_13 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 13)

/-- Stored row `14` of family `1`. -/
def energyRows1_14 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 14)

/-- Stored row `15` of family `1`. -/
def energyRows1_15 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 15)

/-- Stored row `16` of family `1`. -/
def energyRows1_16 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 16)

/-- Stored row `17` of family `1`. -/
def energyRows1_17 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 17)

/-- Stored row `18` of family `1`. -/
def energyRows1_18 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 18)

/-- Stored row `19` of family `1`. -/
def energyRows1_19 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 19)

/-- Stored row `20` of family `1`. -/
def energyRows1_20 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 20)

/-- Stored row `21` of family `1`. -/
def energyRows1_21 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 21)

/-- Stored row `22` of family `1`. -/
def energyRows1_22 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 22)

/-- Stored row `23` of family `1`. -/
def energyRows1_23 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 23)

/-- Stored row `24` of family `1`. -/
def energyRows1_24 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 24)

/-- Stored row `25` of family `1`. -/
def energyRows1_25 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 25)

/-- Stored row `26` of family `1`. -/
def energyRows1_26 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 26)

/-- Stored row `27` of family `1`. -/
def energyRows1_27 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 27)

/-- Stored row `28` of family `1`. -/
def energyRows1_28 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 28)

/-- Stored row `29` of family `1`. -/
def energyRows1_29 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 29)

/-- Stored row `30` of family `1`. -/
def energyRows1_30 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 30)

/-- Stored row `31` of family `1`. -/
def energyRows1_31 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 31)

/-- Stored row `32` of family `1`. -/
def energyRows1_32 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 32)

/-- Stored row `33` of family `1`. -/
def energyRows1_33 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 33)

/-- Stored row `34` of family `1`. -/
def energyRows1_34 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 34)

/-- Stored row `35` of family `1`. -/
def energyRows1_35 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 35)

/-- Stored row `36` of family `1`. -/
def energyRows1_36 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 36)

/-- Stored row `37` of family `1`. -/
def energyRows1_37 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 37)

/-- Stored row `38` of family `1`. -/
def energyRows1_38 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 38)

/-- Stored row `39` of family `1`. -/
def energyRows1_39 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 39)

/-- Stored row `40` of family `1`. -/
def energyRows1_40 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 40)

/-- Stored row `41` of family `1`. -/
def energyRows1_41 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 41)

/-- Stored row `42` of family `1`. -/
def energyRows1_42 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 42)

/-- Stored row `43` of family `1`. -/
def energyRows1_43 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 43)

/-- Stored row `44` of family `1`. -/
def energyRows1_44 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 44)

/-- Stored row `45` of family `1`. -/
def energyRows1_45 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 45)

/-- Stored row `46` of family `1`. -/
def energyRows1_46 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 46)

/-- Stored row `47` of family `1`. -/
def energyRows1_47 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 47)

/-- Stored row `48` of family `1`. -/
def energyRows1_48 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 48)

/-- Stored row `49` of family `1`. -/
def energyRows1_49 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 49)

/-- Stored row `50` of family `1`. -/
def energyRows1_50 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 50)

/-- Stored row `51` of family `1`. -/
def energyRows1_51 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 51)

/-- Stored row `52` of family `1`. -/
def energyRows1_52 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 52)

/-- Stored row `53` of family `1`. -/
def energyRows1_53 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 53)

/-- Stored row `54` of family `1`. -/
def energyRows1_54 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 54)

/-- Stored row `55` of family `1`. -/
def energyRows1_55 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 55)

/-- Stored row `56` of family `1`. -/
def energyRows1_56 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 56)

/-- Stored row `57` of family `1`. -/
def energyRows1_57 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 57)

/-- Stored row `58` of family `1`. -/
def energyRows1_58 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 58)

/-- Stored row `59` of family `1`. -/
def energyRows1_59 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 59)

/-- Stored row `60` of family `1`. -/
def energyRows1_60 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 60)

/-- Stored row `61` of family `1`. -/
def energyRows1_61 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 61)

/-- Stored row `62` of family `1`. -/
def energyRows1_62 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 62)

/-- Stored row `63` of family `1`. -/
def energyRows1_63 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 63)

/-- Stored row `64` of family `1`. -/
def energyRows1_64 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 64)

/-- Stored row `65` of family `1`. -/
def energyRows1_65 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 65)

/-- Stored row `66` of family `1`. -/
def energyRows1_66 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 66)

/-- Stored row `67` of family `1`. -/
def energyRows1_67 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 67)

/-- Stored row `68` of family `1`. -/
def energyRows1_68 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 68)

/-- Stored row `69` of family `1`. -/
def energyRows1_69 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 69)

/-- Stored row `70` of family `1`. -/
def energyRows1_70 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 70)

/-- Stored row `71` of family `1`. -/
def energyRows1_71 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 71)

/-- Stored row `72` of family `1`. -/
def energyRows1_72 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 72)

/-- Stored row `73` of family `1`. -/
def energyRows1_73 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 73)

/-- Stored row `74` of family `1`. -/
def energyRows1_74 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 74)

/-- Stored row `75` of family `1`. -/
def energyRows1_75 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 75)

/-- Stored row `76` of family `1`. -/
def energyRows1_76 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 76)

/-- Stored row `77` of family `1`. -/
def energyRows1_77 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 77)

/-- Stored row `78` of family `1`. -/
def energyRows1_78 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 78)

/-- Stored row `79` of family `1`. -/
def energyRows1_79 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 79)

/-- Stored row `80` of family `1`. -/
def energyRows1_80 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 80)

/-- Stored row `81` of family `1`. -/
def energyRows1_81 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 81)

/-- Stored row `82` of family `1`. -/
def energyRows1_82 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 82)

/-- Stored row `83` of family `1`. -/
def energyRows1_83 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 83)

/-- Stored row `84` of family `1`. -/
def energyRows1_84 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 84)

/-- Stored row `85` of family `1`. -/
def energyRows1_85 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 85)

/-- Stored row `86` of family `1`. -/
def energyRows1_86 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 86)

/-- Stored row `87` of family `1`. -/
def energyRows1_87 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 87)

/-- Stored row `88` of family `1`. -/
def energyRows1_88 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 88)

/-- Stored row `89` of family `1`. -/
def energyRows1_89 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 89)

/-- Stored row `90` of family `1`. -/
def energyRows1_90 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 90)

/-- Stored row `91` of family `1`. -/
def energyRows1_91 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 91)

/-- Stored row `92` of family `1`. -/
def energyRows1_92 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 92)

/-- Stored row `93` of family `1`. -/
def energyRows1_93 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 93)

/-- Stored row `94` of family `1`. -/
def energyRows1_94 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 94)

/-- Stored row `95` of family `1`. -/
def energyRows1_95 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 95)

/-- Stored row `96` of family `1`. -/
def energyRows1_96 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 96)

/-- Stored row `97` of family `1`. -/
def energyRows1_97 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 97)

/-- Stored row `98` of family `1`. -/
def energyRows1_98 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 98)

/-- Stored row `99` of family `1`. -/
def energyRows1_99 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 99)

/-- Stored row `100` of family `1`. -/
def energyRows1_100 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 100)

/-- Stored row `101` of family `1`. -/
def energyRows1_101 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 101)

/-- Stored row `102` of family `1`. -/
def energyRows1_102 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 102)

/-- Stored row `103` of family `1`. -/
def energyRows1_103 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 103)

/-- Stored row `104` of family `1`. -/
def energyRows1_104 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 104)

/-- Stored row `105` of family `1`. -/
def energyRows1_105 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 105)

/-- Stored row `106` of family `1`. -/
def energyRows1_106 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 106)

/-- Stored row `107` of family `1`. -/
def energyRows1_107 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 107)

/-- Stored row `108` of family `1`. -/
def energyRows1_108 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 108)

/-- Stored row `109` of family `1`. -/
def energyRows1_109 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 109)

/-- Stored row `110` of family `1`. -/
def energyRows1_110 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 110)

/-- Stored row `111` of family `1`. -/
def energyRows1_111 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 111)

/-- Stored row `112` of family `1`. -/
def energyRows1_112 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 112)

/-- Stored row `113` of family `1`. -/
def energyRows1_113 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 113)

/-- Stored row `114` of family `1`. -/
def energyRows1_114 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 114)

/-- Stored row `115` of family `1`. -/
def energyRows1_115 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 115)

/-- Stored row `116` of family `1`. -/
def energyRows1_116 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 116)

/-- Stored row `117` of family `1`. -/
def energyRows1_117 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 117)

/-- Stored row `118` of family `1`. -/
def energyRows1_118 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 118)

/-- Stored row `119` of family `1`. -/
def energyRows1_119 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 119)

/-- Stored row `120` of family `1`. -/
def energyRows1_120 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 120)

/-- Stored row `121` of family `1`. -/
def energyRows1_121 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 121)

/-- Stored row `122` of family `1`. -/
def energyRows1_122 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 122)

/-- Stored row `123` of family `1`. -/
def energyRows1_123 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 123)

/-- Stored row `124` of family `1`. -/
def energyRows1_124 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 124)

/-- Stored row `125` of family `1`. -/
def energyRows1_125 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 125)

/-- Stored row `126` of family `1`. -/
def energyRows1_126 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 126)

/-- Stored row `127` of family `1`. -/
def energyRows1_127 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 127)

/-- Stored row `128` of family `1`. -/
def energyRows1_128 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 128)

/-- Stored row `129` of family `1`. -/
def energyRows1_129 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 129)

/-- Stored row `130` of family `1`. -/
def energyRows1_130 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 130)

/-- Stored row `131` of family `1`. -/
def energyRows1_131 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 131)

/-- Stored row `132` of family `1`. -/
def energyRows1_132 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 132)

/-- Stored row `133` of family `1`. -/
def energyRows1_133 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 133)

/-- Stored row `134` of family `1`. -/
def energyRows1_134 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 134)

/-- Stored row `135` of family `1`. -/
def energyRows1_135 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 135)

/-- Stored row `136` of family `1`. -/
def energyRows1_136 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 136)

/-- Stored row `137` of family `1`. -/
def energyRows1_137 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 137)

/-- Stored row `138` of family `1`. -/
def energyRows1_138 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 138)

/-- Stored row `139` of family `1`. -/
def energyRows1_139 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 139)

/-- Stored row `140` of family `1`. -/
def energyRows1_140 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 140)

/-- Stored row `141` of family `1`. -/
def energyRows1_141 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 141)

/-- Stored row `142` of family `1`. -/
def energyRows1_142 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 142)

/-- Stored row `143` of family `1`. -/
def energyRows1_143 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 143)

/-- Stored row `144` of family `1`. -/
def energyRows1_144 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 144)

/-- Stored row `145` of family `1`. -/
def energyRows1_145 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 145)

/-- Stored row `146` of family `1`. -/
def energyRows1_146 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 146)

/-- Stored row `147` of family `1`. -/
def energyRows1_147 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 147)

/-- Stored row `148` of family `1`. -/
def energyRows1_148 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 148)

/-- Stored row `149` of family `1`. -/
def energyRows1_149 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 1 149)

/-- The stored row `l` of family `1`. -/
def energyRows1At (l : ℕ) : ℕ :=
  if l < 75 then
    if l < 37 then
      if l < 18 then
        if l < 9 then
          if l < 4 then
            if l < 2 then
              if l < 1 then
                energyRows1_0
              else
                energyRows1_1
            else
              if l < 3 then
                energyRows1_2
              else
                energyRows1_3
          else
            if l < 6 then
              if l < 5 then
                energyRows1_4
              else
                energyRows1_5
            else
              if l < 7 then
                energyRows1_6
              else
                if l < 8 then
                  energyRows1_7
                else
                  energyRows1_8
        else
          if l < 13 then
            if l < 11 then
              if l < 10 then
                energyRows1_9
              else
                energyRows1_10
            else
              if l < 12 then
                energyRows1_11
              else
                energyRows1_12
          else
            if l < 15 then
              if l < 14 then
                energyRows1_13
              else
                energyRows1_14
            else
              if l < 16 then
                energyRows1_15
              else
                if l < 17 then
                  energyRows1_16
                else
                  energyRows1_17
      else
        if l < 27 then
          if l < 22 then
            if l < 20 then
              if l < 19 then
                energyRows1_18
              else
                energyRows1_19
            else
              if l < 21 then
                energyRows1_20
              else
                energyRows1_21
          else
            if l < 24 then
              if l < 23 then
                energyRows1_22
              else
                energyRows1_23
            else
              if l < 25 then
                energyRows1_24
              else
                if l < 26 then
                  energyRows1_25
                else
                  energyRows1_26
        else
          if l < 32 then
            if l < 29 then
              if l < 28 then
                energyRows1_27
              else
                energyRows1_28
            else
              if l < 30 then
                energyRows1_29
              else
                if l < 31 then
                  energyRows1_30
                else
                  energyRows1_31
          else
            if l < 34 then
              if l < 33 then
                energyRows1_32
              else
                energyRows1_33
            else
              if l < 35 then
                energyRows1_34
              else
                if l < 36 then
                  energyRows1_35
                else
                  energyRows1_36
    else
      if l < 56 then
        if l < 46 then
          if l < 41 then
            if l < 39 then
              if l < 38 then
                energyRows1_37
              else
                energyRows1_38
            else
              if l < 40 then
                energyRows1_39
              else
                energyRows1_40
          else
            if l < 43 then
              if l < 42 then
                energyRows1_41
              else
                energyRows1_42
            else
              if l < 44 then
                energyRows1_43
              else
                if l < 45 then
                  energyRows1_44
                else
                  energyRows1_45
        else
          if l < 51 then
            if l < 48 then
              if l < 47 then
                energyRows1_46
              else
                energyRows1_47
            else
              if l < 49 then
                energyRows1_48
              else
                if l < 50 then
                  energyRows1_49
                else
                  energyRows1_50
          else
            if l < 53 then
              if l < 52 then
                energyRows1_51
              else
                energyRows1_52
            else
              if l < 54 then
                energyRows1_53
              else
                if l < 55 then
                  energyRows1_54
                else
                  energyRows1_55
      else
        if l < 65 then
          if l < 60 then
            if l < 58 then
              if l < 57 then
                energyRows1_56
              else
                energyRows1_57
            else
              if l < 59 then
                energyRows1_58
              else
                energyRows1_59
          else
            if l < 62 then
              if l < 61 then
                energyRows1_60
              else
                energyRows1_61
            else
              if l < 63 then
                energyRows1_62
              else
                if l < 64 then
                  energyRows1_63
                else
                  energyRows1_64
        else
          if l < 70 then
            if l < 67 then
              if l < 66 then
                energyRows1_65
              else
                energyRows1_66
            else
              if l < 68 then
                energyRows1_67
              else
                if l < 69 then
                  energyRows1_68
                else
                  energyRows1_69
          else
            if l < 72 then
              if l < 71 then
                energyRows1_70
              else
                energyRows1_71
            else
              if l < 73 then
                energyRows1_72
              else
                if l < 74 then
                  energyRows1_73
                else
                  energyRows1_74
  else
    if l < 112 then
      if l < 93 then
        if l < 84 then
          if l < 79 then
            if l < 77 then
              if l < 76 then
                energyRows1_75
              else
                energyRows1_76
            else
              if l < 78 then
                energyRows1_77
              else
                energyRows1_78
          else
            if l < 81 then
              if l < 80 then
                energyRows1_79
              else
                energyRows1_80
            else
              if l < 82 then
                energyRows1_81
              else
                if l < 83 then
                  energyRows1_82
                else
                  energyRows1_83
        else
          if l < 88 then
            if l < 86 then
              if l < 85 then
                energyRows1_84
              else
                energyRows1_85
            else
              if l < 87 then
                energyRows1_86
              else
                energyRows1_87
          else
            if l < 90 then
              if l < 89 then
                energyRows1_88
              else
                energyRows1_89
            else
              if l < 91 then
                energyRows1_90
              else
                if l < 92 then
                  energyRows1_91
                else
                  energyRows1_92
      else
        if l < 102 then
          if l < 97 then
            if l < 95 then
              if l < 94 then
                energyRows1_93
              else
                energyRows1_94
            else
              if l < 96 then
                energyRows1_95
              else
                energyRows1_96
          else
            if l < 99 then
              if l < 98 then
                energyRows1_97
              else
                energyRows1_98
            else
              if l < 100 then
                energyRows1_99
              else
                if l < 101 then
                  energyRows1_100
                else
                  energyRows1_101
        else
          if l < 107 then
            if l < 104 then
              if l < 103 then
                energyRows1_102
              else
                energyRows1_103
            else
              if l < 105 then
                energyRows1_104
              else
                if l < 106 then
                  energyRows1_105
                else
                  energyRows1_106
          else
            if l < 109 then
              if l < 108 then
                energyRows1_107
              else
                energyRows1_108
            else
              if l < 110 then
                energyRows1_109
              else
                if l < 111 then
                  energyRows1_110
                else
                  energyRows1_111
    else
      if l < 131 then
        if l < 121 then
          if l < 116 then
            if l < 114 then
              if l < 113 then
                energyRows1_112
              else
                energyRows1_113
            else
              if l < 115 then
                energyRows1_114
              else
                energyRows1_115
          else
            if l < 118 then
              if l < 117 then
                energyRows1_116
              else
                energyRows1_117
            else
              if l < 119 then
                energyRows1_118
              else
                if l < 120 then
                  energyRows1_119
                else
                  energyRows1_120
        else
          if l < 126 then
            if l < 123 then
              if l < 122 then
                energyRows1_121
              else
                energyRows1_122
            else
              if l < 124 then
                energyRows1_123
              else
                if l < 125 then
                  energyRows1_124
                else
                  energyRows1_125
          else
            if l < 128 then
              if l < 127 then
                energyRows1_126
              else
                energyRows1_127
            else
              if l < 129 then
                energyRows1_128
              else
                if l < 130 then
                  energyRows1_129
                else
                  energyRows1_130
      else
        if l < 140 then
          if l < 135 then
            if l < 133 then
              if l < 132 then
                energyRows1_131
              else
                energyRows1_132
            else
              if l < 134 then
                energyRows1_133
              else
                energyRows1_134
          else
            if l < 137 then
              if l < 136 then
                energyRows1_135
              else
                energyRows1_136
            else
              if l < 138 then
                energyRows1_137
              else
                if l < 139 then
                  energyRows1_138
                else
                  energyRows1_139
        else
          if l < 145 then
            if l < 142 then
              if l < 141 then
                energyRows1_140
              else
                energyRows1_141
            else
              if l < 143 then
                energyRows1_142
              else
                if l < 144 then
                  energyRows1_143
                else
                  energyRows1_144
          else
            if l < 147 then
              if l < 146 then
                energyRows1_145
              else
                energyRows1_146
            else
              if l < 148 then
                energyRows1_147
              else
                if l < 149 then
                  energyRows1_148
                else
                  energyRows1_149

end NavierStokes.Nonuniqueness.Determinant
