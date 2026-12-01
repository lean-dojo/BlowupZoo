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
# Stored angular rows of the energy kernel, family 5

The 150 packed rows `energyRowPack 496 150 64 5 l`, `l < 150`, of the family `5` (601
slots of 496 bits), computed during elaboration, and their lookup `energyRows5At` by a balanced
tree of comparisons. `Certificates.EnergyRows5` compares them with their definition. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `5`. -/
def energyRows5_0 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 0)

/-- Stored row `1` of family `5`. -/
def energyRows5_1 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 1)

/-- Stored row `2` of family `5`. -/
def energyRows5_2 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 2)

/-- Stored row `3` of family `5`. -/
def energyRows5_3 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 3)

/-- Stored row `4` of family `5`. -/
def energyRows5_4 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 4)

/-- Stored row `5` of family `5`. -/
def energyRows5_5 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 5)

/-- Stored row `6` of family `5`. -/
def energyRows5_6 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 6)

/-- Stored row `7` of family `5`. -/
def energyRows5_7 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 7)

/-- Stored row `8` of family `5`. -/
def energyRows5_8 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 8)

/-- Stored row `9` of family `5`. -/
def energyRows5_9 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 9)

/-- Stored row `10` of family `5`. -/
def energyRows5_10 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 10)

/-- Stored row `11` of family `5`. -/
def energyRows5_11 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 11)

/-- Stored row `12` of family `5`. -/
def energyRows5_12 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 12)

/-- Stored row `13` of family `5`. -/
def energyRows5_13 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 13)

/-- Stored row `14` of family `5`. -/
def energyRows5_14 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 14)

/-- Stored row `15` of family `5`. -/
def energyRows5_15 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 15)

/-- Stored row `16` of family `5`. -/
def energyRows5_16 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 16)

/-- Stored row `17` of family `5`. -/
def energyRows5_17 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 17)

/-- Stored row `18` of family `5`. -/
def energyRows5_18 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 18)

/-- Stored row `19` of family `5`. -/
def energyRows5_19 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 19)

/-- Stored row `20` of family `5`. -/
def energyRows5_20 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 20)

/-- Stored row `21` of family `5`. -/
def energyRows5_21 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 21)

/-- Stored row `22` of family `5`. -/
def energyRows5_22 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 22)

/-- Stored row `23` of family `5`. -/
def energyRows5_23 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 23)

/-- Stored row `24` of family `5`. -/
def energyRows5_24 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 24)

/-- Stored row `25` of family `5`. -/
def energyRows5_25 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 25)

/-- Stored row `26` of family `5`. -/
def energyRows5_26 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 26)

/-- Stored row `27` of family `5`. -/
def energyRows5_27 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 27)

/-- Stored row `28` of family `5`. -/
def energyRows5_28 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 28)

/-- Stored row `29` of family `5`. -/
def energyRows5_29 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 29)

/-- Stored row `30` of family `5`. -/
def energyRows5_30 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 30)

/-- Stored row `31` of family `5`. -/
def energyRows5_31 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 31)

/-- Stored row `32` of family `5`. -/
def energyRows5_32 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 32)

/-- Stored row `33` of family `5`. -/
def energyRows5_33 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 33)

/-- Stored row `34` of family `5`. -/
def energyRows5_34 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 34)

/-- Stored row `35` of family `5`. -/
def energyRows5_35 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 35)

/-- Stored row `36` of family `5`. -/
def energyRows5_36 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 36)

/-- Stored row `37` of family `5`. -/
def energyRows5_37 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 37)

/-- Stored row `38` of family `5`. -/
def energyRows5_38 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 38)

/-- Stored row `39` of family `5`. -/
def energyRows5_39 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 39)

/-- Stored row `40` of family `5`. -/
def energyRows5_40 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 40)

/-- Stored row `41` of family `5`. -/
def energyRows5_41 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 41)

/-- Stored row `42` of family `5`. -/
def energyRows5_42 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 42)

/-- Stored row `43` of family `5`. -/
def energyRows5_43 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 43)

/-- Stored row `44` of family `5`. -/
def energyRows5_44 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 44)

/-- Stored row `45` of family `5`. -/
def energyRows5_45 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 45)

/-- Stored row `46` of family `5`. -/
def energyRows5_46 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 46)

/-- Stored row `47` of family `5`. -/
def energyRows5_47 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 47)

/-- Stored row `48` of family `5`. -/
def energyRows5_48 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 48)

/-- Stored row `49` of family `5`. -/
def energyRows5_49 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 49)

/-- Stored row `50` of family `5`. -/
def energyRows5_50 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 50)

/-- Stored row `51` of family `5`. -/
def energyRows5_51 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 51)

/-- Stored row `52` of family `5`. -/
def energyRows5_52 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 52)

/-- Stored row `53` of family `5`. -/
def energyRows5_53 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 53)

/-- Stored row `54` of family `5`. -/
def energyRows5_54 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 54)

/-- Stored row `55` of family `5`. -/
def energyRows5_55 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 55)

/-- Stored row `56` of family `5`. -/
def energyRows5_56 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 56)

/-- Stored row `57` of family `5`. -/
def energyRows5_57 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 57)

/-- Stored row `58` of family `5`. -/
def energyRows5_58 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 58)

/-- Stored row `59` of family `5`. -/
def energyRows5_59 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 59)

/-- Stored row `60` of family `5`. -/
def energyRows5_60 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 60)

/-- Stored row `61` of family `5`. -/
def energyRows5_61 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 61)

/-- Stored row `62` of family `5`. -/
def energyRows5_62 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 62)

/-- Stored row `63` of family `5`. -/
def energyRows5_63 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 63)

/-- Stored row `64` of family `5`. -/
def energyRows5_64 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 64)

/-- Stored row `65` of family `5`. -/
def energyRows5_65 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 65)

/-- Stored row `66` of family `5`. -/
def energyRows5_66 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 66)

/-- Stored row `67` of family `5`. -/
def energyRows5_67 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 67)

/-- Stored row `68` of family `5`. -/
def energyRows5_68 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 68)

/-- Stored row `69` of family `5`. -/
def energyRows5_69 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 69)

/-- Stored row `70` of family `5`. -/
def energyRows5_70 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 70)

/-- Stored row `71` of family `5`. -/
def energyRows5_71 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 71)

/-- Stored row `72` of family `5`. -/
def energyRows5_72 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 72)

/-- Stored row `73` of family `5`. -/
def energyRows5_73 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 73)

/-- Stored row `74` of family `5`. -/
def energyRows5_74 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 74)

/-- Stored row `75` of family `5`. -/
def energyRows5_75 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 75)

/-- Stored row `76` of family `5`. -/
def energyRows5_76 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 76)

/-- Stored row `77` of family `5`. -/
def energyRows5_77 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 77)

/-- Stored row `78` of family `5`. -/
def energyRows5_78 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 78)

/-- Stored row `79` of family `5`. -/
def energyRows5_79 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 79)

/-- Stored row `80` of family `5`. -/
def energyRows5_80 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 80)

/-- Stored row `81` of family `5`. -/
def energyRows5_81 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 81)

/-- Stored row `82` of family `5`. -/
def energyRows5_82 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 82)

/-- Stored row `83` of family `5`. -/
def energyRows5_83 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 83)

/-- Stored row `84` of family `5`. -/
def energyRows5_84 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 84)

/-- Stored row `85` of family `5`. -/
def energyRows5_85 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 85)

/-- Stored row `86` of family `5`. -/
def energyRows5_86 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 86)

/-- Stored row `87` of family `5`. -/
def energyRows5_87 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 87)

/-- Stored row `88` of family `5`. -/
def energyRows5_88 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 88)

/-- Stored row `89` of family `5`. -/
def energyRows5_89 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 89)

/-- Stored row `90` of family `5`. -/
def energyRows5_90 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 90)

/-- Stored row `91` of family `5`. -/
def energyRows5_91 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 91)

/-- Stored row `92` of family `5`. -/
def energyRows5_92 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 92)

/-- Stored row `93` of family `5`. -/
def energyRows5_93 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 93)

/-- Stored row `94` of family `5`. -/
def energyRows5_94 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 94)

/-- Stored row `95` of family `5`. -/
def energyRows5_95 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 95)

/-- Stored row `96` of family `5`. -/
def energyRows5_96 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 96)

/-- Stored row `97` of family `5`. -/
def energyRows5_97 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 97)

/-- Stored row `98` of family `5`. -/
def energyRows5_98 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 98)

/-- Stored row `99` of family `5`. -/
def energyRows5_99 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 99)

/-- Stored row `100` of family `5`. -/
def energyRows5_100 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 100)

/-- Stored row `101` of family `5`. -/
def energyRows5_101 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 101)

/-- Stored row `102` of family `5`. -/
def energyRows5_102 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 102)

/-- Stored row `103` of family `5`. -/
def energyRows5_103 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 103)

/-- Stored row `104` of family `5`. -/
def energyRows5_104 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 104)

/-- Stored row `105` of family `5`. -/
def energyRows5_105 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 105)

/-- Stored row `106` of family `5`. -/
def energyRows5_106 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 106)

/-- Stored row `107` of family `5`. -/
def energyRows5_107 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 107)

/-- Stored row `108` of family `5`. -/
def energyRows5_108 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 108)

/-- Stored row `109` of family `5`. -/
def energyRows5_109 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 109)

/-- Stored row `110` of family `5`. -/
def energyRows5_110 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 110)

/-- Stored row `111` of family `5`. -/
def energyRows5_111 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 111)

/-- Stored row `112` of family `5`. -/
def energyRows5_112 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 112)

/-- Stored row `113` of family `5`. -/
def energyRows5_113 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 113)

/-- Stored row `114` of family `5`. -/
def energyRows5_114 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 114)

/-- Stored row `115` of family `5`. -/
def energyRows5_115 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 115)

/-- Stored row `116` of family `5`. -/
def energyRows5_116 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 116)

/-- Stored row `117` of family `5`. -/
def energyRows5_117 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 117)

/-- Stored row `118` of family `5`. -/
def energyRows5_118 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 118)

/-- Stored row `119` of family `5`. -/
def energyRows5_119 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 119)

/-- Stored row `120` of family `5`. -/
def energyRows5_120 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 120)

/-- Stored row `121` of family `5`. -/
def energyRows5_121 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 121)

/-- Stored row `122` of family `5`. -/
def energyRows5_122 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 122)

/-- Stored row `123` of family `5`. -/
def energyRows5_123 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 123)

/-- Stored row `124` of family `5`. -/
def energyRows5_124 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 124)

/-- Stored row `125` of family `5`. -/
def energyRows5_125 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 125)

/-- Stored row `126` of family `5`. -/
def energyRows5_126 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 126)

/-- Stored row `127` of family `5`. -/
def energyRows5_127 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 127)

/-- Stored row `128` of family `5`. -/
def energyRows5_128 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 128)

/-- Stored row `129` of family `5`. -/
def energyRows5_129 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 129)

/-- Stored row `130` of family `5`. -/
def energyRows5_130 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 130)

/-- Stored row `131` of family `5`. -/
def energyRows5_131 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 131)

/-- Stored row `132` of family `5`. -/
def energyRows5_132 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 132)

/-- Stored row `133` of family `5`. -/
def energyRows5_133 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 133)

/-- Stored row `134` of family `5`. -/
def energyRows5_134 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 134)

/-- Stored row `135` of family `5`. -/
def energyRows5_135 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 135)

/-- Stored row `136` of family `5`. -/
def energyRows5_136 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 136)

/-- Stored row `137` of family `5`. -/
def energyRows5_137 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 137)

/-- Stored row `138` of family `5`. -/
def energyRows5_138 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 138)

/-- Stored row `139` of family `5`. -/
def energyRows5_139 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 139)

/-- Stored row `140` of family `5`. -/
def energyRows5_140 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 140)

/-- Stored row `141` of family `5`. -/
def energyRows5_141 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 141)

/-- Stored row `142` of family `5`. -/
def energyRows5_142 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 142)

/-- Stored row `143` of family `5`. -/
def energyRows5_143 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 143)

/-- Stored row `144` of family `5`. -/
def energyRows5_144 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 144)

/-- Stored row `145` of family `5`. -/
def energyRows5_145 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 145)

/-- Stored row `146` of family `5`. -/
def energyRows5_146 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 146)

/-- Stored row `147` of family `5`. -/
def energyRows5_147 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 147)

/-- Stored row `148` of family `5`. -/
def energyRows5_148 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 148)

/-- Stored row `149` of family `5`. -/
def energyRows5_149 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 5 149)

/-- The stored row `l` of family `5`. -/
def energyRows5At (l : ℕ) : ℕ :=
  if l < 75 then
    if l < 37 then
      if l < 18 then
        if l < 9 then
          if l < 4 then
            if l < 2 then
              if l < 1 then
                energyRows5_0
              else
                energyRows5_1
            else
              if l < 3 then
                energyRows5_2
              else
                energyRows5_3
          else
            if l < 6 then
              if l < 5 then
                energyRows5_4
              else
                energyRows5_5
            else
              if l < 7 then
                energyRows5_6
              else
                if l < 8 then
                  energyRows5_7
                else
                  energyRows5_8
        else
          if l < 13 then
            if l < 11 then
              if l < 10 then
                energyRows5_9
              else
                energyRows5_10
            else
              if l < 12 then
                energyRows5_11
              else
                energyRows5_12
          else
            if l < 15 then
              if l < 14 then
                energyRows5_13
              else
                energyRows5_14
            else
              if l < 16 then
                energyRows5_15
              else
                if l < 17 then
                  energyRows5_16
                else
                  energyRows5_17
      else
        if l < 27 then
          if l < 22 then
            if l < 20 then
              if l < 19 then
                energyRows5_18
              else
                energyRows5_19
            else
              if l < 21 then
                energyRows5_20
              else
                energyRows5_21
          else
            if l < 24 then
              if l < 23 then
                energyRows5_22
              else
                energyRows5_23
            else
              if l < 25 then
                energyRows5_24
              else
                if l < 26 then
                  energyRows5_25
                else
                  energyRows5_26
        else
          if l < 32 then
            if l < 29 then
              if l < 28 then
                energyRows5_27
              else
                energyRows5_28
            else
              if l < 30 then
                energyRows5_29
              else
                if l < 31 then
                  energyRows5_30
                else
                  energyRows5_31
          else
            if l < 34 then
              if l < 33 then
                energyRows5_32
              else
                energyRows5_33
            else
              if l < 35 then
                energyRows5_34
              else
                if l < 36 then
                  energyRows5_35
                else
                  energyRows5_36
    else
      if l < 56 then
        if l < 46 then
          if l < 41 then
            if l < 39 then
              if l < 38 then
                energyRows5_37
              else
                energyRows5_38
            else
              if l < 40 then
                energyRows5_39
              else
                energyRows5_40
          else
            if l < 43 then
              if l < 42 then
                energyRows5_41
              else
                energyRows5_42
            else
              if l < 44 then
                energyRows5_43
              else
                if l < 45 then
                  energyRows5_44
                else
                  energyRows5_45
        else
          if l < 51 then
            if l < 48 then
              if l < 47 then
                energyRows5_46
              else
                energyRows5_47
            else
              if l < 49 then
                energyRows5_48
              else
                if l < 50 then
                  energyRows5_49
                else
                  energyRows5_50
          else
            if l < 53 then
              if l < 52 then
                energyRows5_51
              else
                energyRows5_52
            else
              if l < 54 then
                energyRows5_53
              else
                if l < 55 then
                  energyRows5_54
                else
                  energyRows5_55
      else
        if l < 65 then
          if l < 60 then
            if l < 58 then
              if l < 57 then
                energyRows5_56
              else
                energyRows5_57
            else
              if l < 59 then
                energyRows5_58
              else
                energyRows5_59
          else
            if l < 62 then
              if l < 61 then
                energyRows5_60
              else
                energyRows5_61
            else
              if l < 63 then
                energyRows5_62
              else
                if l < 64 then
                  energyRows5_63
                else
                  energyRows5_64
        else
          if l < 70 then
            if l < 67 then
              if l < 66 then
                energyRows5_65
              else
                energyRows5_66
            else
              if l < 68 then
                energyRows5_67
              else
                if l < 69 then
                  energyRows5_68
                else
                  energyRows5_69
          else
            if l < 72 then
              if l < 71 then
                energyRows5_70
              else
                energyRows5_71
            else
              if l < 73 then
                energyRows5_72
              else
                if l < 74 then
                  energyRows5_73
                else
                  energyRows5_74
  else
    if l < 112 then
      if l < 93 then
        if l < 84 then
          if l < 79 then
            if l < 77 then
              if l < 76 then
                energyRows5_75
              else
                energyRows5_76
            else
              if l < 78 then
                energyRows5_77
              else
                energyRows5_78
          else
            if l < 81 then
              if l < 80 then
                energyRows5_79
              else
                energyRows5_80
            else
              if l < 82 then
                energyRows5_81
              else
                if l < 83 then
                  energyRows5_82
                else
                  energyRows5_83
        else
          if l < 88 then
            if l < 86 then
              if l < 85 then
                energyRows5_84
              else
                energyRows5_85
            else
              if l < 87 then
                energyRows5_86
              else
                energyRows5_87
          else
            if l < 90 then
              if l < 89 then
                energyRows5_88
              else
                energyRows5_89
            else
              if l < 91 then
                energyRows5_90
              else
                if l < 92 then
                  energyRows5_91
                else
                  energyRows5_92
      else
        if l < 102 then
          if l < 97 then
            if l < 95 then
              if l < 94 then
                energyRows5_93
              else
                energyRows5_94
            else
              if l < 96 then
                energyRows5_95
              else
                energyRows5_96
          else
            if l < 99 then
              if l < 98 then
                energyRows5_97
              else
                energyRows5_98
            else
              if l < 100 then
                energyRows5_99
              else
                if l < 101 then
                  energyRows5_100
                else
                  energyRows5_101
        else
          if l < 107 then
            if l < 104 then
              if l < 103 then
                energyRows5_102
              else
                energyRows5_103
            else
              if l < 105 then
                energyRows5_104
              else
                if l < 106 then
                  energyRows5_105
                else
                  energyRows5_106
          else
            if l < 109 then
              if l < 108 then
                energyRows5_107
              else
                energyRows5_108
            else
              if l < 110 then
                energyRows5_109
              else
                if l < 111 then
                  energyRows5_110
                else
                  energyRows5_111
    else
      if l < 131 then
        if l < 121 then
          if l < 116 then
            if l < 114 then
              if l < 113 then
                energyRows5_112
              else
                energyRows5_113
            else
              if l < 115 then
                energyRows5_114
              else
                energyRows5_115
          else
            if l < 118 then
              if l < 117 then
                energyRows5_116
              else
                energyRows5_117
            else
              if l < 119 then
                energyRows5_118
              else
                if l < 120 then
                  energyRows5_119
                else
                  energyRows5_120
        else
          if l < 126 then
            if l < 123 then
              if l < 122 then
                energyRows5_121
              else
                energyRows5_122
            else
              if l < 124 then
                energyRows5_123
              else
                if l < 125 then
                  energyRows5_124
                else
                  energyRows5_125
          else
            if l < 128 then
              if l < 127 then
                energyRows5_126
              else
                energyRows5_127
            else
              if l < 129 then
                energyRows5_128
              else
                if l < 130 then
                  energyRows5_129
                else
                  energyRows5_130
      else
        if l < 140 then
          if l < 135 then
            if l < 133 then
              if l < 132 then
                energyRows5_131
              else
                energyRows5_132
            else
              if l < 134 then
                energyRows5_133
              else
                energyRows5_134
          else
            if l < 137 then
              if l < 136 then
                energyRows5_135
              else
                energyRows5_136
            else
              if l < 138 then
                energyRows5_137
              else
                if l < 139 then
                  energyRows5_138
                else
                  energyRows5_139
        else
          if l < 145 then
            if l < 142 then
              if l < 141 then
                energyRows5_140
              else
                energyRows5_141
            else
              if l < 143 then
                energyRows5_142
              else
                if l < 144 then
                  energyRows5_143
                else
                  energyRows5_144
          else
            if l < 147 then
              if l < 146 then
                energyRows5_145
              else
                energyRows5_146
            else
              if l < 148 then
                energyRows5_147
              else
                if l < 149 then
                  energyRows5_148
                else
                  energyRows5_149

end NavierStokes.Nonuniqueness.Determinant
