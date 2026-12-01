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
# Stored angular rows of the energy kernel, family 2

The 150 packed rows `energyRowPack 496 150 64 2 l`, `l < 150`, of the family `2` (601
slots of 496 bits), computed during elaboration, and their lookup `energyRows2At` by a balanced
tree of comparisons. `Certificates.EnergyRows2` compares them with their definition. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `2`. -/
def energyRows2_0 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 0)

/-- Stored row `1` of family `2`. -/
def energyRows2_1 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 1)

/-- Stored row `2` of family `2`. -/
def energyRows2_2 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 2)

/-- Stored row `3` of family `2`. -/
def energyRows2_3 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 3)

/-- Stored row `4` of family `2`. -/
def energyRows2_4 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 4)

/-- Stored row `5` of family `2`. -/
def energyRows2_5 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 5)

/-- Stored row `6` of family `2`. -/
def energyRows2_6 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 6)

/-- Stored row `7` of family `2`. -/
def energyRows2_7 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 7)

/-- Stored row `8` of family `2`. -/
def energyRows2_8 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 8)

/-- Stored row `9` of family `2`. -/
def energyRows2_9 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 9)

/-- Stored row `10` of family `2`. -/
def energyRows2_10 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 10)

/-- Stored row `11` of family `2`. -/
def energyRows2_11 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 11)

/-- Stored row `12` of family `2`. -/
def energyRows2_12 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 12)

/-- Stored row `13` of family `2`. -/
def energyRows2_13 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 13)

/-- Stored row `14` of family `2`. -/
def energyRows2_14 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 14)

/-- Stored row `15` of family `2`. -/
def energyRows2_15 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 15)

/-- Stored row `16` of family `2`. -/
def energyRows2_16 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 16)

/-- Stored row `17` of family `2`. -/
def energyRows2_17 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 17)

/-- Stored row `18` of family `2`. -/
def energyRows2_18 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 18)

/-- Stored row `19` of family `2`. -/
def energyRows2_19 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 19)

/-- Stored row `20` of family `2`. -/
def energyRows2_20 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 20)

/-- Stored row `21` of family `2`. -/
def energyRows2_21 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 21)

/-- Stored row `22` of family `2`. -/
def energyRows2_22 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 22)

/-- Stored row `23` of family `2`. -/
def energyRows2_23 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 23)

/-- Stored row `24` of family `2`. -/
def energyRows2_24 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 24)

/-- Stored row `25` of family `2`. -/
def energyRows2_25 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 25)

/-- Stored row `26` of family `2`. -/
def energyRows2_26 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 26)

/-- Stored row `27` of family `2`. -/
def energyRows2_27 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 27)

/-- Stored row `28` of family `2`. -/
def energyRows2_28 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 28)

/-- Stored row `29` of family `2`. -/
def energyRows2_29 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 29)

/-- Stored row `30` of family `2`. -/
def energyRows2_30 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 30)

/-- Stored row `31` of family `2`. -/
def energyRows2_31 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 31)

/-- Stored row `32` of family `2`. -/
def energyRows2_32 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 32)

/-- Stored row `33` of family `2`. -/
def energyRows2_33 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 33)

/-- Stored row `34` of family `2`. -/
def energyRows2_34 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 34)

/-- Stored row `35` of family `2`. -/
def energyRows2_35 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 35)

/-- Stored row `36` of family `2`. -/
def energyRows2_36 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 36)

/-- Stored row `37` of family `2`. -/
def energyRows2_37 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 37)

/-- Stored row `38` of family `2`. -/
def energyRows2_38 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 38)

/-- Stored row `39` of family `2`. -/
def energyRows2_39 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 39)

/-- Stored row `40` of family `2`. -/
def energyRows2_40 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 40)

/-- Stored row `41` of family `2`. -/
def energyRows2_41 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 41)

/-- Stored row `42` of family `2`. -/
def energyRows2_42 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 42)

/-- Stored row `43` of family `2`. -/
def energyRows2_43 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 43)

/-- Stored row `44` of family `2`. -/
def energyRows2_44 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 44)

/-- Stored row `45` of family `2`. -/
def energyRows2_45 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 45)

/-- Stored row `46` of family `2`. -/
def energyRows2_46 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 46)

/-- Stored row `47` of family `2`. -/
def energyRows2_47 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 47)

/-- Stored row `48` of family `2`. -/
def energyRows2_48 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 48)

/-- Stored row `49` of family `2`. -/
def energyRows2_49 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 49)

/-- Stored row `50` of family `2`. -/
def energyRows2_50 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 50)

/-- Stored row `51` of family `2`. -/
def energyRows2_51 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 51)

/-- Stored row `52` of family `2`. -/
def energyRows2_52 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 52)

/-- Stored row `53` of family `2`. -/
def energyRows2_53 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 53)

/-- Stored row `54` of family `2`. -/
def energyRows2_54 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 54)

/-- Stored row `55` of family `2`. -/
def energyRows2_55 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 55)

/-- Stored row `56` of family `2`. -/
def energyRows2_56 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 56)

/-- Stored row `57` of family `2`. -/
def energyRows2_57 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 57)

/-- Stored row `58` of family `2`. -/
def energyRows2_58 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 58)

/-- Stored row `59` of family `2`. -/
def energyRows2_59 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 59)

/-- Stored row `60` of family `2`. -/
def energyRows2_60 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 60)

/-- Stored row `61` of family `2`. -/
def energyRows2_61 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 61)

/-- Stored row `62` of family `2`. -/
def energyRows2_62 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 62)

/-- Stored row `63` of family `2`. -/
def energyRows2_63 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 63)

/-- Stored row `64` of family `2`. -/
def energyRows2_64 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 64)

/-- Stored row `65` of family `2`. -/
def energyRows2_65 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 65)

/-- Stored row `66` of family `2`. -/
def energyRows2_66 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 66)

/-- Stored row `67` of family `2`. -/
def energyRows2_67 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 67)

/-- Stored row `68` of family `2`. -/
def energyRows2_68 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 68)

/-- Stored row `69` of family `2`. -/
def energyRows2_69 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 69)

/-- Stored row `70` of family `2`. -/
def energyRows2_70 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 70)

/-- Stored row `71` of family `2`. -/
def energyRows2_71 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 71)

/-- Stored row `72` of family `2`. -/
def energyRows2_72 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 72)

/-- Stored row `73` of family `2`. -/
def energyRows2_73 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 73)

/-- Stored row `74` of family `2`. -/
def energyRows2_74 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 74)

/-- Stored row `75` of family `2`. -/
def energyRows2_75 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 75)

/-- Stored row `76` of family `2`. -/
def energyRows2_76 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 76)

/-- Stored row `77` of family `2`. -/
def energyRows2_77 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 77)

/-- Stored row `78` of family `2`. -/
def energyRows2_78 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 78)

/-- Stored row `79` of family `2`. -/
def energyRows2_79 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 79)

/-- Stored row `80` of family `2`. -/
def energyRows2_80 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 80)

/-- Stored row `81` of family `2`. -/
def energyRows2_81 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 81)

/-- Stored row `82` of family `2`. -/
def energyRows2_82 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 82)

/-- Stored row `83` of family `2`. -/
def energyRows2_83 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 83)

/-- Stored row `84` of family `2`. -/
def energyRows2_84 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 84)

/-- Stored row `85` of family `2`. -/
def energyRows2_85 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 85)

/-- Stored row `86` of family `2`. -/
def energyRows2_86 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 86)

/-- Stored row `87` of family `2`. -/
def energyRows2_87 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 87)

/-- Stored row `88` of family `2`. -/
def energyRows2_88 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 88)

/-- Stored row `89` of family `2`. -/
def energyRows2_89 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 89)

/-- Stored row `90` of family `2`. -/
def energyRows2_90 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 90)

/-- Stored row `91` of family `2`. -/
def energyRows2_91 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 91)

/-- Stored row `92` of family `2`. -/
def energyRows2_92 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 92)

/-- Stored row `93` of family `2`. -/
def energyRows2_93 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 93)

/-- Stored row `94` of family `2`. -/
def energyRows2_94 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 94)

/-- Stored row `95` of family `2`. -/
def energyRows2_95 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 95)

/-- Stored row `96` of family `2`. -/
def energyRows2_96 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 96)

/-- Stored row `97` of family `2`. -/
def energyRows2_97 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 97)

/-- Stored row `98` of family `2`. -/
def energyRows2_98 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 98)

/-- Stored row `99` of family `2`. -/
def energyRows2_99 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 99)

/-- Stored row `100` of family `2`. -/
def energyRows2_100 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 100)

/-- Stored row `101` of family `2`. -/
def energyRows2_101 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 101)

/-- Stored row `102` of family `2`. -/
def energyRows2_102 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 102)

/-- Stored row `103` of family `2`. -/
def energyRows2_103 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 103)

/-- Stored row `104` of family `2`. -/
def energyRows2_104 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 104)

/-- Stored row `105` of family `2`. -/
def energyRows2_105 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 105)

/-- Stored row `106` of family `2`. -/
def energyRows2_106 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 106)

/-- Stored row `107` of family `2`. -/
def energyRows2_107 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 107)

/-- Stored row `108` of family `2`. -/
def energyRows2_108 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 108)

/-- Stored row `109` of family `2`. -/
def energyRows2_109 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 109)

/-- Stored row `110` of family `2`. -/
def energyRows2_110 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 110)

/-- Stored row `111` of family `2`. -/
def energyRows2_111 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 111)

/-- Stored row `112` of family `2`. -/
def energyRows2_112 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 112)

/-- Stored row `113` of family `2`. -/
def energyRows2_113 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 113)

/-- Stored row `114` of family `2`. -/
def energyRows2_114 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 114)

/-- Stored row `115` of family `2`. -/
def energyRows2_115 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 115)

/-- Stored row `116` of family `2`. -/
def energyRows2_116 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 116)

/-- Stored row `117` of family `2`. -/
def energyRows2_117 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 117)

/-- Stored row `118` of family `2`. -/
def energyRows2_118 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 118)

/-- Stored row `119` of family `2`. -/
def energyRows2_119 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 119)

/-- Stored row `120` of family `2`. -/
def energyRows2_120 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 120)

/-- Stored row `121` of family `2`. -/
def energyRows2_121 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 121)

/-- Stored row `122` of family `2`. -/
def energyRows2_122 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 122)

/-- Stored row `123` of family `2`. -/
def energyRows2_123 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 123)

/-- Stored row `124` of family `2`. -/
def energyRows2_124 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 124)

/-- Stored row `125` of family `2`. -/
def energyRows2_125 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 125)

/-- Stored row `126` of family `2`. -/
def energyRows2_126 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 126)

/-- Stored row `127` of family `2`. -/
def energyRows2_127 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 127)

/-- Stored row `128` of family `2`. -/
def energyRows2_128 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 128)

/-- Stored row `129` of family `2`. -/
def energyRows2_129 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 129)

/-- Stored row `130` of family `2`. -/
def energyRows2_130 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 130)

/-- Stored row `131` of family `2`. -/
def energyRows2_131 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 131)

/-- Stored row `132` of family `2`. -/
def energyRows2_132 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 132)

/-- Stored row `133` of family `2`. -/
def energyRows2_133 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 133)

/-- Stored row `134` of family `2`. -/
def energyRows2_134 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 134)

/-- Stored row `135` of family `2`. -/
def energyRows2_135 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 135)

/-- Stored row `136` of family `2`. -/
def energyRows2_136 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 136)

/-- Stored row `137` of family `2`. -/
def energyRows2_137 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 137)

/-- Stored row `138` of family `2`. -/
def energyRows2_138 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 138)

/-- Stored row `139` of family `2`. -/
def energyRows2_139 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 139)

/-- Stored row `140` of family `2`. -/
def energyRows2_140 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 140)

/-- Stored row `141` of family `2`. -/
def energyRows2_141 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 141)

/-- Stored row `142` of family `2`. -/
def energyRows2_142 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 142)

/-- Stored row `143` of family `2`. -/
def energyRows2_143 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 143)

/-- Stored row `144` of family `2`. -/
def energyRows2_144 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 144)

/-- Stored row `145` of family `2`. -/
def energyRows2_145 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 145)

/-- Stored row `146` of family `2`. -/
def energyRows2_146 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 146)

/-- Stored row `147` of family `2`. -/
def energyRows2_147 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 147)

/-- Stored row `148` of family `2`. -/
def energyRows2_148 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 148)

/-- Stored row `149` of family `2`. -/
def energyRows2_149 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 2 149)

/-- The stored row `l` of family `2`. -/
def energyRows2At (l : ℕ) : ℕ :=
  if l < 75 then
    if l < 37 then
      if l < 18 then
        if l < 9 then
          if l < 4 then
            if l < 2 then
              if l < 1 then
                energyRows2_0
              else
                energyRows2_1
            else
              if l < 3 then
                energyRows2_2
              else
                energyRows2_3
          else
            if l < 6 then
              if l < 5 then
                energyRows2_4
              else
                energyRows2_5
            else
              if l < 7 then
                energyRows2_6
              else
                if l < 8 then
                  energyRows2_7
                else
                  energyRows2_8
        else
          if l < 13 then
            if l < 11 then
              if l < 10 then
                energyRows2_9
              else
                energyRows2_10
            else
              if l < 12 then
                energyRows2_11
              else
                energyRows2_12
          else
            if l < 15 then
              if l < 14 then
                energyRows2_13
              else
                energyRows2_14
            else
              if l < 16 then
                energyRows2_15
              else
                if l < 17 then
                  energyRows2_16
                else
                  energyRows2_17
      else
        if l < 27 then
          if l < 22 then
            if l < 20 then
              if l < 19 then
                energyRows2_18
              else
                energyRows2_19
            else
              if l < 21 then
                energyRows2_20
              else
                energyRows2_21
          else
            if l < 24 then
              if l < 23 then
                energyRows2_22
              else
                energyRows2_23
            else
              if l < 25 then
                energyRows2_24
              else
                if l < 26 then
                  energyRows2_25
                else
                  energyRows2_26
        else
          if l < 32 then
            if l < 29 then
              if l < 28 then
                energyRows2_27
              else
                energyRows2_28
            else
              if l < 30 then
                energyRows2_29
              else
                if l < 31 then
                  energyRows2_30
                else
                  energyRows2_31
          else
            if l < 34 then
              if l < 33 then
                energyRows2_32
              else
                energyRows2_33
            else
              if l < 35 then
                energyRows2_34
              else
                if l < 36 then
                  energyRows2_35
                else
                  energyRows2_36
    else
      if l < 56 then
        if l < 46 then
          if l < 41 then
            if l < 39 then
              if l < 38 then
                energyRows2_37
              else
                energyRows2_38
            else
              if l < 40 then
                energyRows2_39
              else
                energyRows2_40
          else
            if l < 43 then
              if l < 42 then
                energyRows2_41
              else
                energyRows2_42
            else
              if l < 44 then
                energyRows2_43
              else
                if l < 45 then
                  energyRows2_44
                else
                  energyRows2_45
        else
          if l < 51 then
            if l < 48 then
              if l < 47 then
                energyRows2_46
              else
                energyRows2_47
            else
              if l < 49 then
                energyRows2_48
              else
                if l < 50 then
                  energyRows2_49
                else
                  energyRows2_50
          else
            if l < 53 then
              if l < 52 then
                energyRows2_51
              else
                energyRows2_52
            else
              if l < 54 then
                energyRows2_53
              else
                if l < 55 then
                  energyRows2_54
                else
                  energyRows2_55
      else
        if l < 65 then
          if l < 60 then
            if l < 58 then
              if l < 57 then
                energyRows2_56
              else
                energyRows2_57
            else
              if l < 59 then
                energyRows2_58
              else
                energyRows2_59
          else
            if l < 62 then
              if l < 61 then
                energyRows2_60
              else
                energyRows2_61
            else
              if l < 63 then
                energyRows2_62
              else
                if l < 64 then
                  energyRows2_63
                else
                  energyRows2_64
        else
          if l < 70 then
            if l < 67 then
              if l < 66 then
                energyRows2_65
              else
                energyRows2_66
            else
              if l < 68 then
                energyRows2_67
              else
                if l < 69 then
                  energyRows2_68
                else
                  energyRows2_69
          else
            if l < 72 then
              if l < 71 then
                energyRows2_70
              else
                energyRows2_71
            else
              if l < 73 then
                energyRows2_72
              else
                if l < 74 then
                  energyRows2_73
                else
                  energyRows2_74
  else
    if l < 112 then
      if l < 93 then
        if l < 84 then
          if l < 79 then
            if l < 77 then
              if l < 76 then
                energyRows2_75
              else
                energyRows2_76
            else
              if l < 78 then
                energyRows2_77
              else
                energyRows2_78
          else
            if l < 81 then
              if l < 80 then
                energyRows2_79
              else
                energyRows2_80
            else
              if l < 82 then
                energyRows2_81
              else
                if l < 83 then
                  energyRows2_82
                else
                  energyRows2_83
        else
          if l < 88 then
            if l < 86 then
              if l < 85 then
                energyRows2_84
              else
                energyRows2_85
            else
              if l < 87 then
                energyRows2_86
              else
                energyRows2_87
          else
            if l < 90 then
              if l < 89 then
                energyRows2_88
              else
                energyRows2_89
            else
              if l < 91 then
                energyRows2_90
              else
                if l < 92 then
                  energyRows2_91
                else
                  energyRows2_92
      else
        if l < 102 then
          if l < 97 then
            if l < 95 then
              if l < 94 then
                energyRows2_93
              else
                energyRows2_94
            else
              if l < 96 then
                energyRows2_95
              else
                energyRows2_96
          else
            if l < 99 then
              if l < 98 then
                energyRows2_97
              else
                energyRows2_98
            else
              if l < 100 then
                energyRows2_99
              else
                if l < 101 then
                  energyRows2_100
                else
                  energyRows2_101
        else
          if l < 107 then
            if l < 104 then
              if l < 103 then
                energyRows2_102
              else
                energyRows2_103
            else
              if l < 105 then
                energyRows2_104
              else
                if l < 106 then
                  energyRows2_105
                else
                  energyRows2_106
          else
            if l < 109 then
              if l < 108 then
                energyRows2_107
              else
                energyRows2_108
            else
              if l < 110 then
                energyRows2_109
              else
                if l < 111 then
                  energyRows2_110
                else
                  energyRows2_111
    else
      if l < 131 then
        if l < 121 then
          if l < 116 then
            if l < 114 then
              if l < 113 then
                energyRows2_112
              else
                energyRows2_113
            else
              if l < 115 then
                energyRows2_114
              else
                energyRows2_115
          else
            if l < 118 then
              if l < 117 then
                energyRows2_116
              else
                energyRows2_117
            else
              if l < 119 then
                energyRows2_118
              else
                if l < 120 then
                  energyRows2_119
                else
                  energyRows2_120
        else
          if l < 126 then
            if l < 123 then
              if l < 122 then
                energyRows2_121
              else
                energyRows2_122
            else
              if l < 124 then
                energyRows2_123
              else
                if l < 125 then
                  energyRows2_124
                else
                  energyRows2_125
          else
            if l < 128 then
              if l < 127 then
                energyRows2_126
              else
                energyRows2_127
            else
              if l < 129 then
                energyRows2_128
              else
                if l < 130 then
                  energyRows2_129
                else
                  energyRows2_130
      else
        if l < 140 then
          if l < 135 then
            if l < 133 then
              if l < 132 then
                energyRows2_131
              else
                energyRows2_132
            else
              if l < 134 then
                energyRows2_133
              else
                energyRows2_134
          else
            if l < 137 then
              if l < 136 then
                energyRows2_135
              else
                energyRows2_136
            else
              if l < 138 then
                energyRows2_137
              else
                if l < 139 then
                  energyRows2_138
                else
                  energyRows2_139
        else
          if l < 145 then
            if l < 142 then
              if l < 141 then
                energyRows2_140
              else
                energyRows2_141
            else
              if l < 143 then
                energyRows2_142
              else
                if l < 144 then
                  energyRows2_143
                else
                  energyRows2_144
          else
            if l < 147 then
              if l < 146 then
                energyRows2_145
              else
                energyRows2_146
            else
              if l < 148 then
                energyRows2_147
              else
                if l < 149 then
                  energyRows2_148
                else
                  energyRows2_149

end NavierStokes.Nonuniqueness.Determinant
