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
# Stored angular rows of the energy kernel, family 0

The 150 packed rows `energyRowPack 496 150 64 0 l`, `l < 150`, of the family `0` (601
slots of 496 bits), computed during elaboration, and their lookup `energyRows0At` by a balanced
tree of comparisons. `Certificates.EnergyRows0` compares them with their definition. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored row `0` of family `0`. -/
def energyRows0_0 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 0)

/-- Stored row `1` of family `0`. -/
def energyRows0_1 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 1)

/-- Stored row `2` of family `0`. -/
def energyRows0_2 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 2)

/-- Stored row `3` of family `0`. -/
def energyRows0_3 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 3)

/-- Stored row `4` of family `0`. -/
def energyRows0_4 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 4)

/-- Stored row `5` of family `0`. -/
def energyRows0_5 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 5)

/-- Stored row `6` of family `0`. -/
def energyRows0_6 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 6)

/-- Stored row `7` of family `0`. -/
def energyRows0_7 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 7)

/-- Stored row `8` of family `0`. -/
def energyRows0_8 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 8)

/-- Stored row `9` of family `0`. -/
def energyRows0_9 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 9)

/-- Stored row `10` of family `0`. -/
def energyRows0_10 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 10)

/-- Stored row `11` of family `0`. -/
def energyRows0_11 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 11)

/-- Stored row `12` of family `0`. -/
def energyRows0_12 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 12)

/-- Stored row `13` of family `0`. -/
def energyRows0_13 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 13)

/-- Stored row `14` of family `0`. -/
def energyRows0_14 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 14)

/-- Stored row `15` of family `0`. -/
def energyRows0_15 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 15)

/-- Stored row `16` of family `0`. -/
def energyRows0_16 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 16)

/-- Stored row `17` of family `0`. -/
def energyRows0_17 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 17)

/-- Stored row `18` of family `0`. -/
def energyRows0_18 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 18)

/-- Stored row `19` of family `0`. -/
def energyRows0_19 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 19)

/-- Stored row `20` of family `0`. -/
def energyRows0_20 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 20)

/-- Stored row `21` of family `0`. -/
def energyRows0_21 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 21)

/-- Stored row `22` of family `0`. -/
def energyRows0_22 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 22)

/-- Stored row `23` of family `0`. -/
def energyRows0_23 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 23)

/-- Stored row `24` of family `0`. -/
def energyRows0_24 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 24)

/-- Stored row `25` of family `0`. -/
def energyRows0_25 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 25)

/-- Stored row `26` of family `0`. -/
def energyRows0_26 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 26)

/-- Stored row `27` of family `0`. -/
def energyRows0_27 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 27)

/-- Stored row `28` of family `0`. -/
def energyRows0_28 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 28)

/-- Stored row `29` of family `0`. -/
def energyRows0_29 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 29)

/-- Stored row `30` of family `0`. -/
def energyRows0_30 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 30)

/-- Stored row `31` of family `0`. -/
def energyRows0_31 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 31)

/-- Stored row `32` of family `0`. -/
def energyRows0_32 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 32)

/-- Stored row `33` of family `0`. -/
def energyRows0_33 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 33)

/-- Stored row `34` of family `0`. -/
def energyRows0_34 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 34)

/-- Stored row `35` of family `0`. -/
def energyRows0_35 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 35)

/-- Stored row `36` of family `0`. -/
def energyRows0_36 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 36)

/-- Stored row `37` of family `0`. -/
def energyRows0_37 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 37)

/-- Stored row `38` of family `0`. -/
def energyRows0_38 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 38)

/-- Stored row `39` of family `0`. -/
def energyRows0_39 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 39)

/-- Stored row `40` of family `0`. -/
def energyRows0_40 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 40)

/-- Stored row `41` of family `0`. -/
def energyRows0_41 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 41)

/-- Stored row `42` of family `0`. -/
def energyRows0_42 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 42)

/-- Stored row `43` of family `0`. -/
def energyRows0_43 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 43)

/-- Stored row `44` of family `0`. -/
def energyRows0_44 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 44)

/-- Stored row `45` of family `0`. -/
def energyRows0_45 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 45)

/-- Stored row `46` of family `0`. -/
def energyRows0_46 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 46)

/-- Stored row `47` of family `0`. -/
def energyRows0_47 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 47)

/-- Stored row `48` of family `0`. -/
def energyRows0_48 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 48)

/-- Stored row `49` of family `0`. -/
def energyRows0_49 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 49)

/-- Stored row `50` of family `0`. -/
def energyRows0_50 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 50)

/-- Stored row `51` of family `0`. -/
def energyRows0_51 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 51)

/-- Stored row `52` of family `0`. -/
def energyRows0_52 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 52)

/-- Stored row `53` of family `0`. -/
def energyRows0_53 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 53)

/-- Stored row `54` of family `0`. -/
def energyRows0_54 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 54)

/-- Stored row `55` of family `0`. -/
def energyRows0_55 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 55)

/-- Stored row `56` of family `0`. -/
def energyRows0_56 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 56)

/-- Stored row `57` of family `0`. -/
def energyRows0_57 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 57)

/-- Stored row `58` of family `0`. -/
def energyRows0_58 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 58)

/-- Stored row `59` of family `0`. -/
def energyRows0_59 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 59)

/-- Stored row `60` of family `0`. -/
def energyRows0_60 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 60)

/-- Stored row `61` of family `0`. -/
def energyRows0_61 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 61)

/-- Stored row `62` of family `0`. -/
def energyRows0_62 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 62)

/-- Stored row `63` of family `0`. -/
def energyRows0_63 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 63)

/-- Stored row `64` of family `0`. -/
def energyRows0_64 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 64)

/-- Stored row `65` of family `0`. -/
def energyRows0_65 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 65)

/-- Stored row `66` of family `0`. -/
def energyRows0_66 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 66)

/-- Stored row `67` of family `0`. -/
def energyRows0_67 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 67)

/-- Stored row `68` of family `0`. -/
def energyRows0_68 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 68)

/-- Stored row `69` of family `0`. -/
def energyRows0_69 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 69)

/-- Stored row `70` of family `0`. -/
def energyRows0_70 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 70)

/-- Stored row `71` of family `0`. -/
def energyRows0_71 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 71)

/-- Stored row `72` of family `0`. -/
def energyRows0_72 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 72)

/-- Stored row `73` of family `0`. -/
def energyRows0_73 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 73)

/-- Stored row `74` of family `0`. -/
def energyRows0_74 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 74)

/-- Stored row `75` of family `0`. -/
def energyRows0_75 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 75)

/-- Stored row `76` of family `0`. -/
def energyRows0_76 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 76)

/-- Stored row `77` of family `0`. -/
def energyRows0_77 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 77)

/-- Stored row `78` of family `0`. -/
def energyRows0_78 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 78)

/-- Stored row `79` of family `0`. -/
def energyRows0_79 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 79)

/-- Stored row `80` of family `0`. -/
def energyRows0_80 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 80)

/-- Stored row `81` of family `0`. -/
def energyRows0_81 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 81)

/-- Stored row `82` of family `0`. -/
def energyRows0_82 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 82)

/-- Stored row `83` of family `0`. -/
def energyRows0_83 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 83)

/-- Stored row `84` of family `0`. -/
def energyRows0_84 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 84)

/-- Stored row `85` of family `0`. -/
def energyRows0_85 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 85)

/-- Stored row `86` of family `0`. -/
def energyRows0_86 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 86)

/-- Stored row `87` of family `0`. -/
def energyRows0_87 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 87)

/-- Stored row `88` of family `0`. -/
def energyRows0_88 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 88)

/-- Stored row `89` of family `0`. -/
def energyRows0_89 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 89)

/-- Stored row `90` of family `0`. -/
def energyRows0_90 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 90)

/-- Stored row `91` of family `0`. -/
def energyRows0_91 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 91)

/-- Stored row `92` of family `0`. -/
def energyRows0_92 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 92)

/-- Stored row `93` of family `0`. -/
def energyRows0_93 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 93)

/-- Stored row `94` of family `0`. -/
def energyRows0_94 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 94)

/-- Stored row `95` of family `0`. -/
def energyRows0_95 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 95)

/-- Stored row `96` of family `0`. -/
def energyRows0_96 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 96)

/-- Stored row `97` of family `0`. -/
def energyRows0_97 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 97)

/-- Stored row `98` of family `0`. -/
def energyRows0_98 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 98)

/-- Stored row `99` of family `0`. -/
def energyRows0_99 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 99)

/-- Stored row `100` of family `0`. -/
def energyRows0_100 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 100)

/-- Stored row `101` of family `0`. -/
def energyRows0_101 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 101)

/-- Stored row `102` of family `0`. -/
def energyRows0_102 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 102)

/-- Stored row `103` of family `0`. -/
def energyRows0_103 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 103)

/-- Stored row `104` of family `0`. -/
def energyRows0_104 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 104)

/-- Stored row `105` of family `0`. -/
def energyRows0_105 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 105)

/-- Stored row `106` of family `0`. -/
def energyRows0_106 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 106)

/-- Stored row `107` of family `0`. -/
def energyRows0_107 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 107)

/-- Stored row `108` of family `0`. -/
def energyRows0_108 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 108)

/-- Stored row `109` of family `0`. -/
def energyRows0_109 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 109)

/-- Stored row `110` of family `0`. -/
def energyRows0_110 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 110)

/-- Stored row `111` of family `0`. -/
def energyRows0_111 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 111)

/-- Stored row `112` of family `0`. -/
def energyRows0_112 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 112)

/-- Stored row `113` of family `0`. -/
def energyRows0_113 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 113)

/-- Stored row `114` of family `0`. -/
def energyRows0_114 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 114)

/-- Stored row `115` of family `0`. -/
def energyRows0_115 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 115)

/-- Stored row `116` of family `0`. -/
def energyRows0_116 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 116)

/-- Stored row `117` of family `0`. -/
def energyRows0_117 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 117)

/-- Stored row `118` of family `0`. -/
def energyRows0_118 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 118)

/-- Stored row `119` of family `0`. -/
def energyRows0_119 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 119)

/-- Stored row `120` of family `0`. -/
def energyRows0_120 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 120)

/-- Stored row `121` of family `0`. -/
def energyRows0_121 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 121)

/-- Stored row `122` of family `0`. -/
def energyRows0_122 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 122)

/-- Stored row `123` of family `0`. -/
def energyRows0_123 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 123)

/-- Stored row `124` of family `0`. -/
def energyRows0_124 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 124)

/-- Stored row `125` of family `0`. -/
def energyRows0_125 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 125)

/-- Stored row `126` of family `0`. -/
def energyRows0_126 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 126)

/-- Stored row `127` of family `0`. -/
def energyRows0_127 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 127)

/-- Stored row `128` of family `0`. -/
def energyRows0_128 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 128)

/-- Stored row `129` of family `0`. -/
def energyRows0_129 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 129)

/-- Stored row `130` of family `0`. -/
def energyRows0_130 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 130)

/-- Stored row `131` of family `0`. -/
def energyRows0_131 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 131)

/-- Stored row `132` of family `0`. -/
def energyRows0_132 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 132)

/-- Stored row `133` of family `0`. -/
def energyRows0_133 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 133)

/-- Stored row `134` of family `0`. -/
def energyRows0_134 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 134)

/-- Stored row `135` of family `0`. -/
def energyRows0_135 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 135)

/-- Stored row `136` of family `0`. -/
def energyRows0_136 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 136)

/-- Stored row `137` of family `0`. -/
def energyRows0_137 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 137)

/-- Stored row `138` of family `0`. -/
def energyRows0_138 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 138)

/-- Stored row `139` of family `0`. -/
def energyRows0_139 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 139)

/-- Stored row `140` of family `0`. -/
def energyRows0_140 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 140)

/-- Stored row `141` of family `0`. -/
def energyRows0_141 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 141)

/-- Stored row `142` of family `0`. -/
def energyRows0_142 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 142)

/-- Stored row `143` of family `0`. -/
def energyRows0_143 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 143)

/-- Stored row `144` of family `0`. -/
def energyRows0_144 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 144)

/-- Stored row `145` of family `0`. -/
def energyRows0_145 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 145)

/-- Stored row `146` of family `0`. -/
def energyRows0_146 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 146)

/-- Stored row `147` of family `0`. -/
def energyRows0_147 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 147)

/-- Stored row `148` of family `0`. -/
def energyRows0_148 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 148)

/-- Stored row `149` of family `0`. -/
def energyRows0_149 : ℕ :=
  nat_literal% (energyRowPack 496 150 64 0 149)

/-- The stored row `l` of family `0`. -/
def energyRows0At (l : ℕ) : ℕ :=
  if l < 75 then
    if l < 37 then
      if l < 18 then
        if l < 9 then
          if l < 4 then
            if l < 2 then
              if l < 1 then
                energyRows0_0
              else
                energyRows0_1
            else
              if l < 3 then
                energyRows0_2
              else
                energyRows0_3
          else
            if l < 6 then
              if l < 5 then
                energyRows0_4
              else
                energyRows0_5
            else
              if l < 7 then
                energyRows0_6
              else
                if l < 8 then
                  energyRows0_7
                else
                  energyRows0_8
        else
          if l < 13 then
            if l < 11 then
              if l < 10 then
                energyRows0_9
              else
                energyRows0_10
            else
              if l < 12 then
                energyRows0_11
              else
                energyRows0_12
          else
            if l < 15 then
              if l < 14 then
                energyRows0_13
              else
                energyRows0_14
            else
              if l < 16 then
                energyRows0_15
              else
                if l < 17 then
                  energyRows0_16
                else
                  energyRows0_17
      else
        if l < 27 then
          if l < 22 then
            if l < 20 then
              if l < 19 then
                energyRows0_18
              else
                energyRows0_19
            else
              if l < 21 then
                energyRows0_20
              else
                energyRows0_21
          else
            if l < 24 then
              if l < 23 then
                energyRows0_22
              else
                energyRows0_23
            else
              if l < 25 then
                energyRows0_24
              else
                if l < 26 then
                  energyRows0_25
                else
                  energyRows0_26
        else
          if l < 32 then
            if l < 29 then
              if l < 28 then
                energyRows0_27
              else
                energyRows0_28
            else
              if l < 30 then
                energyRows0_29
              else
                if l < 31 then
                  energyRows0_30
                else
                  energyRows0_31
          else
            if l < 34 then
              if l < 33 then
                energyRows0_32
              else
                energyRows0_33
            else
              if l < 35 then
                energyRows0_34
              else
                if l < 36 then
                  energyRows0_35
                else
                  energyRows0_36
    else
      if l < 56 then
        if l < 46 then
          if l < 41 then
            if l < 39 then
              if l < 38 then
                energyRows0_37
              else
                energyRows0_38
            else
              if l < 40 then
                energyRows0_39
              else
                energyRows0_40
          else
            if l < 43 then
              if l < 42 then
                energyRows0_41
              else
                energyRows0_42
            else
              if l < 44 then
                energyRows0_43
              else
                if l < 45 then
                  energyRows0_44
                else
                  energyRows0_45
        else
          if l < 51 then
            if l < 48 then
              if l < 47 then
                energyRows0_46
              else
                energyRows0_47
            else
              if l < 49 then
                energyRows0_48
              else
                if l < 50 then
                  energyRows0_49
                else
                  energyRows0_50
          else
            if l < 53 then
              if l < 52 then
                energyRows0_51
              else
                energyRows0_52
            else
              if l < 54 then
                energyRows0_53
              else
                if l < 55 then
                  energyRows0_54
                else
                  energyRows0_55
      else
        if l < 65 then
          if l < 60 then
            if l < 58 then
              if l < 57 then
                energyRows0_56
              else
                energyRows0_57
            else
              if l < 59 then
                energyRows0_58
              else
                energyRows0_59
          else
            if l < 62 then
              if l < 61 then
                energyRows0_60
              else
                energyRows0_61
            else
              if l < 63 then
                energyRows0_62
              else
                if l < 64 then
                  energyRows0_63
                else
                  energyRows0_64
        else
          if l < 70 then
            if l < 67 then
              if l < 66 then
                energyRows0_65
              else
                energyRows0_66
            else
              if l < 68 then
                energyRows0_67
              else
                if l < 69 then
                  energyRows0_68
                else
                  energyRows0_69
          else
            if l < 72 then
              if l < 71 then
                energyRows0_70
              else
                energyRows0_71
            else
              if l < 73 then
                energyRows0_72
              else
                if l < 74 then
                  energyRows0_73
                else
                  energyRows0_74
  else
    if l < 112 then
      if l < 93 then
        if l < 84 then
          if l < 79 then
            if l < 77 then
              if l < 76 then
                energyRows0_75
              else
                energyRows0_76
            else
              if l < 78 then
                energyRows0_77
              else
                energyRows0_78
          else
            if l < 81 then
              if l < 80 then
                energyRows0_79
              else
                energyRows0_80
            else
              if l < 82 then
                energyRows0_81
              else
                if l < 83 then
                  energyRows0_82
                else
                  energyRows0_83
        else
          if l < 88 then
            if l < 86 then
              if l < 85 then
                energyRows0_84
              else
                energyRows0_85
            else
              if l < 87 then
                energyRows0_86
              else
                energyRows0_87
          else
            if l < 90 then
              if l < 89 then
                energyRows0_88
              else
                energyRows0_89
            else
              if l < 91 then
                energyRows0_90
              else
                if l < 92 then
                  energyRows0_91
                else
                  energyRows0_92
      else
        if l < 102 then
          if l < 97 then
            if l < 95 then
              if l < 94 then
                energyRows0_93
              else
                energyRows0_94
            else
              if l < 96 then
                energyRows0_95
              else
                energyRows0_96
          else
            if l < 99 then
              if l < 98 then
                energyRows0_97
              else
                energyRows0_98
            else
              if l < 100 then
                energyRows0_99
              else
                if l < 101 then
                  energyRows0_100
                else
                  energyRows0_101
        else
          if l < 107 then
            if l < 104 then
              if l < 103 then
                energyRows0_102
              else
                energyRows0_103
            else
              if l < 105 then
                energyRows0_104
              else
                if l < 106 then
                  energyRows0_105
                else
                  energyRows0_106
          else
            if l < 109 then
              if l < 108 then
                energyRows0_107
              else
                energyRows0_108
            else
              if l < 110 then
                energyRows0_109
              else
                if l < 111 then
                  energyRows0_110
                else
                  energyRows0_111
    else
      if l < 131 then
        if l < 121 then
          if l < 116 then
            if l < 114 then
              if l < 113 then
                energyRows0_112
              else
                energyRows0_113
            else
              if l < 115 then
                energyRows0_114
              else
                energyRows0_115
          else
            if l < 118 then
              if l < 117 then
                energyRows0_116
              else
                energyRows0_117
            else
              if l < 119 then
                energyRows0_118
              else
                if l < 120 then
                  energyRows0_119
                else
                  energyRows0_120
        else
          if l < 126 then
            if l < 123 then
              if l < 122 then
                energyRows0_121
              else
                energyRows0_122
            else
              if l < 124 then
                energyRows0_123
              else
                if l < 125 then
                  energyRows0_124
                else
                  energyRows0_125
          else
            if l < 128 then
              if l < 127 then
                energyRows0_126
              else
                energyRows0_127
            else
              if l < 129 then
                energyRows0_128
              else
                if l < 130 then
                  energyRows0_129
                else
                  energyRows0_130
      else
        if l < 140 then
          if l < 135 then
            if l < 133 then
              if l < 132 then
                energyRows0_131
              else
                energyRows0_132
            else
              if l < 134 then
                energyRows0_133
              else
                energyRows0_134
          else
            if l < 137 then
              if l < 136 then
                energyRows0_135
              else
                energyRows0_136
            else
              if l < 138 then
                energyRows0_137
              else
                if l < 139 then
                  energyRows0_138
                else
                  energyRows0_139
        else
          if l < 145 then
            if l < 142 then
              if l < 141 then
                energyRows0_140
              else
                energyRows0_141
            else
              if l < 143 then
                energyRows0_142
              else
                if l < 144 then
                  energyRows0_143
                else
                  energyRows0_144
          else
            if l < 147 then
              if l < 146 then
                energyRows0_145
              else
                energyRows0_146
            else
              if l < 148 then
                energyRows0_147
              else
                if l < 149 then
                  energyRows0_148
                else
                  energyRows0_149

end NavierStokes.Nonuniqueness.Determinant
