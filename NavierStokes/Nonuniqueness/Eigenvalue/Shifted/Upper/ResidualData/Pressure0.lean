/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualPressureData
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.Family
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualPressureData -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.Family -- shake: keep

/-!
# Pressure rows of the upper family, rows 0 to 99

The packed pressure rows `pressFast family m`, `0 ≤ m < 100`, of the shifted fields of the upper
endpoint (slot `150 a + l` of 128 bits), computed during elaboration. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

/-- Pressure row `0`. -/
def pressureRow_0 : ℕ :=
  nat_literal% (pressFast family 0)

/-- Pressure row `1`. -/
def pressureRow_1 : ℕ :=
  nat_literal% (pressFast family 1)

/-- Pressure row `2`. -/
def pressureRow_2 : ℕ :=
  nat_literal% (pressFast family 2)

/-- Pressure row `3`. -/
def pressureRow_3 : ℕ :=
  nat_literal% (pressFast family 3)

/-- Pressure row `4`. -/
def pressureRow_4 : ℕ :=
  nat_literal% (pressFast family 4)

/-- Pressure row `5`. -/
def pressureRow_5 : ℕ :=
  nat_literal% (pressFast family 5)

/-- Pressure row `6`. -/
def pressureRow_6 : ℕ :=
  nat_literal% (pressFast family 6)

/-- Pressure row `7`. -/
def pressureRow_7 : ℕ :=
  nat_literal% (pressFast family 7)

/-- Pressure row `8`. -/
def pressureRow_8 : ℕ :=
  nat_literal% (pressFast family 8)

/-- Pressure row `9`. -/
def pressureRow_9 : ℕ :=
  nat_literal% (pressFast family 9)

/-- Pressure row `10`. -/
def pressureRow_10 : ℕ :=
  nat_literal% (pressFast family 10)

/-- Pressure row `11`. -/
def pressureRow_11 : ℕ :=
  nat_literal% (pressFast family 11)

/-- Pressure row `12`. -/
def pressureRow_12 : ℕ :=
  nat_literal% (pressFast family 12)

/-- Pressure row `13`. -/
def pressureRow_13 : ℕ :=
  nat_literal% (pressFast family 13)

/-- Pressure row `14`. -/
def pressureRow_14 : ℕ :=
  nat_literal% (pressFast family 14)

/-- Pressure row `15`. -/
def pressureRow_15 : ℕ :=
  nat_literal% (pressFast family 15)

/-- Pressure row `16`. -/
def pressureRow_16 : ℕ :=
  nat_literal% (pressFast family 16)

/-- Pressure row `17`. -/
def pressureRow_17 : ℕ :=
  nat_literal% (pressFast family 17)

/-- Pressure row `18`. -/
def pressureRow_18 : ℕ :=
  nat_literal% (pressFast family 18)

/-- Pressure row `19`. -/
def pressureRow_19 : ℕ :=
  nat_literal% (pressFast family 19)

/-- Pressure row `20`. -/
def pressureRow_20 : ℕ :=
  nat_literal% (pressFast family 20)

/-- Pressure row `21`. -/
def pressureRow_21 : ℕ :=
  nat_literal% (pressFast family 21)

/-- Pressure row `22`. -/
def pressureRow_22 : ℕ :=
  nat_literal% (pressFast family 22)

/-- Pressure row `23`. -/
def pressureRow_23 : ℕ :=
  nat_literal% (pressFast family 23)

/-- Pressure row `24`. -/
def pressureRow_24 : ℕ :=
  nat_literal% (pressFast family 24)

/-- Pressure row `25`. -/
def pressureRow_25 : ℕ :=
  nat_literal% (pressFast family 25)

/-- Pressure row `26`. -/
def pressureRow_26 : ℕ :=
  nat_literal% (pressFast family 26)

/-- Pressure row `27`. -/
def pressureRow_27 : ℕ :=
  nat_literal% (pressFast family 27)

/-- Pressure row `28`. -/
def pressureRow_28 : ℕ :=
  nat_literal% (pressFast family 28)

/-- Pressure row `29`. -/
def pressureRow_29 : ℕ :=
  nat_literal% (pressFast family 29)

/-- Pressure row `30`. -/
def pressureRow_30 : ℕ :=
  nat_literal% (pressFast family 30)

/-- Pressure row `31`. -/
def pressureRow_31 : ℕ :=
  nat_literal% (pressFast family 31)

/-- Pressure row `32`. -/
def pressureRow_32 : ℕ :=
  nat_literal% (pressFast family 32)

/-- Pressure row `33`. -/
def pressureRow_33 : ℕ :=
  nat_literal% (pressFast family 33)

/-- Pressure row `34`. -/
def pressureRow_34 : ℕ :=
  nat_literal% (pressFast family 34)

/-- Pressure row `35`. -/
def pressureRow_35 : ℕ :=
  nat_literal% (pressFast family 35)

/-- Pressure row `36`. -/
def pressureRow_36 : ℕ :=
  nat_literal% (pressFast family 36)

/-- Pressure row `37`. -/
def pressureRow_37 : ℕ :=
  nat_literal% (pressFast family 37)

/-- Pressure row `38`. -/
def pressureRow_38 : ℕ :=
  nat_literal% (pressFast family 38)

/-- Pressure row `39`. -/
def pressureRow_39 : ℕ :=
  nat_literal% (pressFast family 39)

/-- Pressure row `40`. -/
def pressureRow_40 : ℕ :=
  nat_literal% (pressFast family 40)

/-- Pressure row `41`. -/
def pressureRow_41 : ℕ :=
  nat_literal% (pressFast family 41)

/-- Pressure row `42`. -/
def pressureRow_42 : ℕ :=
  nat_literal% (pressFast family 42)

/-- Pressure row `43`. -/
def pressureRow_43 : ℕ :=
  nat_literal% (pressFast family 43)

/-- Pressure row `44`. -/
def pressureRow_44 : ℕ :=
  nat_literal% (pressFast family 44)

/-- Pressure row `45`. -/
def pressureRow_45 : ℕ :=
  nat_literal% (pressFast family 45)

/-- Pressure row `46`. -/
def pressureRow_46 : ℕ :=
  nat_literal% (pressFast family 46)

/-- Pressure row `47`. -/
def pressureRow_47 : ℕ :=
  nat_literal% (pressFast family 47)

/-- Pressure row `48`. -/
def pressureRow_48 : ℕ :=
  nat_literal% (pressFast family 48)

/-- Pressure row `49`. -/
def pressureRow_49 : ℕ :=
  nat_literal% (pressFast family 49)

/-- Pressure row `50`. -/
def pressureRow_50 : ℕ :=
  nat_literal% (pressFast family 50)

/-- Pressure row `51`. -/
def pressureRow_51 : ℕ :=
  nat_literal% (pressFast family 51)

/-- Pressure row `52`. -/
def pressureRow_52 : ℕ :=
  nat_literal% (pressFast family 52)

/-- Pressure row `53`. -/
def pressureRow_53 : ℕ :=
  nat_literal% (pressFast family 53)

/-- Pressure row `54`. -/
def pressureRow_54 : ℕ :=
  nat_literal% (pressFast family 54)

/-- Pressure row `55`. -/
def pressureRow_55 : ℕ :=
  nat_literal% (pressFast family 55)

/-- Pressure row `56`. -/
def pressureRow_56 : ℕ :=
  nat_literal% (pressFast family 56)

/-- Pressure row `57`. -/
def pressureRow_57 : ℕ :=
  nat_literal% (pressFast family 57)

/-- Pressure row `58`. -/
def pressureRow_58 : ℕ :=
  nat_literal% (pressFast family 58)

/-- Pressure row `59`. -/
def pressureRow_59 : ℕ :=
  nat_literal% (pressFast family 59)

/-- Pressure row `60`. -/
def pressureRow_60 : ℕ :=
  nat_literal% (pressFast family 60)

/-- Pressure row `61`. -/
def pressureRow_61 : ℕ :=
  nat_literal% (pressFast family 61)

/-- Pressure row `62`. -/
def pressureRow_62 : ℕ :=
  nat_literal% (pressFast family 62)

/-- Pressure row `63`. -/
def pressureRow_63 : ℕ :=
  nat_literal% (pressFast family 63)

/-- Pressure row `64`. -/
def pressureRow_64 : ℕ :=
  nat_literal% (pressFast family 64)

/-- Pressure row `65`. -/
def pressureRow_65 : ℕ :=
  nat_literal% (pressFast family 65)

/-- Pressure row `66`. -/
def pressureRow_66 : ℕ :=
  nat_literal% (pressFast family 66)

/-- Pressure row `67`. -/
def pressureRow_67 : ℕ :=
  nat_literal% (pressFast family 67)

/-- Pressure row `68`. -/
def pressureRow_68 : ℕ :=
  nat_literal% (pressFast family 68)

/-- Pressure row `69`. -/
def pressureRow_69 : ℕ :=
  nat_literal% (pressFast family 69)

/-- Pressure row `70`. -/
def pressureRow_70 : ℕ :=
  nat_literal% (pressFast family 70)

/-- Pressure row `71`. -/
def pressureRow_71 : ℕ :=
  nat_literal% (pressFast family 71)

/-- Pressure row `72`. -/
def pressureRow_72 : ℕ :=
  nat_literal% (pressFast family 72)

/-- Pressure row `73`. -/
def pressureRow_73 : ℕ :=
  nat_literal% (pressFast family 73)

/-- Pressure row `74`. -/
def pressureRow_74 : ℕ :=
  nat_literal% (pressFast family 74)

/-- Pressure row `75`. -/
def pressureRow_75 : ℕ :=
  nat_literal% (pressFast family 75)

/-- Pressure row `76`. -/
def pressureRow_76 : ℕ :=
  nat_literal% (pressFast family 76)

/-- Pressure row `77`. -/
def pressureRow_77 : ℕ :=
  nat_literal% (pressFast family 77)

/-- Pressure row `78`. -/
def pressureRow_78 : ℕ :=
  nat_literal% (pressFast family 78)

/-- Pressure row `79`. -/
def pressureRow_79 : ℕ :=
  nat_literal% (pressFast family 79)

/-- Pressure row `80`. -/
def pressureRow_80 : ℕ :=
  nat_literal% (pressFast family 80)

/-- Pressure row `81`. -/
def pressureRow_81 : ℕ :=
  nat_literal% (pressFast family 81)

/-- Pressure row `82`. -/
def pressureRow_82 : ℕ :=
  nat_literal% (pressFast family 82)

/-- Pressure row `83`. -/
def pressureRow_83 : ℕ :=
  nat_literal% (pressFast family 83)

/-- Pressure row `84`. -/
def pressureRow_84 : ℕ :=
  nat_literal% (pressFast family 84)

/-- Pressure row `85`. -/
def pressureRow_85 : ℕ :=
  nat_literal% (pressFast family 85)

/-- Pressure row `86`. -/
def pressureRow_86 : ℕ :=
  nat_literal% (pressFast family 86)

/-- Pressure row `87`. -/
def pressureRow_87 : ℕ :=
  nat_literal% (pressFast family 87)

/-- Pressure row `88`. -/
def pressureRow_88 : ℕ :=
  nat_literal% (pressFast family 88)

/-- Pressure row `89`. -/
def pressureRow_89 : ℕ :=
  nat_literal% (pressFast family 89)

/-- Pressure row `90`. -/
def pressureRow_90 : ℕ :=
  nat_literal% (pressFast family 90)

/-- Pressure row `91`. -/
def pressureRow_91 : ℕ :=
  nat_literal% (pressFast family 91)

/-- Pressure row `92`. -/
def pressureRow_92 : ℕ :=
  nat_literal% (pressFast family 92)

/-- Pressure row `93`. -/
def pressureRow_93 : ℕ :=
  nat_literal% (pressFast family 93)

/-- Pressure row `94`. -/
def pressureRow_94 : ℕ :=
  nat_literal% (pressFast family 94)

/-- Pressure row `95`. -/
def pressureRow_95 : ℕ :=
  nat_literal% (pressFast family 95)

/-- Pressure row `96`. -/
def pressureRow_96 : ℕ :=
  nat_literal% (pressFast family 96)

/-- Pressure row `97`. -/
def pressureRow_97 : ℕ :=
  nat_literal% (pressFast family 97)

/-- Pressure row `98`. -/
def pressureRow_98 : ℕ :=
  nat_literal% (pressFast family 98)

/-- Pressure row `99`. -/
def pressureRow_99 : ℕ :=
  nat_literal% (pressFast family 99)

end NavierStokes.Nonuniqueness.Shifted.Upper
