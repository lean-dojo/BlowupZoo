/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.NatLiteralPrivate
public import Mathlib.Data.Nat.Notation
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Private compiled producers used by nat_literal_priv% while elaborating these tables.
import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualPressureData -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualPressureData -- shake: keep
import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.Family -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.Family -- shake: keep

/-!
# Stored pressure rows of the residual kernel, rows 0 to 99

The packed pressure rows `Shifted.pressFast Shifted.Zero.family m`, `0 ≤ m < 100`, of the 25 stored
odd fields (slot `150 a + l` of 128 bits), computed during elaboration. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored pressure row `0`. -/
def pressData_0 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 0)

/-- Stored pressure row `1`. -/
def pressData_1 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 1)

/-- Stored pressure row `2`. -/
def pressData_2 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 2)

/-- Stored pressure row `3`. -/
def pressData_3 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 3)

/-- Stored pressure row `4`. -/
def pressData_4 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 4)

/-- Stored pressure row `5`. -/
def pressData_5 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 5)

/-- Stored pressure row `6`. -/
def pressData_6 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 6)

/-- Stored pressure row `7`. -/
def pressData_7 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 7)

/-- Stored pressure row `8`. -/
def pressData_8 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 8)

/-- Stored pressure row `9`. -/
def pressData_9 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 9)

/-- Stored pressure row `10`. -/
def pressData_10 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 10)

/-- Stored pressure row `11`. -/
def pressData_11 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 11)

/-- Stored pressure row `12`. -/
def pressData_12 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 12)

/-- Stored pressure row `13`. -/
def pressData_13 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 13)

/-- Stored pressure row `14`. -/
def pressData_14 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 14)

/-- Stored pressure row `15`. -/
def pressData_15 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 15)

/-- Stored pressure row `16`. -/
def pressData_16 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 16)

/-- Stored pressure row `17`. -/
def pressData_17 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 17)

/-- Stored pressure row `18`. -/
def pressData_18 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 18)

/-- Stored pressure row `19`. -/
def pressData_19 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 19)

/-- Stored pressure row `20`. -/
def pressData_20 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 20)

/-- Stored pressure row `21`. -/
def pressData_21 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 21)

/-- Stored pressure row `22`. -/
def pressData_22 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 22)

/-- Stored pressure row `23`. -/
def pressData_23 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 23)

/-- Stored pressure row `24`. -/
def pressData_24 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 24)

/-- Stored pressure row `25`. -/
def pressData_25 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 25)

/-- Stored pressure row `26`. -/
def pressData_26 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 26)

/-- Stored pressure row `27`. -/
def pressData_27 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 27)

/-- Stored pressure row `28`. -/
def pressData_28 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 28)

/-- Stored pressure row `29`. -/
def pressData_29 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 29)

/-- Stored pressure row `30`. -/
def pressData_30 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 30)

/-- Stored pressure row `31`. -/
def pressData_31 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 31)

/-- Stored pressure row `32`. -/
def pressData_32 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 32)

/-- Stored pressure row `33`. -/
def pressData_33 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 33)

/-- Stored pressure row `34`. -/
def pressData_34 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 34)

/-- Stored pressure row `35`. -/
def pressData_35 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 35)

/-- Stored pressure row `36`. -/
def pressData_36 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 36)

/-- Stored pressure row `37`. -/
def pressData_37 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 37)

/-- Stored pressure row `38`. -/
def pressData_38 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 38)

/-- Stored pressure row `39`. -/
def pressData_39 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 39)

/-- Stored pressure row `40`. -/
def pressData_40 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 40)

/-- Stored pressure row `41`. -/
def pressData_41 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 41)

/-- Stored pressure row `42`. -/
def pressData_42 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 42)

/-- Stored pressure row `43`. -/
def pressData_43 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 43)

/-- Stored pressure row `44`. -/
def pressData_44 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 44)

/-- Stored pressure row `45`. -/
def pressData_45 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 45)

/-- Stored pressure row `46`. -/
def pressData_46 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 46)

/-- Stored pressure row `47`. -/
def pressData_47 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 47)

/-- Stored pressure row `48`. -/
def pressData_48 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 48)

/-- Stored pressure row `49`. -/
def pressData_49 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 49)

/-- Stored pressure row `50`. -/
def pressData_50 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 50)

/-- Stored pressure row `51`. -/
def pressData_51 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 51)

/-- Stored pressure row `52`. -/
def pressData_52 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 52)

/-- Stored pressure row `53`. -/
def pressData_53 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 53)

/-- Stored pressure row `54`. -/
def pressData_54 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 54)

/-- Stored pressure row `55`. -/
def pressData_55 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 55)

/-- Stored pressure row `56`. -/
def pressData_56 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 56)

/-- Stored pressure row `57`. -/
def pressData_57 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 57)

/-- Stored pressure row `58`. -/
def pressData_58 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 58)

/-- Stored pressure row `59`. -/
def pressData_59 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 59)

/-- Stored pressure row `60`. -/
def pressData_60 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 60)

/-- Stored pressure row `61`. -/
def pressData_61 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 61)

/-- Stored pressure row `62`. -/
def pressData_62 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 62)

/-- Stored pressure row `63`. -/
def pressData_63 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 63)

/-- Stored pressure row `64`. -/
def pressData_64 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 64)

/-- Stored pressure row `65`. -/
def pressData_65 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 65)

/-- Stored pressure row `66`. -/
def pressData_66 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 66)

/-- Stored pressure row `67`. -/
def pressData_67 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 67)

/-- Stored pressure row `68`. -/
def pressData_68 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 68)

/-- Stored pressure row `69`. -/
def pressData_69 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 69)

/-- Stored pressure row `70`. -/
def pressData_70 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 70)

/-- Stored pressure row `71`. -/
def pressData_71 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 71)

/-- Stored pressure row `72`. -/
def pressData_72 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 72)

/-- Stored pressure row `73`. -/
def pressData_73 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 73)

/-- Stored pressure row `74`. -/
def pressData_74 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 74)

/-- Stored pressure row `75`. -/
def pressData_75 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 75)

/-- Stored pressure row `76`. -/
def pressData_76 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 76)

/-- Stored pressure row `77`. -/
def pressData_77 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 77)

/-- Stored pressure row `78`. -/
def pressData_78 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 78)

/-- Stored pressure row `79`. -/
def pressData_79 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 79)

/-- Stored pressure row `80`. -/
def pressData_80 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 80)

/-- Stored pressure row `81`. -/
def pressData_81 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 81)

/-- Stored pressure row `82`. -/
def pressData_82 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 82)

/-- Stored pressure row `83`. -/
def pressData_83 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 83)

/-- Stored pressure row `84`. -/
def pressData_84 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 84)

/-- Stored pressure row `85`. -/
def pressData_85 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 85)

/-- Stored pressure row `86`. -/
def pressData_86 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 86)

/-- Stored pressure row `87`. -/
def pressData_87 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 87)

/-- Stored pressure row `88`. -/
def pressData_88 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 88)

/-- Stored pressure row `89`. -/
def pressData_89 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 89)

/-- Stored pressure row `90`. -/
def pressData_90 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 90)

/-- Stored pressure row `91`. -/
def pressData_91 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 91)

/-- Stored pressure row `92`. -/
def pressData_92 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 92)

/-- Stored pressure row `93`. -/
def pressData_93 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 93)

/-- Stored pressure row `94`. -/
def pressData_94 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 94)

/-- Stored pressure row `95`. -/
def pressData_95 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 95)

/-- Stored pressure row `96`. -/
def pressData_96 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 96)

/-- Stored pressure row `97`. -/
def pressData_97 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 97)

/-- Stored pressure row `98`. -/
def pressData_98 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 98)

/-- Stored pressure row `99`. -/
def pressData_99 : ℕ :=
  nat_literal_priv% (Shifted.pressFast Shifted.Zero.family 99)

end NavierStokes.Nonuniqueness.Determinant
