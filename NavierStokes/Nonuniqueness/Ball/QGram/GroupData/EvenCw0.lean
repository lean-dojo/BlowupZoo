/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.SectorData
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.SectorData

/-!
# Group rows of the even sector, part 0

The group rows `groupCwRow evenCw 20 19 start size` of the even mode groups
0 to 9 as biased natural literals computed during elaboration, each
checked by the kernel.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The group row of even group `0` (modes `0`, …, `30`) plus the bias. -/
def evenCwLit0 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 0 31) (zBias 256 (20 * 31))))

/-- The stored even group `0` (kind `meridional`, degree `2`, modes `0 ≤ k < 31`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 31)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit0_eq :
    (evenCwLit0 : ℤ) = Int.add (groupCwRow evenCw 20 19 0 31) (zBias 256 (20 * 31)) := by
  decide +kernel

/-- The group row of even group `1` (modes `31`, …, `60`) plus the bias. -/
def evenCwLit1 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 31 30) (zBias 256 (20 * 30))))

/-- The stored even group `1` (kind `meridional`, degree `4`, modes `31 ≤ k < 61`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 30)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit1_eq :
    (evenCwLit1 : ℤ) = Int.add (groupCwRow evenCw 20 19 31 30) (zBias 256 (20 * 30)) := by
  decide +kernel

/-- The group row of even group `2` (modes `61`, …, `89`) plus the bias. -/
def evenCwLit2 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 61 29) (zBias 256 (20 * 29))))

/-- The stored even group `2` (kind `meridional`, degree `6`, modes `61 ≤ k < 90`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 29)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit2_eq :
    (evenCwLit2 : ℤ) = Int.add (groupCwRow evenCw 20 19 61 29) (zBias 256 (20 * 29)) := by
  decide +kernel

/-- The group row of even group `3` (modes `90`, …, `117`) plus the bias. -/
def evenCwLit3 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 90 28) (zBias 256 (20 * 28))))

/-- The stored even group `3` (kind `meridional`, degree `8`, modes `90 ≤ k < 118`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 28)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit3_eq :
    (evenCwLit3 : ℤ) = Int.add (groupCwRow evenCw 20 19 90 28) (zBias 256 (20 * 28)) := by
  decide +kernel

/-- The group row of even group `4` (modes `118`, …, `145`) plus the bias. -/
def evenCwLit4 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 118 28) (zBias 256 (20 * 28))))

/-- The stored even group `4` (kind `meridional`, degree `10`, modes `118 ≤ k < 146`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 28)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit4_eq :
    (evenCwLit4 : ℤ) = Int.add (groupCwRow evenCw 20 19 118 28) (zBias 256 (20 * 28)) := by
  decide +kernel

/-- The group row of even group `5` (modes `146`, …, `172`) plus the bias. -/
def evenCwLit5 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 146 27) (zBias 256 (20 * 27))))

/-- The stored even group `5` (kind `meridional`, degree `12`, modes `146 ≤ k < 173`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 27)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit5_eq :
    (evenCwLit5 : ℤ) = Int.add (groupCwRow evenCw 20 19 146 27) (zBias 256 (20 * 27)) := by
  decide +kernel

/-- The group row of even group `6` (modes `173`, …, `198`) plus the bias. -/
def evenCwLit6 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 173 26) (zBias 256 (20 * 26))))

/-- The stored even group `6` (kind `meridional`, degree `14`, modes `173 ≤ k < 199`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 26)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit6_eq :
    (evenCwLit6 : ℤ) = Int.add (groupCwRow evenCw 20 19 173 26) (zBias 256 (20 * 26)) := by
  decide +kernel

/-- The group row of even group `7` (modes `199`, …, `223`) plus the bias. -/
def evenCwLit7 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 199 25) (zBias 256 (20 * 25))))

/-- The stored even group `7` (kind `meridional`, degree `16`, modes `199 ≤ k < 224`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 25)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit7_eq :
    (evenCwLit7 : ℤ) = Int.add (groupCwRow evenCw 20 19 199 25) (zBias 256 (20 * 25)) := by
  decide +kernel

/-- The group row of even group `8` (modes `224`, …, `247`) plus the bias. -/
def evenCwLit8 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 224 24) (zBias 256 (20 * 24))))

/-- The stored even group `8` (kind `meridional`, degree `18`, modes `224 ≤ k < 248`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 24)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit8_eq :
    (evenCwLit8 : ℤ) = Int.add (groupCwRow evenCw 20 19 224 24) (zBias 256 (20 * 24)) := by
  decide +kernel

/-- The group row of even group `9` (modes `248`, …, `270`) plus the bias. -/
def evenCwLit9 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 248 23) (zBias 256 (20 * 23))))

/-- The stored even group `9` (kind `meridional`, degree `20`, modes `248 ≤ k < 271`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 23)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit9_eq :
    (evenCwLit9 : ℤ) = Int.add (groupCwRow evenCw 20 19 248 23) (zBias 256 (20 * 23)) := by
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
