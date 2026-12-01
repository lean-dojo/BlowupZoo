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
# Group rows of the odd sector, part 0

The group rows `groupCwRow oddCw 25 25 start size` of the odd mode groups
0 to 8 as biased natural literals computed during elaboration, each
checked by the kernel.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The group row of odd group `0` (modes `0`, …, `31`) plus the bias. -/
def oddCwLit0 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 0 32) (zBias 256 (25 * 32))))

/-- The stored odd group `0` (kind `meridional`, degree `1`, modes `0 ≤ k < 32`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 32)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit0_eq :
    (oddCwLit0 : ℤ) = Int.add (groupCwRow oddCw 25 25 0 32) (zBias 256 (25 * 32)) := by
  decide +kernel

/-- The group row of odd group `1` (modes `32`, …, `62`) plus the bias. -/
def oddCwLit1 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 32 31) (zBias 256 (25 * 31))))

/-- The stored odd group `1` (kind `meridional`, degree `3`, modes `32 ≤ k < 63`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 31)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit1_eq :
    (oddCwLit1 : ℤ) = Int.add (groupCwRow oddCw 25 25 32 31) (zBias 256 (25 * 31)) := by
  decide +kernel

/-- The group row of odd group `2` (modes `63`, …, `92`) plus the bias. -/
def oddCwLit2 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 63 30) (zBias 256 (25 * 30))))

/-- The stored odd group `2` (kind `meridional`, degree `5`, modes `63 ≤ k < 93`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 30)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit2_eq :
    (oddCwLit2 : ℤ) = Int.add (groupCwRow oddCw 25 25 63 30) (zBias 256 (25 * 30)) := by
  decide +kernel

/-- The group row of odd group `3` (modes `93`, …, `121`) plus the bias. -/
def oddCwLit3 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 93 29) (zBias 256 (25 * 29))))

/-- The stored odd group `3` (kind `meridional`, degree `7`, modes `93 ≤ k < 122`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 29)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit3_eq :
    (oddCwLit3 : ℤ) = Int.add (groupCwRow oddCw 25 25 93 29) (zBias 256 (25 * 29)) := by
  decide +kernel

/-- The group row of odd group `4` (modes `122`, …, `149`) plus the bias. -/
def oddCwLit4 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 122 28) (zBias 256 (25 * 28))))

/-- The stored odd group `4` (kind `meridional`, degree `9`, modes `122 ≤ k < 150`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 28)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit4_eq :
    (oddCwLit4 : ℤ) = Int.add (groupCwRow oddCw 25 25 122 28) (zBias 256 (25 * 28)) := by
  decide +kernel

/-- The group row of odd group `5` (modes `150`, …, `176`) plus the bias. -/
def oddCwLit5 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 150 27) (zBias 256 (25 * 27))))

/-- The stored odd group `5` (kind `meridional`, degree `11`, modes `150 ≤ k < 177`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 27)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit5_eq :
    (oddCwLit5 : ℤ) = Int.add (groupCwRow oddCw 25 25 150 27) (zBias 256 (25 * 27)) := by
  decide +kernel

/-- The group row of odd group `6` (modes `177`, …, `202`) plus the bias. -/
def oddCwLit6 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 177 26) (zBias 256 (25 * 26))))

/-- The stored odd group `6` (kind `meridional`, degree `13`, modes `177 ≤ k < 203`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 26)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit6_eq :
    (oddCwLit6 : ℤ) = Int.add (groupCwRow oddCw 25 25 177 26) (zBias 256 (25 * 26)) := by
  decide +kernel

/-- The group row of odd group `7` (modes `203`, …, `227`) plus the bias. -/
def oddCwLit7 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 203 25) (zBias 256 (25 * 25))))

/-- The stored odd group `7` (kind `meridional`, degree `15`, modes `203 ≤ k < 228`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 25)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit7_eq :
    (oddCwLit7 : ℤ) = Int.add (groupCwRow oddCw 25 25 203 25) (zBias 256 (25 * 25)) := by
  decide +kernel

/-- The group row of odd group `8` (modes `228`, …, `251`) plus the bias. -/
def oddCwLit8 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 228 24) (zBias 256 (25 * 24))))

/-- The stored odd group `8` (kind `meridional`, degree `17`, modes `228 ≤ k < 252`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 24)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit8_eq :
    (oddCwLit8 : ℤ) = Int.add (groupCwRow oddCw 25 25 228 24) (zBias 256 (25 * 24)) := by
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
