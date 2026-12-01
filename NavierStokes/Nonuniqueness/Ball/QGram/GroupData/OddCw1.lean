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
# Group rows of the odd sector, part 1

The group rows `groupCwRow oddCw 25 25 start size` of the odd mode groups
9 to 22 as biased natural literals computed during elaboration, each
checked by the kernel.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The group row of odd group `9` (modes `252`, …, `274`) plus the bias. -/
def oddCwLit9 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 252 23) (zBias 256 (25 * 23))))

/-- The stored odd group `9` (kind `meridional`, degree `19`, modes `252 ≤ k < 275`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 23)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit9_eq :
    (oddCwLit9 : ℤ) = Int.add (groupCwRow oddCw 25 25 252 23) (zBias 256 (25 * 23)) := by
  decide +kernel

/-- The group row of odd group `10` (modes `275`, …, `297`) plus the bias. -/
def oddCwLit10 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 275 23) (zBias 256 (25 * 23))))

/-- The stored odd group `10` (kind `meridional`, degree `21`, modes `275 ≤ k < 298`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 23)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit10_eq :
    (oddCwLit10 : ℤ) = Int.add (groupCwRow oddCw 25 25 275 23) (zBias 256 (25 * 23)) := by
  decide +kernel

/-- The group row of odd group `11` (modes `298`, …, `319`) plus the bias. -/
def oddCwLit11 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 298 22) (zBias 256 (25 * 22))))

/-- The stored odd group `11` (kind `meridional`, degree `23`, modes `298 ≤ k < 320`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 22)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit11_eq :
    (oddCwLit11 : ℤ) = Int.add (groupCwRow oddCw 25 25 298 22) (zBias 256 (25 * 22)) := by
  decide +kernel

/-- The group row of odd group `12` (modes `320`, …, `340`) plus the bias. -/
def oddCwLit12 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 320 21) (zBias 256 (25 * 21))))

/-- The stored odd group `12` (kind `meridional`, degree `25`, modes `320 ≤ k < 341`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 21)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit12_eq :
    (oddCwLit12 : ℤ) = Int.add (groupCwRow oddCw 25 25 320 21) (zBias 256 (25 * 21)) := by
  decide +kernel

/-- The group row of odd group `13` (modes `341`, …, `360`) plus the bias. -/
def oddCwLit13 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 341 20) (zBias 256 (25 * 20))))

/-- The stored odd group `13` (kind `meridional`, degree `27`, modes `341 ≤ k < 361`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 20)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit13_eq :
    (oddCwLit13 : ℤ) = Int.add (groupCwRow oddCw 25 25 341 20) (zBias 256 (25 * 20)) := by
  decide +kernel

/-- The group row of odd group `14` (modes `361`, …, `379`) plus the bias. -/
def oddCwLit14 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 361 19) (zBias 256 (25 * 19))))

/-- The stored odd group `14` (kind `meridional`, degree `29`, modes `361 ≤ k < 380`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 19)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit14_eq :
    (oddCwLit14 : ℤ) = Int.add (groupCwRow oddCw 25 25 361 19) (zBias 256 (25 * 19)) := by
  decide +kernel

/-- The group row of odd group `15` (modes `380`, …, `397`) plus the bias. -/
def oddCwLit15 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 380 18) (zBias 256 (25 * 18))))

/-- The stored odd group `15` (kind `meridional`, degree `31`, modes `380 ≤ k < 398`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 18)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit15_eq :
    (oddCwLit15 : ℤ) = Int.add (groupCwRow oddCw 25 25 380 18) (zBias 256 (25 * 18)) := by
  decide +kernel

/-- The group row of odd group `16` (modes `398`, …, `415`) plus the bias. -/
def oddCwLit16 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 398 18) (zBias 256 (25 * 18))))

/-- The stored odd group `16` (kind `meridional`, degree `33`, modes `398 ≤ k < 416`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 18)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit16_eq :
    (oddCwLit16 : ℤ) = Int.add (groupCwRow oddCw 25 25 398 18) (zBias 256 (25 * 18)) := by
  decide +kernel

/-- The group row of odd group `17` (modes `416`, …, `432`) plus the bias. -/
def oddCwLit17 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 416 17) (zBias 256 (25 * 17))))

/-- The stored odd group `17` (kind `meridional`, degree `35`, modes `416 ≤ k < 433`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 17)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit17_eq :
    (oddCwLit17 : ℤ) = Int.add (groupCwRow oddCw 25 25 416 17) (zBias 256 (25 * 17)) := by
  decide +kernel

/-- The group row of odd group `18` (modes `433`, …, `448`) plus the bias. -/
def oddCwLit18 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 433 16) (zBias 256 (25 * 16))))

/-- The stored odd group `18` (kind `meridional`, degree `37`, modes `433 ≤ k < 449`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 16)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit18_eq :
    (oddCwLit18 : ℤ) = Int.add (groupCwRow oddCw 25 25 433 16) (zBias 256 (25 * 16)) := by
  decide +kernel

/-- The group row of odd group `19` (modes `449`, …, `463`) plus the bias. -/
def oddCwLit19 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 449 15) (zBias 256 (25 * 15))))

/-- The stored odd group `19` (kind `meridional`, degree `39`, modes `449 ≤ k < 464`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 15)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit19_eq :
    (oddCwLit19 : ℤ) = Int.add (groupCwRow oddCw 25 25 449 15) (zBias 256 (25 * 15)) := by
  decide +kernel

/-- The group row of odd group `20` (modes `464`, …, `478`) plus the bias. -/
def oddCwLit20 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 464 15) (zBias 256 (25 * 15))))

/-- The stored odd group `20` (kind `meridional`, degree `41`, modes `464 ≤ k < 479`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 15)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit20_eq :
    (oddCwLit20 : ℤ) = Int.add (groupCwRow oddCw 25 25 464 15) (zBias 256 (25 * 15)) := by
  decide +kernel

/-- The group row of odd group `21` (modes `479`, …, `492`) plus the bias. -/
def oddCwLit21 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 479 14) (zBias 256 (25 * 14))))

/-- The stored odd group `21` (kind `meridional`, degree `43`, modes `479 ≤ k < 493`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 14)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit21_eq :
    (oddCwLit21 : ℤ) = Int.add (groupCwRow oddCw 25 25 479 14) (zBias 256 (25 * 14)) := by
  decide +kernel

/-- The group row of odd group `22` (modes `493`, …, `505`) plus the bias. -/
def oddCwLit22 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 493 13) (zBias 256 (25 * 13))))

/-- The stored odd group `22` (kind `meridional`, degree `45`, modes `493 ≤ k < 506`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 13)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit22_eq :
    (oddCwLit22 : ℤ) = Int.add (groupCwRow oddCw 25 25 493 13) (zBias 256 (25 * 13)) := by
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
