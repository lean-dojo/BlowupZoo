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
# Group rows of the even sector, part 1

The group rows `groupCwRow evenCw 20 19 start size` of the even mode groups
10 to 23 as biased natural literals computed during elaboration, each
checked by the kernel.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The group row of even group `10` (modes `271`, …, `292`) plus the bias. -/
def evenCwLit10 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 271 22) (zBias 256 (20 * 22))))

/-- The stored even group `10` (kind `meridional`, degree `22`, modes `271 ≤ k < 293`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 22)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit10_eq :
    (evenCwLit10 : ℤ) = Int.add (groupCwRow evenCw 20 19 271 22) (zBias 256 (20 * 22)) := by
  decide +kernel

/-- The group row of even group `11` (modes `293`, …, `313`) plus the bias. -/
def evenCwLit11 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 293 21) (zBias 256 (20 * 21))))

/-- The stored even group `11` (kind `meridional`, degree `24`, modes `293 ≤ k < 314`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 21)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit11_eq :
    (evenCwLit11 : ℤ) = Int.add (groupCwRow evenCw 20 19 293 21) (zBias 256 (20 * 21)) := by
  decide +kernel

/-- The group row of even group `12` (modes `314`, …, `333`) plus the bias. -/
def evenCwLit12 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 314 20) (zBias 256 (20 * 20))))

/-- The stored even group `12` (kind `meridional`, degree `26`, modes `314 ≤ k < 334`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 20)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit12_eq :
    (evenCwLit12 : ℤ) = Int.add (groupCwRow evenCw 20 19 314 20) (zBias 256 (20 * 20)) := by
  decide +kernel

/-- The group row of even group `13` (modes `334`, …, `353`) plus the bias. -/
def evenCwLit13 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 334 20) (zBias 256 (20 * 20))))

/-- The stored even group `13` (kind `meridional`, degree `28`, modes `334 ≤ k < 354`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 20)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit13_eq :
    (evenCwLit13 : ℤ) = Int.add (groupCwRow evenCw 20 19 334 20) (zBias 256 (20 * 20)) := by
  decide +kernel

/-- The group row of even group `14` (modes `354`, …, `372`) plus the bias. -/
def evenCwLit14 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 354 19) (zBias 256 (20 * 19))))

/-- The stored even group `14` (kind `meridional`, degree `30`, modes `354 ≤ k < 373`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 19)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit14_eq :
    (evenCwLit14 : ℤ) = Int.add (groupCwRow evenCw 20 19 354 19) (zBias 256 (20 * 19)) := by
  decide +kernel

/-- The group row of even group `15` (modes `373`, …, `390`) plus the bias. -/
def evenCwLit15 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 373 18) (zBias 256 (20 * 18))))

/-- The stored even group `15` (kind `meridional`, degree `32`, modes `373 ≤ k < 391`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 18)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit15_eq :
    (evenCwLit15 : ℤ) = Int.add (groupCwRow evenCw 20 19 373 18) (zBias 256 (20 * 18)) := by
  decide +kernel

/-- The group row of even group `16` (modes `391`, …, `407`) plus the bias. -/
def evenCwLit16 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 391 17) (zBias 256 (20 * 17))))

/-- The stored even group `16` (kind `meridional`, degree `34`, modes `391 ≤ k < 408`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 17)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit16_eq :
    (evenCwLit16 : ℤ) = Int.add (groupCwRow evenCw 20 19 391 17) (zBias 256 (20 * 17)) := by
  decide +kernel

/-- The group row of even group `17` (modes `408`, …, `423`) plus the bias. -/
def evenCwLit17 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 408 16) (zBias 256 (20 * 16))))

/-- The stored even group `17` (kind `meridional`, degree `36`, modes `408 ≤ k < 424`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 16)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit17_eq :
    (evenCwLit17 : ℤ) = Int.add (groupCwRow evenCw 20 19 408 16) (zBias 256 (20 * 16)) := by
  decide +kernel

/-- The group row of even group `18` (modes `424`, …, `439`) plus the bias. -/
def evenCwLit18 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 424 16) (zBias 256 (20 * 16))))

/-- The stored even group `18` (kind `meridional`, degree `38`, modes `424 ≤ k < 440`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 16)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit18_eq :
    (evenCwLit18 : ℤ) = Int.add (groupCwRow evenCw 20 19 424 16) (zBias 256 (20 * 16)) := by
  decide +kernel

/-- The group row of even group `19` (modes `440`, …, `454`) plus the bias. -/
def evenCwLit19 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 440 15) (zBias 256 (20 * 15))))

/-- The stored even group `19` (kind `meridional`, degree `40`, modes `440 ≤ k < 455`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 15)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit19_eq :
    (evenCwLit19 : ℤ) = Int.add (groupCwRow evenCw 20 19 440 15) (zBias 256 (20 * 15)) := by
  decide +kernel

/-- The group row of even group `20` (modes `455`, …, `468`) plus the bias. -/
def evenCwLit20 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 455 14) (zBias 256 (20 * 14))))

/-- The stored even group `20` (kind `meridional`, degree `42`, modes `455 ≤ k < 469`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 14)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit20_eq :
    (evenCwLit20 : ℤ) = Int.add (groupCwRow evenCw 20 19 455 14) (zBias 256 (20 * 14)) := by
  decide +kernel

/-- The group row of even group `21` (modes `469`, …, `482`) plus the bias. -/
def evenCwLit21 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 469 14) (zBias 256 (20 * 14))))

/-- The stored even group `21` (kind `meridional`, degree `44`, modes `469 ≤ k < 483`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 14)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit21_eq :
    (evenCwLit21 : ℤ) = Int.add (groupCwRow evenCw 20 19 469 14) (zBias 256 (20 * 14)) := by
  decide +kernel

/-- The group row of even group `22` (modes `483`, …, `495`) plus the bias. -/
def evenCwLit22 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 483 13) (zBias 256 (20 * 13))))

/-- The stored even group `22` (kind `meridional`, degree `46`, modes `483 ≤ k < 496`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 13)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit22_eq :
    (evenCwLit22 : ℤ) = Int.add (groupCwRow evenCw 20 19 483 13) (zBias 256 (20 * 13)) := by
  decide +kernel

/-- The group row of even group `23` (modes `496`, …, `507`) plus the bias. -/
def evenCwLit23 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 496 12) (zBias 256 (20 * 12))))

/-- The stored even group `23` (kind `meridional`, degree `48`, modes `496 ≤ k < 508`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 12)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit23_eq :
    (evenCwLit23 : ℤ) = Int.add (groupCwRow evenCw 20 19 496 12) (zBias 256 (20 * 12)) := by
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
