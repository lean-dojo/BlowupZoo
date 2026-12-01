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
# Group rows of the even sector, part 3

The group rows `groupCwRow evenCw 20 19 start size` of the even mode groups
53 to 63 as biased natural literals computed during elaboration, each
checked by the kernel.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The group row of even group `53` (modes `774`, …, `800`) plus the bias. -/
def evenCwLit53 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 774 27) (zBias 256 (20 * 27))))

/-- The stored even group `53` (kind `azimuthal`, degree `11`, modes `774 ≤ k < 801`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 27)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit53_eq :
    (evenCwLit53 : ℤ) = Int.add (groupCwRow evenCw 20 19 774 27) (zBias 256 (20 * 27)) := by
  decide +kernel

/-- The group row of even group `54` (modes `801`, …, `826`) plus the bias. -/
def evenCwLit54 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 801 26) (zBias 256 (20 * 26))))

/-- The stored even group `54` (kind `azimuthal`, degree `13`, modes `801 ≤ k < 827`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 26)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit54_eq :
    (evenCwLit54 : ℤ) = Int.add (groupCwRow evenCw 20 19 801 26) (zBias 256 (20 * 26)) := by
  decide +kernel

/-- The group row of even group `55` (modes `827`, …, `851`) plus the bias. -/
def evenCwLit55 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 827 25) (zBias 256 (20 * 25))))

/-- The stored even group `55` (kind `azimuthal`, degree `15`, modes `827 ≤ k < 852`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 25)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit55_eq :
    (evenCwLit55 : ℤ) = Int.add (groupCwRow evenCw 20 19 827 25) (zBias 256 (20 * 25)) := by
  decide +kernel

/-- The group row of even group `56` (modes `852`, …, `875`) plus the bias. -/
def evenCwLit56 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 852 24) (zBias 256 (20 * 24))))

/-- The stored even group `56` (kind `azimuthal`, degree `17`, modes `852 ≤ k < 876`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 24)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit56_eq :
    (evenCwLit56 : ℤ) = Int.add (groupCwRow evenCw 20 19 852 24) (zBias 256 (20 * 24)) := by
  decide +kernel

/-- The group row of even group `57` (modes `876`, …, `898`) plus the bias. -/
def evenCwLit57 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 876 23) (zBias 256 (20 * 23))))

/-- The stored even group `57` (kind `azimuthal`, degree `19`, modes `876 ≤ k < 899`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 23)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit57_eq :
    (evenCwLit57 : ℤ) = Int.add (groupCwRow evenCw 20 19 876 23) (zBias 256 (20 * 23)) := by
  decide +kernel

/-- The group row of even group `58` (modes `899`, …, `920`) plus the bias. -/
def evenCwLit58 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 899 22) (zBias 256 (20 * 22))))

/-- The stored even group `58` (kind `azimuthal`, degree `21`, modes `899 ≤ k < 921`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 22)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit58_eq :
    (evenCwLit58 : ℤ) = Int.add (groupCwRow evenCw 20 19 899 22) (zBias 256 (20 * 22)) := by
  decide +kernel

/-- The group row of even group `59` (modes `921`, …, `941`) plus the bias. -/
def evenCwLit59 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 921 21) (zBias 256 (20 * 21))))

/-- The stored even group `59` (kind `azimuthal`, degree `23`, modes `921 ≤ k < 942`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 21)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit59_eq :
    (evenCwLit59 : ℤ) = Int.add (groupCwRow evenCw 20 19 921 21) (zBias 256 (20 * 21)) := by
  decide +kernel

/-- The group row of even group `60` (modes `942`, …, `961`) plus the bias. -/
def evenCwLit60 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 942 20) (zBias 256 (20 * 20))))

/-- The stored even group `60` (kind `azimuthal`, degree `25`, modes `942 ≤ k < 962`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 20)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit60_eq :
    (evenCwLit60 : ℤ) = Int.add (groupCwRow evenCw 20 19 942 20) (zBias 256 (20 * 20)) := by
  decide +kernel

/-- The group row of even group `61` (modes `962`, …, `981`) plus the bias. -/
def evenCwLit61 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 962 20) (zBias 256 (20 * 20))))

/-- The stored even group `61` (kind `azimuthal`, degree `27`, modes `962 ≤ k < 982`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 20)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit61_eq :
    (evenCwLit61 : ℤ) = Int.add (groupCwRow evenCw 20 19 962 20) (zBias 256 (20 * 20)) := by
  decide +kernel

/-- The group row of even group `62` (modes `982`, …, `1000`) plus the bias. -/
def evenCwLit62 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 982 19) (zBias 256 (20 * 19))))

/-- The stored even group `62` (kind `azimuthal`, degree `29`, modes `982 ≤ k < 1001`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 19)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit62_eq :
    (evenCwLit62 : ℤ) = Int.add (groupCwRow evenCw 20 19 982 19) (zBias 256 (20 * 19)) := by
  decide +kernel

/-- The group row of even group `63` (modes `1001`, …, `1018`) plus the bias. -/
def evenCwLit63 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1001 18) (zBias 256 (20 * 18))))

/-- The stored even group `63` (kind `azimuthal`, degree `31`, modes `1001 ≤ k < 1019`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 18)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit63_eq :
    (evenCwLit63 : ℤ) = Int.add (groupCwRow evenCw 20 19 1001 18) (zBias 256 (20 * 18)) := by
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
