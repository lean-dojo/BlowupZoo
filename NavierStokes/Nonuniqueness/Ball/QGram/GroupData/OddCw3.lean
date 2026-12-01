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
# Group rows of the odd sector, part 3

The group rows `groupCwRow oddCw 25 25 start size` of the odd mode groups
52 to 62 as biased natural literals computed during elaboration, each
checked by the kernel.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The group row of odd group `52` (modes `765`, …, `791`) plus the bias. -/
def oddCwLit52 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 765 27) (zBias 256 (25 * 27))))

/-- The stored odd group `52` (kind `azimuthal`, degree `10`, modes `765 ≤ k < 792`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 27)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit52_eq :
    (oddCwLit52 : ℤ) = Int.add (groupCwRow oddCw 25 25 765 27) (zBias 256 (25 * 27)) := by
  decide +kernel

/-- The group row of odd group `53` (modes `792`, …, `817`) plus the bias. -/
def oddCwLit53 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 792 26) (zBias 256 (25 * 26))))

/-- The stored odd group `53` (kind `azimuthal`, degree `12`, modes `792 ≤ k < 818`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 26)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit53_eq :
    (oddCwLit53 : ℤ) = Int.add (groupCwRow oddCw 25 25 792 26) (zBias 256 (25 * 26)) := by
  decide +kernel

/-- The group row of odd group `54` (modes `818`, …, `842`) plus the bias. -/
def oddCwLit54 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 818 25) (zBias 256 (25 * 25))))

/-- The stored odd group `54` (kind `azimuthal`, degree `14`, modes `818 ≤ k < 843`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 25)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit54_eq :
    (oddCwLit54 : ℤ) = Int.add (groupCwRow oddCw 25 25 818 25) (zBias 256 (25 * 25)) := by
  decide +kernel

/-- The group row of odd group `55` (modes `843`, …, `866`) plus the bias. -/
def oddCwLit55 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 843 24) (zBias 256 (25 * 24))))

/-- The stored odd group `55` (kind `azimuthal`, degree `16`, modes `843 ≤ k < 867`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 24)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit55_eq :
    (oddCwLit55 : ℤ) = Int.add (groupCwRow oddCw 25 25 843 24) (zBias 256 (25 * 24)) := by
  decide +kernel

/-- The group row of odd group `56` (modes `867`, …, `889`) plus the bias. -/
def oddCwLit56 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 867 23) (zBias 256 (25 * 23))))

/-- The stored odd group `56` (kind `azimuthal`, degree `18`, modes `867 ≤ k < 890`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 23)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit56_eq :
    (oddCwLit56 : ℤ) = Int.add (groupCwRow oddCw 25 25 867 23) (zBias 256 (25 * 23)) := by
  decide +kernel

/-- The group row of odd group `57` (modes `890`, …, `912`) plus the bias. -/
def oddCwLit57 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 890 23) (zBias 256 (25 * 23))))

/-- The stored odd group `57` (kind `azimuthal`, degree `20`, modes `890 ≤ k < 913`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 23)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit57_eq :
    (oddCwLit57 : ℤ) = Int.add (groupCwRow oddCw 25 25 890 23) (zBias 256 (25 * 23)) := by
  decide +kernel

/-- The group row of odd group `58` (modes `913`, …, `934`) plus the bias. -/
def oddCwLit58 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 913 22) (zBias 256 (25 * 22))))

/-- The stored odd group `58` (kind `azimuthal`, degree `22`, modes `913 ≤ k < 935`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 22)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit58_eq :
    (oddCwLit58 : ℤ) = Int.add (groupCwRow oddCw 25 25 913 22) (zBias 256 (25 * 22)) := by
  decide +kernel

/-- The group row of odd group `59` (modes `935`, …, `955`) plus the bias. -/
def oddCwLit59 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 935 21) (zBias 256 (25 * 21))))

/-- The stored odd group `59` (kind `azimuthal`, degree `24`, modes `935 ≤ k < 956`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 21)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit59_eq :
    (oddCwLit59 : ℤ) = Int.add (groupCwRow oddCw 25 25 935 21) (zBias 256 (25 * 21)) := by
  decide +kernel

/-- The group row of odd group `60` (modes `956`, …, `975`) plus the bias. -/
def oddCwLit60 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 956 20) (zBias 256 (25 * 20))))

/-- The stored odd group `60` (kind `azimuthal`, degree `26`, modes `956 ≤ k < 976`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 20)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit60_eq :
    (oddCwLit60 : ℤ) = Int.add (groupCwRow oddCw 25 25 956 20) (zBias 256 (25 * 20)) := by
  decide +kernel

/-- The group row of odd group `61` (modes `976`, …, `994`) plus the bias. -/
def oddCwLit61 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 976 19) (zBias 256 (25 * 19))))

/-- The stored odd group `61` (kind `azimuthal`, degree `28`, modes `976 ≤ k < 995`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 19)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit61_eq :
    (oddCwLit61 : ℤ) = Int.add (groupCwRow oddCw 25 25 976 19) (zBias 256 (25 * 19)) := by
  decide +kernel

/-- The group row of odd group `62` (modes `995`, …, `1012`) plus the bias. -/
def oddCwLit62 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 995 18) (zBias 256 (25 * 18))))

/-- The stored odd group `62` (kind `azimuthal`, degree `30`, modes `995 ≤ k < 1013`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 18)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit62_eq :
    (oddCwLit62 : ℤ) = Int.add (groupCwRow oddCw 25 25 995 18) (zBias 256 (25 * 18)) := by
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
