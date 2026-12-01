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
# Group rows of the even sector, part 2

The group rows `groupCwRow evenCw 20 19 start size` of the even mode groups
24 to 52 as biased natural literals computed during elaboration, each
checked by the kernel.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The group row of even group `24` (modes `508`, …, `518`) plus the bias. -/
def evenCwLit24 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 508 11) (zBias 256 (20 * 11))))

/-- The stored even group `24` (kind `meridional`, degree `50`, modes `508 ≤ k < 519`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 11)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit24_eq :
    (evenCwLit24 : ℤ) = Int.add (groupCwRow evenCw 20 19 508 11) (zBias 256 (20 * 11)) := by
  decide +kernel

/-- The group row of even group `25` (modes `519`, …, `529`) plus the bias. -/
def evenCwLit25 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 519 11) (zBias 256 (20 * 11))))

/-- The stored even group `25` (kind `meridional`, degree `52`, modes `519 ≤ k < 530`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 11)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit25_eq :
    (evenCwLit25 : ℤ) = Int.add (groupCwRow evenCw 20 19 519 11) (zBias 256 (20 * 11)) := by
  decide +kernel

/-- The group row of even group `26` (modes `530`, …, `539`) plus the bias. -/
def evenCwLit26 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 530 10) (zBias 256 (20 * 10))))

/-- The stored even group `26` (kind `meridional`, degree `54`, modes `530 ≤ k < 540`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 10)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit26_eq :
    (evenCwLit26 : ℤ) = Int.add (groupCwRow evenCw 20 19 530 10) (zBias 256 (20 * 10)) := by
  decide +kernel

/-- The group row of even group `27` (modes `540`, …, `548`) plus the bias. -/
def evenCwLit27 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 540 9) (zBias 256 (20 * 9))))

/-- The stored even group `27` (kind `meridional`, degree `56`, modes `540 ≤ k < 549`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 9)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit27_eq :
    (evenCwLit27 : ℤ) = Int.add (groupCwRow evenCw 20 19 540 9) (zBias 256 (20 * 9)) := by
  decide +kernel

/-- The group row of even group `28` (modes `549`, …, `557`) plus the bias. -/
def evenCwLit28 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 549 9) (zBias 256 (20 * 9))))

/-- The stored even group `28` (kind `meridional`, degree `58`, modes `549 ≤ k < 558`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 9)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit28_eq :
    (evenCwLit28 : ℤ) = Int.add (groupCwRow evenCw 20 19 549 9) (zBias 256 (20 * 9)) := by
  decide +kernel

/-- The group row of even group `29` (modes `558`, …, `565`) plus the bias. -/
def evenCwLit29 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 558 8) (zBias 256 (20 * 8))))

/-- The stored even group `29` (kind `meridional`, degree `60`, modes `558 ≤ k < 566`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 8)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit29_eq :
    (evenCwLit29 : ℤ) = Int.add (groupCwRow evenCw 20 19 558 8) (zBias 256 (20 * 8)) := by
  decide +kernel

/-- The group row of even group `30` (modes `566`, …, `573`) plus the bias. -/
def evenCwLit30 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 566 8) (zBias 256 (20 * 8))))

/-- The stored even group `30` (kind `meridional`, degree `62`, modes `566 ≤ k < 574`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 8)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit30_eq :
    (evenCwLit30 : ℤ) = Int.add (groupCwRow evenCw 20 19 566 8) (zBias 256 (20 * 8)) := by
  decide +kernel

/-- The group row of even group `31` (modes `574`, …, `580`) plus the bias. -/
def evenCwLit31 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 574 7) (zBias 256 (20 * 7))))

/-- The stored even group `31` (kind `meridional`, degree `64`, modes `574 ≤ k < 581`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 7)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit31_eq :
    (evenCwLit31 : ℤ) = Int.add (groupCwRow evenCw 20 19 574 7) (zBias 256 (20 * 7)) := by
  decide +kernel

/-- The group row of even group `32` (modes `581`, …, `586`) plus the bias. -/
def evenCwLit32 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 581 6) (zBias 256 (20 * 6))))

/-- The stored even group `32` (kind `meridional`, degree `66`, modes `581 ≤ k < 587`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 6)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit32_eq :
    (evenCwLit32 : ℤ) = Int.add (groupCwRow evenCw 20 19 581 6) (zBias 256 (20 * 6)) := by
  decide +kernel

/-- The group row of even group `33` (modes `587`, …, `592`) plus the bias. -/
def evenCwLit33 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 587 6) (zBias 256 (20 * 6))))

/-- The stored even group `33` (kind `meridional`, degree `68`, modes `587 ≤ k < 593`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 6)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit33_eq :
    (evenCwLit33 : ℤ) = Int.add (groupCwRow evenCw 20 19 587 6) (zBias 256 (20 * 6)) := by
  decide +kernel

/-- The group row of even group `34` (modes `593`, …, `597`) plus the bias. -/
def evenCwLit34 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 593 5) (zBias 256 (20 * 5))))

/-- The stored even group `34` (kind `meridional`, degree `70`, modes `593 ≤ k < 598`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 5)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit34_eq :
    (evenCwLit34 : ℤ) = Int.add (groupCwRow evenCw 20 19 593 5) (zBias 256 (20 * 5)) := by
  decide +kernel

/-- The group row of even group `35` (modes `598`, …, `602`) plus the bias. -/
def evenCwLit35 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 598 5) (zBias 256 (20 * 5))))

/-- The stored even group `35` (kind `meridional`, degree `72`, modes `598 ≤ k < 603`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 5)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit35_eq :
    (evenCwLit35 : ℤ) = Int.add (groupCwRow evenCw 20 19 598 5) (zBias 256 (20 * 5)) := by
  decide +kernel

/-- The group row of even group `36` (modes `603`, …, `606`) plus the bias. -/
def evenCwLit36 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 603 4) (zBias 256 (20 * 4))))

/-- The stored even group `36` (kind `meridional`, degree `74`, modes `603 ≤ k < 607`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 4)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit36_eq :
    (evenCwLit36 : ℤ) = Int.add (groupCwRow evenCw 20 19 603 4) (zBias 256 (20 * 4)) := by
  decide +kernel

/-- The group row of even group `37` (modes `607`, …, `610`) plus the bias. -/
def evenCwLit37 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 607 4) (zBias 256 (20 * 4))))

/-- The stored even group `37` (kind `meridional`, degree `76`, modes `607 ≤ k < 611`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 4)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit37_eq :
    (evenCwLit37 : ℤ) = Int.add (groupCwRow evenCw 20 19 607 4) (zBias 256 (20 * 4)) := by
  decide +kernel

/-- The group row of even group `38` (modes `611`, …, `613`) plus the bias. -/
def evenCwLit38 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 611 3) (zBias 256 (20 * 3))))

/-- The stored even group `38` (kind `meridional`, degree `78`, modes `611 ≤ k < 614`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 3)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit38_eq :
    (evenCwLit38 : ℤ) = Int.add (groupCwRow evenCw 20 19 611 3) (zBias 256 (20 * 3)) := by
  decide +kernel

/-- The group row of even group `39` (modes `614`, …, `616`) plus the bias. -/
def evenCwLit39 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 614 3) (zBias 256 (20 * 3))))

/-- The stored even group `39` (kind `meridional`, degree `80`, modes `614 ≤ k < 617`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 3)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit39_eq :
    (evenCwLit39 : ℤ) = Int.add (groupCwRow evenCw 20 19 614 3) (zBias 256 (20 * 3)) := by
  decide +kernel

/-- The group row of even group `40` (modes `617`, …, `619`) plus the bias. -/
def evenCwLit40 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 617 3) (zBias 256 (20 * 3))))

/-- The stored even group `40` (kind `meridional`, degree `82`, modes `617 ≤ k < 620`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 3)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit40_eq :
    (evenCwLit40 : ℤ) = Int.add (groupCwRow evenCw 20 19 617 3) (zBias 256 (20 * 3)) := by
  decide +kernel

/-- The group row of even group `41` (modes `620`, …, `621`) plus the bias. -/
def evenCwLit41 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 620 2) (zBias 256 (20 * 2))))

/-- The stored even group `41` (kind `meridional`, degree `84`, modes `620 ≤ k < 622`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 2)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit41_eq :
    (evenCwLit41 : ℤ) = Int.add (groupCwRow evenCw 20 19 620 2) (zBias 256 (20 * 2)) := by
  decide +kernel

/-- The group row of even group `42` (modes `622`, …, `623`) plus the bias. -/
def evenCwLit42 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 622 2) (zBias 256 (20 * 2))))

/-- The stored even group `42` (kind `meridional`, degree `86`, modes `622 ≤ k < 624`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 2)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit42_eq :
    (evenCwLit42 : ℤ) = Int.add (groupCwRow evenCw 20 19 622 2) (zBias 256 (20 * 2)) := by
  decide +kernel

/-- The group row of even group `43` (modes `624`, …, `624`) plus the bias. -/
def evenCwLit43 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 624 1) (zBias 256 (20 * 1))))

/-- The stored even group `43` (kind `meridional`, degree `88`, modes `624 ≤ k < 625`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 1)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit43_eq :
    (evenCwLit43 : ℤ) = Int.add (groupCwRow evenCw 20 19 624 1) (zBias 256 (20 * 1)) := by
  decide +kernel

/-- The group row of even group `44` (modes `625`, …, `625`) plus the bias. -/
def evenCwLit44 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 625 1) (zBias 256 (20 * 1))))

/-- The stored even group `44` (kind `meridional`, degree `90`, modes `625 ≤ k < 626`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 1)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit44_eq :
    (evenCwLit44 : ℤ) = Int.add (groupCwRow evenCw 20 19 625 1) (zBias 256 (20 * 1)) := by
  decide +kernel

/-- The group row of even group `45` (modes `626`, …, `626`) plus the bias. -/
def evenCwLit45 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 626 1) (zBias 256 (20 * 1))))

/-- The stored even group `45` (kind `meridional`, degree `92`, modes `626 ≤ k < 627`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 1)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit45_eq :
    (evenCwLit45 : ℤ) = Int.add (groupCwRow evenCw 20 19 626 1) (zBias 256 (20 * 1)) := by
  decide +kernel

/-- The group row of even group `46` (modes `627`, …, `627`) plus the bias. -/
def evenCwLit46 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 627 1) (zBias 256 (20 * 1))))

/-- The stored even group `46` (kind `meridional`, degree `94`, modes `627 ≤ k < 628`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 1)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit46_eq :
    (evenCwLit46 : ℤ) = Int.add (groupCwRow evenCw 20 19 627 1) (zBias 256 (20 * 1)) := by
  decide +kernel

/-- The group row of even group `47` (modes `628`, …, `628`) plus the bias. -/
def evenCwLit47 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 628 1) (zBias 256 (20 * 1))))

/-- The stored even group `47` (kind `meridional`, degree `96`, modes `628 ≤ k < 629`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 1)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit47_eq :
    (evenCwLit47 : ℤ) = Int.add (groupCwRow evenCw 20 19 628 1) (zBias 256 (20 * 1)) := by
  decide +kernel

/-- The group row of even group `48` (modes `629`, …, `659`) plus the bias. -/
def evenCwLit48 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 629 31) (zBias 256 (20 * 31))))

/-- The stored even group `48` (kind `azimuthal`, degree `1`, modes `629 ≤ k < 660`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 31)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit48_eq :
    (evenCwLit48 : ℤ) = Int.add (groupCwRow evenCw 20 19 629 31) (zBias 256 (20 * 31)) := by
  decide +kernel

/-- The group row of even group `49` (modes `660`, …, `689`) plus the bias. -/
def evenCwLit49 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 660 30) (zBias 256 (20 * 30))))

/-- The stored even group `49` (kind `azimuthal`, degree `3`, modes `660 ≤ k < 690`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 30)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit49_eq :
    (evenCwLit49 : ℤ) = Int.add (groupCwRow evenCw 20 19 660 30) (zBias 256 (20 * 30)) := by
  decide +kernel

/-- The group row of even group `50` (modes `690`, …, `718`) plus the bias. -/
def evenCwLit50 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 690 29) (zBias 256 (20 * 29))))

/-- The stored even group `50` (kind `azimuthal`, degree `5`, modes `690 ≤ k < 719`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 29)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit50_eq :
    (evenCwLit50 : ℤ) = Int.add (groupCwRow evenCw 20 19 690 29) (zBias 256 (20 * 29)) := by
  decide +kernel

/-- The group row of even group `51` (modes `719`, …, `746`) plus the bias. -/
def evenCwLit51 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 719 28) (zBias 256 (20 * 28))))

/-- The stored even group `51` (kind `azimuthal`, degree `7`, modes `719 ≤ k < 747`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 28)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit51_eq :
    (evenCwLit51 : ℤ) = Int.add (groupCwRow evenCw 20 19 719 28) (zBias 256 (20 * 28)) := by
  decide +kernel

/-- The group row of even group `52` (modes `747`, …, `773`) plus the bias. -/
def evenCwLit52 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 747 27) (zBias 256 (20 * 27))))

/-- The stored even group `52` (kind `azimuthal`, degree `9`, modes `747 ≤ k < 774`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 27)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit52_eq :
    (evenCwLit52 : ℤ) = Int.add (groupCwRow evenCw 20 19 747 27) (zBias 256 (20 * 27)) := by
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
