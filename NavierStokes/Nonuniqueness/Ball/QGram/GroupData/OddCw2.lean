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
# Group rows of the odd sector, part 2

The group rows `groupCwRow oddCw 25 25 start size` of the odd mode groups
23 to 51 as biased natural literals computed during elaboration, each
checked by the kernel.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The group row of odd group `23` (modes `506`, …, `517`) plus the bias. -/
def oddCwLit23 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 506 12) (zBias 256 (25 * 12))))

/-- The stored odd group `23` (kind `meridional`, degree `47`, modes `506 ≤ k < 518`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 12)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit23_eq :
    (oddCwLit23 : ℤ) = Int.add (groupCwRow oddCw 25 25 506 12) (zBias 256 (25 * 12)) := by
  decide +kernel

/-- The group row of odd group `24` (modes `518`, …, `529`) plus the bias. -/
def oddCwLit24 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 518 12) (zBias 256 (25 * 12))))

/-- The stored odd group `24` (kind `meridional`, degree `49`, modes `518 ≤ k < 530`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 12)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit24_eq :
    (oddCwLit24 : ℤ) = Int.add (groupCwRow oddCw 25 25 518 12) (zBias 256 (25 * 12)) := by
  decide +kernel

/-- The group row of odd group `25` (modes `530`, …, `540`) plus the bias. -/
def oddCwLit25 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 530 11) (zBias 256 (25 * 11))))

/-- The stored odd group `25` (kind `meridional`, degree `51`, modes `530 ≤ k < 541`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 11)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit25_eq :
    (oddCwLit25 : ℤ) = Int.add (groupCwRow oddCw 25 25 530 11) (zBias 256 (25 * 11)) := by
  decide +kernel

/-- The group row of odd group `26` (modes `541`, …, `550`) plus the bias. -/
def oddCwLit26 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 541 10) (zBias 256 (25 * 10))))

/-- The stored odd group `26` (kind `meridional`, degree `53`, modes `541 ≤ k < 551`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 10)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit26_eq :
    (oddCwLit26 : ℤ) = Int.add (groupCwRow oddCw 25 25 541 10) (zBias 256 (25 * 10)) := by
  decide +kernel

/-- The group row of odd group `27` (modes `551`, …, `560`) plus the bias. -/
def oddCwLit27 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 551 10) (zBias 256 (25 * 10))))

/-- The stored odd group `27` (kind `meridional`, degree `55`, modes `551 ≤ k < 561`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 10)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit27_eq :
    (oddCwLit27 : ℤ) = Int.add (groupCwRow oddCw 25 25 551 10) (zBias 256 (25 * 10)) := by
  decide +kernel

/-- The group row of odd group `28` (modes `561`, …, `569`) plus the bias. -/
def oddCwLit28 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 561 9) (zBias 256 (25 * 9))))

/-- The stored odd group `28` (kind `meridional`, degree `57`, modes `561 ≤ k < 570`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 9)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit28_eq :
    (oddCwLit28 : ℤ) = Int.add (groupCwRow oddCw 25 25 561 9) (zBias 256 (25 * 9)) := by
  decide +kernel

/-- The group row of odd group `29` (modes `570`, …, `578`) plus the bias. -/
def oddCwLit29 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 570 9) (zBias 256 (25 * 9))))

/-- The stored odd group `29` (kind `meridional`, degree `59`, modes `570 ≤ k < 579`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 9)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit29_eq :
    (oddCwLit29 : ℤ) = Int.add (groupCwRow oddCw 25 25 570 9) (zBias 256 (25 * 9)) := by
  decide +kernel

/-- The group row of odd group `30` (modes `579`, …, `586`) plus the bias. -/
def oddCwLit30 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 579 8) (zBias 256 (25 * 8))))

/-- The stored odd group `30` (kind `meridional`, degree `61`, modes `579 ≤ k < 587`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 8)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit30_eq :
    (oddCwLit30 : ℤ) = Int.add (groupCwRow oddCw 25 25 579 8) (zBias 256 (25 * 8)) := by
  decide +kernel

/-- The group row of odd group `31` (modes `587`, …, `593`) plus the bias. -/
def oddCwLit31 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 587 7) (zBias 256 (25 * 7))))

/-- The stored odd group `31` (kind `meridional`, degree `63`, modes `587 ≤ k < 594`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 7)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit31_eq :
    (oddCwLit31 : ℤ) = Int.add (groupCwRow oddCw 25 25 587 7) (zBias 256 (25 * 7)) := by
  decide +kernel

/-- The group row of odd group `32` (modes `594`, …, `600`) plus the bias. -/
def oddCwLit32 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 594 7) (zBias 256 (25 * 7))))

/-- The stored odd group `32` (kind `meridional`, degree `65`, modes `594 ≤ k < 601`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 7)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit32_eq :
    (oddCwLit32 : ℤ) = Int.add (groupCwRow oddCw 25 25 594 7) (zBias 256 (25 * 7)) := by
  decide +kernel

/-- The group row of odd group `33` (modes `601`, …, `606`) plus the bias. -/
def oddCwLit33 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 601 6) (zBias 256 (25 * 6))))

/-- The stored odd group `33` (kind `meridional`, degree `67`, modes `601 ≤ k < 607`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 6)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit33_eq :
    (oddCwLit33 : ℤ) = Int.add (groupCwRow oddCw 25 25 601 6) (zBias 256 (25 * 6)) := by
  decide +kernel

/-- The group row of odd group `34` (modes `607`, …, `612`) plus the bias. -/
def oddCwLit34 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 607 6) (zBias 256 (25 * 6))))

/-- The stored odd group `34` (kind `meridional`, degree `69`, modes `607 ≤ k < 613`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 6)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit34_eq :
    (oddCwLit34 : ℤ) = Int.add (groupCwRow oddCw 25 25 607 6) (zBias 256 (25 * 6)) := by
  decide +kernel

/-- The group row of odd group `35` (modes `613`, …, `617`) plus the bias. -/
def oddCwLit35 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 613 5) (zBias 256 (25 * 5))))

/-- The stored odd group `35` (kind `meridional`, degree `71`, modes `613 ≤ k < 618`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 5)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit35_eq :
    (oddCwLit35 : ℤ) = Int.add (groupCwRow oddCw 25 25 613 5) (zBias 256 (25 * 5)) := by
  decide +kernel

/-- The group row of odd group `36` (modes `618`, …, `622`) plus the bias. -/
def oddCwLit36 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 618 5) (zBias 256 (25 * 5))))

/-- The stored odd group `36` (kind `meridional`, degree `73`, modes `618 ≤ k < 623`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 5)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit36_eq :
    (oddCwLit36 : ℤ) = Int.add (groupCwRow oddCw 25 25 618 5) (zBias 256 (25 * 5)) := by
  decide +kernel

/-- The group row of odd group `37` (modes `623`, …, `626`) plus the bias. -/
def oddCwLit37 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 623 4) (zBias 256 (25 * 4))))

/-- The stored odd group `37` (kind `meridional`, degree `75`, modes `623 ≤ k < 627`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 4)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit37_eq :
    (oddCwLit37 : ℤ) = Int.add (groupCwRow oddCw 25 25 623 4) (zBias 256 (25 * 4)) := by
  decide +kernel

/-- The group row of odd group `38` (modes `627`, …, `630`) plus the bias. -/
def oddCwLit38 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 627 4) (zBias 256 (25 * 4))))

/-- The stored odd group `38` (kind `meridional`, degree `77`, modes `627 ≤ k < 631`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 4)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit38_eq :
    (oddCwLit38 : ℤ) = Int.add (groupCwRow oddCw 25 25 627 4) (zBias 256 (25 * 4)) := by
  decide +kernel

/-- The group row of odd group `39` (modes `631`, …, `633`) plus the bias. -/
def oddCwLit39 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 631 3) (zBias 256 (25 * 3))))

/-- The stored odd group `39` (kind `meridional`, degree `79`, modes `631 ≤ k < 634`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 3)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit39_eq :
    (oddCwLit39 : ℤ) = Int.add (groupCwRow oddCw 25 25 631 3) (zBias 256 (25 * 3)) := by
  decide +kernel

/-- The group row of odd group `40` (modes `634`, …, `636`) plus the bias. -/
def oddCwLit40 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 634 3) (zBias 256 (25 * 3))))

/-- The stored odd group `40` (kind `meridional`, degree `81`, modes `634 ≤ k < 637`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 3)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit40_eq :
    (oddCwLit40 : ℤ) = Int.add (groupCwRow oddCw 25 25 634 3) (zBias 256 (25 * 3)) := by
  decide +kernel

/-- The group row of odd group `41` (modes `637`, …, `638`) plus the bias. -/
def oddCwLit41 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 637 2) (zBias 256 (25 * 2))))

/-- The stored odd group `41` (kind `meridional`, degree `83`, modes `637 ≤ k < 639`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 2)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit41_eq :
    (oddCwLit41 : ℤ) = Int.add (groupCwRow oddCw 25 25 637 2) (zBias 256 (25 * 2)) := by
  decide +kernel

/-- The group row of odd group `42` (modes `639`, …, `640`) plus the bias. -/
def oddCwLit42 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 639 2) (zBias 256 (25 * 2))))

/-- The stored odd group `42` (kind `meridional`, degree `85`, modes `639 ≤ k < 641`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 2)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit42_eq :
    (oddCwLit42 : ℤ) = Int.add (groupCwRow oddCw 25 25 639 2) (zBias 256 (25 * 2)) := by
  decide +kernel

/-- The group row of odd group `43` (modes `641`, …, `642`) plus the bias. -/
def oddCwLit43 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 641 2) (zBias 256 (25 * 2))))

/-- The stored odd group `43` (kind `meridional`, degree `87`, modes `641 ≤ k < 643`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 2)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit43_eq :
    (oddCwLit43 : ℤ) = Int.add (groupCwRow oddCw 25 25 641 2) (zBias 256 (25 * 2)) := by
  decide +kernel

/-- The group row of odd group `44` (modes `643`, …, `643`) plus the bias. -/
def oddCwLit44 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 643 1) (zBias 256 (25 * 1))))

/-- The stored odd group `44` (kind `meridional`, degree `89`, modes `643 ≤ k < 644`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 1)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit44_eq :
    (oddCwLit44 : ℤ) = Int.add (groupCwRow oddCw 25 25 643 1) (zBias 256 (25 * 1)) := by
  decide +kernel

/-- The group row of odd group `45` (modes `644`, …, `644`) plus the bias. -/
def oddCwLit45 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 644 1) (zBias 256 (25 * 1))))

/-- The stored odd group `45` (kind `meridional`, degree `91`, modes `644 ≤ k < 645`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 1)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit45_eq :
    (oddCwLit45 : ℤ) = Int.add (groupCwRow oddCw 25 25 644 1) (zBias 256 (25 * 1)) := by
  decide +kernel

/-- The group row of odd group `46` (modes `645`, …, `645`) plus the bias. -/
def oddCwLit46 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 645 1) (zBias 256 (25 * 1))))

/-- The stored odd group `46` (kind `meridional`, degree `93`, modes `645 ≤ k < 646`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 1)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit46_eq :
    (oddCwLit46 : ℤ) = Int.add (groupCwRow oddCw 25 25 645 1) (zBias 256 (25 * 1)) := by
  decide +kernel

/-- The group row of odd group `47` (modes `646`, …, `646`) plus the bias. -/
def oddCwLit47 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 646 1) (zBias 256 (25 * 1))))

/-- The stored odd group `47` (kind `meridional`, degree `95`, modes `646 ≤ k < 647`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 1)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit47_eq :
    (oddCwLit47 : ℤ) = Int.add (groupCwRow oddCw 25 25 646 1) (zBias 256 (25 * 1)) := by
  decide +kernel

/-- The group row of odd group `48` (modes `647`, …, `677`) plus the bias. -/
def oddCwLit48 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 647 31) (zBias 256 (25 * 31))))

/-- The stored odd group `48` (kind `azimuthal`, degree `2`, modes `647 ≤ k < 678`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 31)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit48_eq :
    (oddCwLit48 : ℤ) = Int.add (groupCwRow oddCw 25 25 647 31) (zBias 256 (25 * 31)) := by
  decide +kernel

/-- The group row of odd group `49` (modes `678`, …, `707`) plus the bias. -/
def oddCwLit49 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 678 30) (zBias 256 (25 * 30))))

/-- The stored odd group `49` (kind `azimuthal`, degree `4`, modes `678 ≤ k < 708`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 30)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit49_eq :
    (oddCwLit49 : ℤ) = Int.add (groupCwRow oddCw 25 25 678 30) (zBias 256 (25 * 30)) := by
  decide +kernel

/-- The group row of odd group `50` (modes `708`, …, `736`) plus the bias. -/
def oddCwLit50 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 708 29) (zBias 256 (25 * 29))))

/-- The stored odd group `50` (kind `azimuthal`, degree `6`, modes `708 ≤ k < 737`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 29)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit50_eq :
    (oddCwLit50 : ℤ) = Int.add (groupCwRow oddCw 25 25 708 29) (zBias 256 (25 * 29)) := by
  decide +kernel

/-- The group row of odd group `51` (modes `737`, …, `764`) plus the bias. -/
def oddCwLit51 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 737 28) (zBias 256 (25 * 28))))

/-- The stored odd group `51` (kind `azimuthal`, degree `8`, modes `737 ≤ k < 765`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 28)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit51_eq :
    (oddCwLit51 : ℤ) = Int.add (groupCwRow oddCw 25 25 737 28) (zBias 256 (25 * 28)) := by
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
