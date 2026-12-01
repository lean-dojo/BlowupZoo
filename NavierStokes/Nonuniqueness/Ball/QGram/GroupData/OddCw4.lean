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
# Group rows of the odd sector, part 4

The group rows `groupCwRow oddCw 25 25 start size` of the odd mode groups
63 to 94 as biased natural literals computed during elaboration, each
checked by the kernel.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The group row of odd group `63` (modes `1013`, …, `1030`) plus the bias. -/
def oddCwLit63 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1013 18) (zBias 256 (25 * 18))))

/-- The stored odd group `63` (kind `azimuthal`, degree `32`, modes `1013 ≤ k < 1031`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 18)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit63_eq :
    (oddCwLit63 : ℤ) = Int.add (groupCwRow oddCw 25 25 1013 18) (zBias 256 (25 * 18)) := by
  decide +kernel

/-- The group row of odd group `64` (modes `1031`, …, `1047`) plus the bias. -/
def oddCwLit64 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1031 17) (zBias 256 (25 * 17))))

/-- The stored odd group `64` (kind `azimuthal`, degree `34`, modes `1031 ≤ k < 1048`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 17)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit64_eq :
    (oddCwLit64 : ℤ) = Int.add (groupCwRow oddCw 25 25 1031 17) (zBias 256 (25 * 17)) := by
  decide +kernel

/-- The group row of odd group `65` (modes `1048`, …, `1063`) plus the bias. -/
def oddCwLit65 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1048 16) (zBias 256 (25 * 16))))

/-- The stored odd group `65` (kind `azimuthal`, degree `36`, modes `1048 ≤ k < 1064`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 16)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit65_eq :
    (oddCwLit65 : ℤ) = Int.add (groupCwRow oddCw 25 25 1048 16) (zBias 256 (25 * 16)) := by
  decide +kernel

/-- The group row of odd group `66` (modes `1064`, …, `1078`) plus the bias. -/
def oddCwLit66 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1064 15) (zBias 256 (25 * 15))))

/-- The stored odd group `66` (kind `azimuthal`, degree `38`, modes `1064 ≤ k < 1079`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 15)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit66_eq :
    (oddCwLit66 : ℤ) = Int.add (groupCwRow oddCw 25 25 1064 15) (zBias 256 (25 * 15)) := by
  decide +kernel

/-- The group row of odd group `67` (modes `1079`, …, `1092`) plus the bias. -/
def oddCwLit67 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1079 14) (zBias 256 (25 * 14))))

/-- The stored odd group `67` (kind `azimuthal`, degree `40`, modes `1079 ≤ k < 1093`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 14)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit67_eq :
    (oddCwLit67 : ℤ) = Int.add (groupCwRow oddCw 25 25 1079 14) (zBias 256 (25 * 14)) := by
  decide +kernel

/-- The group row of odd group `68` (modes `1093`, …, `1106`) plus the bias. -/
def oddCwLit68 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1093 14) (zBias 256 (25 * 14))))

/-- The stored odd group `68` (kind `azimuthal`, degree `42`, modes `1093 ≤ k < 1107`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 14)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit68_eq :
    (oddCwLit68 : ℤ) = Int.add (groupCwRow oddCw 25 25 1093 14) (zBias 256 (25 * 14)) := by
  decide +kernel

/-- The group row of odd group `69` (modes `1107`, …, `1119`) plus the bias. -/
def oddCwLit69 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1107 13) (zBias 256 (25 * 13))))

/-- The stored odd group `69` (kind `azimuthal`, degree `44`, modes `1107 ≤ k < 1120`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 13)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit69_eq :
    (oddCwLit69 : ℤ) = Int.add (groupCwRow oddCw 25 25 1107 13) (zBias 256 (25 * 13)) := by
  decide +kernel

/-- The group row of odd group `70` (modes `1120`, …, `1131`) plus the bias. -/
def oddCwLit70 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1120 12) (zBias 256 (25 * 12))))

/-- The stored odd group `70` (kind `azimuthal`, degree `46`, modes `1120 ≤ k < 1132`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 12)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit70_eq :
    (oddCwLit70 : ℤ) = Int.add (groupCwRow oddCw 25 25 1120 12) (zBias 256 (25 * 12)) := by
  decide +kernel

/-- The group row of odd group `71` (modes `1132`, …, `1143`) plus the bias. -/
def oddCwLit71 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1132 12) (zBias 256 (25 * 12))))

/-- The stored odd group `71` (kind `azimuthal`, degree `48`, modes `1132 ≤ k < 1144`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 12)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit71_eq :
    (oddCwLit71 : ℤ) = Int.add (groupCwRow oddCw 25 25 1132 12) (zBias 256 (25 * 12)) := by
  decide +kernel

/-- The group row of odd group `72` (modes `1144`, …, `1154`) plus the bias. -/
def oddCwLit72 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1144 11) (zBias 256 (25 * 11))))

/-- The stored odd group `72` (kind `azimuthal`, degree `50`, modes `1144 ≤ k < 1155`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 11)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit72_eq :
    (oddCwLit72 : ℤ) = Int.add (groupCwRow oddCw 25 25 1144 11) (zBias 256 (25 * 11)) := by
  decide +kernel

/-- The group row of odd group `73` (modes `1155`, …, `1164`) plus the bias. -/
def oddCwLit73 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1155 10) (zBias 256 (25 * 10))))

/-- The stored odd group `73` (kind `azimuthal`, degree `52`, modes `1155 ≤ k < 1165`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 10)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit73_eq :
    (oddCwLit73 : ℤ) = Int.add (groupCwRow oddCw 25 25 1155 10) (zBias 256 (25 * 10)) := by
  decide +kernel

/-- The group row of odd group `74` (modes `1165`, …, `1174`) plus the bias. -/
def oddCwLit74 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1165 10) (zBias 256 (25 * 10))))

/-- The stored odd group `74` (kind `azimuthal`, degree `54`, modes `1165 ≤ k < 1175`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 10)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit74_eq :
    (oddCwLit74 : ℤ) = Int.add (groupCwRow oddCw 25 25 1165 10) (zBias 256 (25 * 10)) := by
  decide +kernel

/-- The group row of odd group `75` (modes `1175`, …, `1183`) plus the bias. -/
def oddCwLit75 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1175 9) (zBias 256 (25 * 9))))

/-- The stored odd group `75` (kind `azimuthal`, degree `56`, modes `1175 ≤ k < 1184`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 9)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit75_eq :
    (oddCwLit75 : ℤ) = Int.add (groupCwRow oddCw 25 25 1175 9) (zBias 256 (25 * 9)) := by
  decide +kernel

/-- The group row of odd group `76` (modes `1184`, …, `1191`) plus the bias. -/
def oddCwLit76 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1184 8) (zBias 256 (25 * 8))))

/-- The stored odd group `76` (kind `azimuthal`, degree `58`, modes `1184 ≤ k < 1192`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 8)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit76_eq :
    (oddCwLit76 : ℤ) = Int.add (groupCwRow oddCw 25 25 1184 8) (zBias 256 (25 * 8)) := by
  decide +kernel

/-- The group row of odd group `77` (modes `1192`, …, `1199`) plus the bias. -/
def oddCwLit77 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1192 8) (zBias 256 (25 * 8))))

/-- The stored odd group `77` (kind `azimuthal`, degree `60`, modes `1192 ≤ k < 1200`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 8)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit77_eq :
    (oddCwLit77 : ℤ) = Int.add (groupCwRow oddCw 25 25 1192 8) (zBias 256 (25 * 8)) := by
  decide +kernel

/-- The group row of odd group `78` (modes `1200`, …, `1206`) plus the bias. -/
def oddCwLit78 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1200 7) (zBias 256 (25 * 7))))

/-- The stored odd group `78` (kind `azimuthal`, degree `62`, modes `1200 ≤ k < 1207`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 7)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit78_eq :
    (oddCwLit78 : ℤ) = Int.add (groupCwRow oddCw 25 25 1200 7) (zBias 256 (25 * 7)) := by
  decide +kernel

/-- The group row of odd group `79` (modes `1207`, …, `1213`) plus the bias. -/
def oddCwLit79 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1207 7) (zBias 256 (25 * 7))))

/-- The stored odd group `79` (kind `azimuthal`, degree `64`, modes `1207 ≤ k < 1214`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 7)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit79_eq :
    (oddCwLit79 : ℤ) = Int.add (groupCwRow oddCw 25 25 1207 7) (zBias 256 (25 * 7)) := by
  decide +kernel

/-- The group row of odd group `80` (modes `1214`, …, `1219`) plus the bias. -/
def oddCwLit80 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1214 6) (zBias 256 (25 * 6))))

/-- The stored odd group `80` (kind `azimuthal`, degree `66`, modes `1214 ≤ k < 1220`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 6)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit80_eq :
    (oddCwLit80 : ℤ) = Int.add (groupCwRow oddCw 25 25 1214 6) (zBias 256 (25 * 6)) := by
  decide +kernel

/-- The group row of odd group `81` (modes `1220`, …, `1225`) plus the bias. -/
def oddCwLit81 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1220 6) (zBias 256 (25 * 6))))

/-- The stored odd group `81` (kind `azimuthal`, degree `68`, modes `1220 ≤ k < 1226`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 6)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit81_eq :
    (oddCwLit81 : ℤ) = Int.add (groupCwRow oddCw 25 25 1220 6) (zBias 256 (25 * 6)) := by
  decide +kernel

/-- The group row of odd group `82` (modes `1226`, …, `1230`) plus the bias. -/
def oddCwLit82 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1226 5) (zBias 256 (25 * 5))))

/-- The stored odd group `82` (kind `azimuthal`, degree `70`, modes `1226 ≤ k < 1231`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 5)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit82_eq :
    (oddCwLit82 : ℤ) = Int.add (groupCwRow oddCw 25 25 1226 5) (zBias 256 (25 * 5)) := by
  decide +kernel

/-- The group row of odd group `83` (modes `1231`, …, `1235`) plus the bias. -/
def oddCwLit83 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1231 5) (zBias 256 (25 * 5))))

/-- The stored odd group `83` (kind `azimuthal`, degree `72`, modes `1231 ≤ k < 1236`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 5)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit83_eq :
    (oddCwLit83 : ℤ) = Int.add (groupCwRow oddCw 25 25 1231 5) (zBias 256 (25 * 5)) := by
  decide +kernel

/-- The group row of odd group `84` (modes `1236`, …, `1239`) plus the bias. -/
def oddCwLit84 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1236 4) (zBias 256 (25 * 4))))

/-- The stored odd group `84` (kind `azimuthal`, degree `74`, modes `1236 ≤ k < 1240`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 4)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit84_eq :
    (oddCwLit84 : ℤ) = Int.add (groupCwRow oddCw 25 25 1236 4) (zBias 256 (25 * 4)) := by
  decide +kernel

/-- The group row of odd group `85` (modes `1240`, …, `1243`) plus the bias. -/
def oddCwLit85 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1240 4) (zBias 256 (25 * 4))))

/-- The stored odd group `85` (kind `azimuthal`, degree `76`, modes `1240 ≤ k < 1244`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 4)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit85_eq :
    (oddCwLit85 : ℤ) = Int.add (groupCwRow oddCw 25 25 1240 4) (zBias 256 (25 * 4)) := by
  decide +kernel

/-- The group row of odd group `86` (modes `1244`, …, `1246`) plus the bias. -/
def oddCwLit86 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1244 3) (zBias 256 (25 * 3))))

/-- The stored odd group `86` (kind `azimuthal`, degree `78`, modes `1244 ≤ k < 1247`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 3)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit86_eq :
    (oddCwLit86 : ℤ) = Int.add (groupCwRow oddCw 25 25 1244 3) (zBias 256 (25 * 3)) := by
  decide +kernel

/-- The group row of odd group `87` (modes `1247`, …, `1249`) plus the bias. -/
def oddCwLit87 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1247 3) (zBias 256 (25 * 3))))

/-- The stored odd group `87` (kind `azimuthal`, degree `80`, modes `1247 ≤ k < 1250`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 3)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit87_eq :
    (oddCwLit87 : ℤ) = Int.add (groupCwRow oddCw 25 25 1247 3) (zBias 256 (25 * 3)) := by
  decide +kernel

/-- The group row of odd group `88` (modes `1250`, …, `1251`) plus the bias. -/
def oddCwLit88 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1250 2) (zBias 256 (25 * 2))))

/-- The stored odd group `88` (kind `azimuthal`, degree `82`, modes `1250 ≤ k < 1252`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 2)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit88_eq :
    (oddCwLit88 : ℤ) = Int.add (groupCwRow oddCw 25 25 1250 2) (zBias 256 (25 * 2)) := by
  decide +kernel

/-- The group row of odd group `89` (modes `1252`, …, `1253`) plus the bias. -/
def oddCwLit89 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1252 2) (zBias 256 (25 * 2))))

/-- The stored odd group `89` (kind `azimuthal`, degree `84`, modes `1252 ≤ k < 1254`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 2)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit89_eq :
    (oddCwLit89 : ℤ) = Int.add (groupCwRow oddCw 25 25 1252 2) (zBias 256 (25 * 2)) := by
  decide +kernel

/-- The group row of odd group `90` (modes `1254`, …, `1255`) plus the bias. -/
def oddCwLit90 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1254 2) (zBias 256 (25 * 2))))

/-- The stored odd group `90` (kind `azimuthal`, degree `86`, modes `1254 ≤ k < 1256`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 2)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit90_eq :
    (oddCwLit90 : ℤ) = Int.add (groupCwRow oddCw 25 25 1254 2) (zBias 256 (25 * 2)) := by
  decide +kernel

/-- The group row of odd group `91` (modes `1256`, …, `1256`) plus the bias. -/
def oddCwLit91 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1256 1) (zBias 256 (25 * 1))))

/-- The stored odd group `91` (kind `azimuthal`, degree `88`, modes `1256 ≤ k < 1257`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 1)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit91_eq :
    (oddCwLit91 : ℤ) = Int.add (groupCwRow oddCw 25 25 1256 1) (zBias 256 (25 * 1)) := by
  decide +kernel

/-- The group row of odd group `92` (modes `1257`, …, `1257`) plus the bias. -/
def oddCwLit92 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1257 1) (zBias 256 (25 * 1))))

/-- The stored odd group `92` (kind `azimuthal`, degree `90`, modes `1257 ≤ k < 1258`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 1)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit92_eq :
    (oddCwLit92 : ℤ) = Int.add (groupCwRow oddCw 25 25 1257 1) (zBias 256 (25 * 1)) := by
  decide +kernel

/-- The group row of odd group `93` (modes `1258`, …, `1258`) plus the bias. -/
def oddCwLit93 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1258 1) (zBias 256 (25 * 1))))

/-- The stored odd group `93` (kind `azimuthal`, degree `92`, modes `1258 ≤ k < 1259`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 1)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit93_eq :
    (oddCwLit93 : ℤ) = Int.add (groupCwRow oddCw 25 25 1258 1) (zBias 256 (25 * 1)) := by
  decide +kernel

/-- The group row of odd group `94` (modes `1259`, …, `1259`) plus the bias. -/
def oddCwLit94 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow oddCw 25 25 1259 1) (zBias 256 (25 * 1))))

/-- The stored odd group `94` (kind `azimuthal`, degree `94`, modes `1259 ≤ k < 1260`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (25 * 1)`. The field stride is `25` for `25`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem oddCwLit94_eq :
    (oddCwLit94 : ℤ) = Int.add (groupCwRow oddCw 25 25 1259 1) (zBias 256 (25 * 1)) := by
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
