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
# Group rows of the even sector, part 4

The group rows `groupCwRow evenCw 20 19 start size` of the even mode groups
64 to 95 as biased natural literals computed during elaboration, each
checked by the kernel.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The group row of even group `64` (modes `1019`, …, `1035`) plus the bias. -/
def evenCwLit64 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1019 17) (zBias 256 (20 * 17))))

/-- The stored even group `64` (kind `azimuthal`, degree `33`, modes `1019 ≤ k < 1036`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 17)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit64_eq :
    (evenCwLit64 : ℤ) = Int.add (groupCwRow evenCw 20 19 1019 17) (zBias 256 (20 * 17)) := by
  decide +kernel

/-- The group row of even group `65` (modes `1036`, …, `1051`) plus the bias. -/
def evenCwLit65 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1036 16) (zBias 256 (20 * 16))))

/-- The stored even group `65` (kind `azimuthal`, degree `35`, modes `1036 ≤ k < 1052`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 16)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit65_eq :
    (evenCwLit65 : ℤ) = Int.add (groupCwRow evenCw 20 19 1036 16) (zBias 256 (20 * 16)) := by
  decide +kernel

/-- The group row of even group `66` (modes `1052`, …, `1067`) plus the bias. -/
def evenCwLit66 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1052 16) (zBias 256 (20 * 16))))

/-- The stored even group `66` (kind `azimuthal`, degree `37`, modes `1052 ≤ k < 1068`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 16)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit66_eq :
    (evenCwLit66 : ℤ) = Int.add (groupCwRow evenCw 20 19 1052 16) (zBias 256 (20 * 16)) := by
  decide +kernel

/-- The group row of even group `67` (modes `1068`, …, `1082`) plus the bias. -/
def evenCwLit67 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1068 15) (zBias 256 (20 * 15))))

/-- The stored even group `67` (kind `azimuthal`, degree `39`, modes `1068 ≤ k < 1083`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 15)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit67_eq :
    (evenCwLit67 : ℤ) = Int.add (groupCwRow evenCw 20 19 1068 15) (zBias 256 (20 * 15)) := by
  decide +kernel

/-- The group row of even group `68` (modes `1083`, …, `1096`) plus the bias. -/
def evenCwLit68 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1083 14) (zBias 256 (20 * 14))))

/-- The stored even group `68` (kind `azimuthal`, degree `41`, modes `1083 ≤ k < 1097`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 14)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit68_eq :
    (evenCwLit68 : ℤ) = Int.add (groupCwRow evenCw 20 19 1083 14) (zBias 256 (20 * 14)) := by
  decide +kernel

/-- The group row of even group `69` (modes `1097`, …, `1109`) plus the bias. -/
def evenCwLit69 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1097 13) (zBias 256 (20 * 13))))

/-- The stored even group `69` (kind `azimuthal`, degree `43`, modes `1097 ≤ k < 1110`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 13)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit69_eq :
    (evenCwLit69 : ℤ) = Int.add (groupCwRow evenCw 20 19 1097 13) (zBias 256 (20 * 13)) := by
  decide +kernel

/-- The group row of even group `70` (modes `1110`, …, `1122`) plus the bias. -/
def evenCwLit70 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1110 13) (zBias 256 (20 * 13))))

/-- The stored even group `70` (kind `azimuthal`, degree `45`, modes `1110 ≤ k < 1123`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 13)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit70_eq :
    (evenCwLit70 : ℤ) = Int.add (groupCwRow evenCw 20 19 1110 13) (zBias 256 (20 * 13)) := by
  decide +kernel

/-- The group row of even group `71` (modes `1123`, …, `1134`) plus the bias. -/
def evenCwLit71 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1123 12) (zBias 256 (20 * 12))))

/-- The stored even group `71` (kind `azimuthal`, degree `47`, modes `1123 ≤ k < 1135`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 12)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit71_eq :
    (evenCwLit71 : ℤ) = Int.add (groupCwRow evenCw 20 19 1123 12) (zBias 256 (20 * 12)) := by
  decide +kernel

/-- The group row of even group `72` (modes `1135`, …, `1145`) plus the bias. -/
def evenCwLit72 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1135 11) (zBias 256 (20 * 11))))

/-- The stored even group `72` (kind `azimuthal`, degree `49`, modes `1135 ≤ k < 1146`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 11)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit72_eq :
    (evenCwLit72 : ℤ) = Int.add (groupCwRow evenCw 20 19 1135 11) (zBias 256 (20 * 11)) := by
  decide +kernel

/-- The group row of even group `73` (modes `1146`, …, `1156`) plus the bias. -/
def evenCwLit73 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1146 11) (zBias 256 (20 * 11))))

/-- The stored even group `73` (kind `azimuthal`, degree `51`, modes `1146 ≤ k < 1157`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 11)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit73_eq :
    (evenCwLit73 : ℤ) = Int.add (groupCwRow evenCw 20 19 1146 11) (zBias 256 (20 * 11)) := by
  decide +kernel

/-- The group row of even group `74` (modes `1157`, …, `1166`) plus the bias. -/
def evenCwLit74 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1157 10) (zBias 256 (20 * 10))))

/-- The stored even group `74` (kind `azimuthal`, degree `53`, modes `1157 ≤ k < 1167`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 10)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit74_eq :
    (evenCwLit74 : ℤ) = Int.add (groupCwRow evenCw 20 19 1157 10) (zBias 256 (20 * 10)) := by
  decide +kernel

/-- The group row of even group `75` (modes `1167`, …, `1175`) plus the bias. -/
def evenCwLit75 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1167 9) (zBias 256 (20 * 9))))

/-- The stored even group `75` (kind `azimuthal`, degree `55`, modes `1167 ≤ k < 1176`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 9)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit75_eq :
    (evenCwLit75 : ℤ) = Int.add (groupCwRow evenCw 20 19 1167 9) (zBias 256 (20 * 9)) := by
  decide +kernel

/-- The group row of even group `76` (modes `1176`, …, `1184`) plus the bias. -/
def evenCwLit76 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1176 9) (zBias 256 (20 * 9))))

/-- The stored even group `76` (kind `azimuthal`, degree `57`, modes `1176 ≤ k < 1185`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 9)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit76_eq :
    (evenCwLit76 : ℤ) = Int.add (groupCwRow evenCw 20 19 1176 9) (zBias 256 (20 * 9)) := by
  decide +kernel

/-- The group row of even group `77` (modes `1185`, …, `1192`) plus the bias. -/
def evenCwLit77 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1185 8) (zBias 256 (20 * 8))))

/-- The stored even group `77` (kind `azimuthal`, degree `59`, modes `1185 ≤ k < 1193`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 8)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit77_eq :
    (evenCwLit77 : ℤ) = Int.add (groupCwRow evenCw 20 19 1185 8) (zBias 256 (20 * 8)) := by
  decide +kernel

/-- The group row of even group `78` (modes `1193`, …, `1200`) plus the bias. -/
def evenCwLit78 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1193 8) (zBias 256 (20 * 8))))

/-- The stored even group `78` (kind `azimuthal`, degree `61`, modes `1193 ≤ k < 1201`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 8)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit78_eq :
    (evenCwLit78 : ℤ) = Int.add (groupCwRow evenCw 20 19 1193 8) (zBias 256 (20 * 8)) := by
  decide +kernel

/-- The group row of even group `79` (modes `1201`, …, `1207`) plus the bias. -/
def evenCwLit79 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1201 7) (zBias 256 (20 * 7))))

/-- The stored even group `79` (kind `azimuthal`, degree `63`, modes `1201 ≤ k < 1208`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 7)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit79_eq :
    (evenCwLit79 : ℤ) = Int.add (groupCwRow evenCw 20 19 1201 7) (zBias 256 (20 * 7)) := by
  decide +kernel

/-- The group row of even group `80` (modes `1208`, …, `1213`) plus the bias. -/
def evenCwLit80 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1208 6) (zBias 256 (20 * 6))))

/-- The stored even group `80` (kind `azimuthal`, degree `65`, modes `1208 ≤ k < 1214`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 6)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit80_eq :
    (evenCwLit80 : ℤ) = Int.add (groupCwRow evenCw 20 19 1208 6) (zBias 256 (20 * 6)) := by
  decide +kernel

/-- The group row of even group `81` (modes `1214`, …, `1219`) plus the bias. -/
def evenCwLit81 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1214 6) (zBias 256 (20 * 6))))

/-- The stored even group `81` (kind `azimuthal`, degree `67`, modes `1214 ≤ k < 1220`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 6)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit81_eq :
    (evenCwLit81 : ℤ) = Int.add (groupCwRow evenCw 20 19 1214 6) (zBias 256 (20 * 6)) := by
  decide +kernel

/-- The group row of even group `82` (modes `1220`, …, `1224`) plus the bias. -/
def evenCwLit82 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1220 5) (zBias 256 (20 * 5))))

/-- The stored even group `82` (kind `azimuthal`, degree `69`, modes `1220 ≤ k < 1225`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 5)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit82_eq :
    (evenCwLit82 : ℤ) = Int.add (groupCwRow evenCw 20 19 1220 5) (zBias 256 (20 * 5)) := by
  decide +kernel

/-- The group row of even group `83` (modes `1225`, …, `1229`) plus the bias. -/
def evenCwLit83 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1225 5) (zBias 256 (20 * 5))))

/-- The stored even group `83` (kind `azimuthal`, degree `71`, modes `1225 ≤ k < 1230`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 5)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit83_eq :
    (evenCwLit83 : ℤ) = Int.add (groupCwRow evenCw 20 19 1225 5) (zBias 256 (20 * 5)) := by
  decide +kernel

/-- The group row of even group `84` (modes `1230`, …, `1233`) plus the bias. -/
def evenCwLit84 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1230 4) (zBias 256 (20 * 4))))

/-- The stored even group `84` (kind `azimuthal`, degree `73`, modes `1230 ≤ k < 1234`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 4)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit84_eq :
    (evenCwLit84 : ℤ) = Int.add (groupCwRow evenCw 20 19 1230 4) (zBias 256 (20 * 4)) := by
  decide +kernel

/-- The group row of even group `85` (modes `1234`, …, `1237`) plus the bias. -/
def evenCwLit85 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1234 4) (zBias 256 (20 * 4))))

/-- The stored even group `85` (kind `azimuthal`, degree `75`, modes `1234 ≤ k < 1238`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 4)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit85_eq :
    (evenCwLit85 : ℤ) = Int.add (groupCwRow evenCw 20 19 1234 4) (zBias 256 (20 * 4)) := by
  decide +kernel

/-- The group row of even group `86` (modes `1238`, …, `1240`) plus the bias. -/
def evenCwLit86 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1238 3) (zBias 256 (20 * 3))))

/-- The stored even group `86` (kind `azimuthal`, degree `77`, modes `1238 ≤ k < 1241`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 3)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit86_eq :
    (evenCwLit86 : ℤ) = Int.add (groupCwRow evenCw 20 19 1238 3) (zBias 256 (20 * 3)) := by
  decide +kernel

/-- The group row of even group `87` (modes `1241`, …, `1243`) plus the bias. -/
def evenCwLit87 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1241 3) (zBias 256 (20 * 3))))

/-- The stored even group `87` (kind `azimuthal`, degree `79`, modes `1241 ≤ k < 1244`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 3)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit87_eq :
    (evenCwLit87 : ℤ) = Int.add (groupCwRow evenCw 20 19 1241 3) (zBias 256 (20 * 3)) := by
  decide +kernel

/-- The group row of even group `88` (modes `1244`, …, `1246`) plus the bias. -/
def evenCwLit88 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1244 3) (zBias 256 (20 * 3))))

/-- The stored even group `88` (kind `azimuthal`, degree `81`, modes `1244 ≤ k < 1247`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 3)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit88_eq :
    (evenCwLit88 : ℤ) = Int.add (groupCwRow evenCw 20 19 1244 3) (zBias 256 (20 * 3)) := by
  decide +kernel

/-- The group row of even group `89` (modes `1247`, …, `1248`) plus the bias. -/
def evenCwLit89 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1247 2) (zBias 256 (20 * 2))))

/-- The stored even group `89` (kind `azimuthal`, degree `83`, modes `1247 ≤ k < 1249`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 2)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit89_eq :
    (evenCwLit89 : ℤ) = Int.add (groupCwRow evenCw 20 19 1247 2) (zBias 256 (20 * 2)) := by
  decide +kernel

/-- The group row of even group `90` (modes `1249`, …, `1250`) plus the bias. -/
def evenCwLit90 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1249 2) (zBias 256 (20 * 2))))

/-- The stored even group `90` (kind `azimuthal`, degree `85`, modes `1249 ≤ k < 1251`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 2)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit90_eq :
    (evenCwLit90 : ℤ) = Int.add (groupCwRow evenCw 20 19 1249 2) (zBias 256 (20 * 2)) := by
  decide +kernel

/-- The group row of even group `91` (modes `1251`, …, `1252`) plus the bias. -/
def evenCwLit91 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1251 2) (zBias 256 (20 * 2))))

/-- The stored even group `91` (kind `azimuthal`, degree `87`, modes `1251 ≤ k < 1253`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 2)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit91_eq :
    (evenCwLit91 : ℤ) = Int.add (groupCwRow evenCw 20 19 1251 2) (zBias 256 (20 * 2)) := by
  decide +kernel

/-- The group row of even group `92` (modes `1253`, …, `1253`) plus the bias. -/
def evenCwLit92 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1253 1) (zBias 256 (20 * 1))))

/-- The stored even group `92` (kind `azimuthal`, degree `89`, modes `1253 ≤ k < 1254`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 1)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit92_eq :
    (evenCwLit92 : ℤ) = Int.add (groupCwRow evenCw 20 19 1253 1) (zBias 256 (20 * 1)) := by
  decide +kernel

/-- The group row of even group `93` (modes `1254`, …, `1254`) plus the bias. -/
def evenCwLit93 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1254 1) (zBias 256 (20 * 1))))

/-- The stored even group `93` (kind `azimuthal`, degree `91`, modes `1254 ≤ k < 1255`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 1)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit93_eq :
    (evenCwLit93 : ℤ) = Int.add (groupCwRow evenCw 20 19 1254 1) (zBias 256 (20 * 1)) := by
  decide +kernel

/-- The group row of even group `94` (modes `1255`, …, `1255`) plus the bias. -/
def evenCwLit94 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1255 1) (zBias 256 (20 * 1))))

/-- The stored even group `94` (kind `azimuthal`, degree `93`, modes `1255 ≤ k < 1256`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 1)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit94_eq :
    (evenCwLit94 : ℤ) = Int.add (groupCwRow evenCw 20 19 1255 1) (zBias 256 (20 * 1)) := by
  decide +kernel

/-- The group row of even group `95` (modes `1256`, …, `1256`) plus the bias. -/
def evenCwLit95 : ℕ :=
  computed_nat% (Int.toNat (Int.add (groupCwRow evenCw 20 19 1256 1) (zBias 256 (20 * 1))))

/-- The stored even group `95` (kind `azimuthal`, degree `95`, modes `1256 ≤ k < 1257`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 (20 * 1)`. The field stride is `20` for `19`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem evenCwLit95_eq :
    (evenCwLit95 : ℤ) = Int.add (groupCwRow evenCw 20 19 1256 1) (zBias 256 (20 * 1)) := by
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
