/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothRow
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothRow -- shake: keep

/-!
# The stored sawtooth word sums are checked, points 1004 to 2007

## Motivation

Are the stored numbers of the points 1004 to 2007 the sawtooth word sums of these points?

## The idea

Yes. For each point the kernel evaluates `sawtoothWordSum` from the table of the mesh `2008`, a
sum of 4016 rounded quotients, and compares it with the stored number. One declaration tests
8 points, each point in a kernel statement of its own (`cega [fast, batch := 1]`).

## Main results

* `sawtoothRow_range1004` (one example): the points `1004` to `1011`.
* `sawtoothRow_range1012` (one example): the points `1012` to `1019`.
* `sawtoothRow_range1020` (one example): the points `1020` to `1027`.
* `sawtoothRow_range1028` (one example): the points `1028` to `1035`.
* `sawtoothRow_range1036` (one example): the points `1036` to `1043`.
* `sawtoothRow_range1044` (one example): the points `1044` to `1051`.
* `sawtoothRow_range1052` (one example): the points `1052` to `1059`.
* `sawtoothRow_range1060` (one example): the points `1060` to `1067`.
* `sawtoothRow_range1068` (one example): the points `1068` to `1075`.
* `sawtoothRow_range1076` (one example): the points `1076` to `1083`.
* `sawtoothRow_range1084` (one example): the points `1084` to `1091`.
* `sawtoothRow_range1092` (one example): the points `1092` to `1099`.
* `sawtoothRow_range1100` (one example): the points `1100` to `1107`.
* `sawtoothRow_range1108` (one example): the points `1108` to `1115`.
* `sawtoothRow_range1116` (one example): the points `1116` to `1123`.
* `sawtoothRow_range1124` (one example): the points `1124` to `1131`.
* `sawtoothRow_range1132` (one example): the points `1132` to `1139`.
* `sawtoothRow_range1140` (one example): the points `1140` to `1147`.
* `sawtoothRow_range1148` (one example): the points `1148` to `1155`.
* `sawtoothRow_range1156` (one example): the points `1156` to `1163`.
* `sawtoothRow_range1164` (one example): the points `1164` to `1171`.
* `sawtoothRow_range1172` (one example): the points `1172` to `1179`.
* `sawtoothRow_range1180` (one example): the points `1180` to `1187`.
* `sawtoothRow_range1188` (one example): the points `1188` to `1195`.
* `sawtoothRow_range1196` (one example): the points `1196` to `1203`.
* `sawtoothRow_range1204` (one example): the points `1204` to `1211`.
* `sawtoothRow_range1212` (one example): the points `1212` to `1219`.
* `sawtoothRow_range1220` (one example): the points `1220` to `1227`.
* `sawtoothRow_range1228` (one example): the points `1228` to `1235`.
* `sawtoothRow_range1236` (one example): the points `1236` to `1243`.
* `sawtoothRow_range1244` (one example): the points `1244` to `1251`.
* `sawtoothRow_range1252` (one example): the points `1252` to `1259`.
* `sawtoothRow_range1260` (one example): the points `1260` to `1267`.
* `sawtoothRow_range1268` (one example): the points `1268` to `1275`.
* `sawtoothRow_range1276` (one example): the points `1276` to `1283`.
* `sawtoothRow_range1284` (one example): the points `1284` to `1291`.
* `sawtoothRow_range1292` (one example): the points `1292` to `1299`.
* `sawtoothRow_range1300` (one example): the points `1300` to `1307`.
* `sawtoothRow_range1308` (one example): the points `1308` to `1315`.
* `sawtoothRow_range1316` (one example): the points `1316` to `1323`.
* `sawtoothRow_range1324` (one example): the points `1324` to `1331`.
* `sawtoothRow_range1332` (one example): the points `1332` to `1339`.
* `sawtoothRow_range1340` (one example): the points `1340` to `1347`.
* `sawtoothRow_range1348` (one example): the points `1348` to `1355`.
* `sawtoothRow_range1356` (one example): the points `1356` to `1363`.
* `sawtoothRow_range1364` (one example): the points `1364` to `1371`.
* `sawtoothRow_range1372` (one example): the points `1372` to `1379`.
* `sawtoothRow_range1380` (one example): the points `1380` to `1387`.
* `sawtoothRow_range1388` (one example): the points `1388` to `1395`.
* `sawtoothRow_range1396` (one example): the points `1396` to `1403`.
* `sawtoothRow_range1404` (one example): the points `1404` to `1411`.
* `sawtoothRow_range1412` (one example): the points `1412` to `1419`.
* `sawtoothRow_range1420` (one example): the points `1420` to `1427`.
* `sawtoothRow_range1428` (one example): the points `1428` to `1435`.
* `sawtoothRow_range1436` (one example): the points `1436` to `1443`.
* `sawtoothRow_range1444` (one example): the points `1444` to `1451`.
* `sawtoothRow_range1452` (one example): the points `1452` to `1459`.
* `sawtoothRow_range1460` (one example): the points `1460` to `1467`.
* `sawtoothRow_range1468` (one example): the points `1468` to `1475`.
* `sawtoothRow_range1476` (one example): the points `1476` to `1483`.
* `sawtoothRow_range1484` (one example): the points `1484` to `1491`.
* `sawtoothRow_range1492` (one example): the points `1492` to `1499`.
* `sawtoothRow_range1500` (one example): the points `1500` to `1507`.
* `sawtoothRow_range1508` (one example): the points `1508` to `1515`.
* `sawtoothRow_range1516` (one example): the points `1516` to `1523`.
* `sawtoothRow_range1524` (one example): the points `1524` to `1531`.
* `sawtoothRow_range1532` (one example): the points `1532` to `1539`.
* `sawtoothRow_range1540` (one example): the points `1540` to `1547`.
* `sawtoothRow_range1548` (one example): the points `1548` to `1555`.
* `sawtoothRow_range1556` (one example): the points `1556` to `1563`.
* `sawtoothRow_range1564` (one example): the points `1564` to `1571`.
* `sawtoothRow_range1572` (one example): the points `1572` to `1579`.
* `sawtoothRow_range1580` (one example): the points `1580` to `1587`.
* `sawtoothRow_range1588` (one example): the points `1588` to `1595`.
* `sawtoothRow_range1596` (one example): the points `1596` to `1603`.
* `sawtoothRow_range1604` (one example): the points `1604` to `1611`.
* `sawtoothRow_range1612` (one example): the points `1612` to `1619`.
* `sawtoothRow_range1620` (one example): the points `1620` to `1627`.
* `sawtoothRow_range1628` (one example): the points `1628` to `1635`.
* `sawtoothRow_range1636` (one example): the points `1636` to `1643`.
* `sawtoothRow_range1644` (one example): the points `1644` to `1651`.
* `sawtoothRow_range1652` (one example): the points `1652` to `1659`.
* `sawtoothRow_range1660` (one example): the points `1660` to `1667`.
* `sawtoothRow_range1668` (one example): the points `1668` to `1675`.
* `sawtoothRow_range1676` (one example): the points `1676` to `1683`.
* `sawtoothRow_range1684` (one example): the points `1684` to `1691`.
* `sawtoothRow_range1692` (one example): the points `1692` to `1699`.
* `sawtoothRow_range1700` (one example): the points `1700` to `1707`.
* `sawtoothRow_range1708` (one example): the points `1708` to `1715`.
* `sawtoothRow_range1716` (one example): the points `1716` to `1723`.
* `sawtoothRow_range1724` (one example): the points `1724` to `1731`.
* `sawtoothRow_range1732` (one example): the points `1732` to `1739`.
* `sawtoothRow_range1740` (one example): the points `1740` to `1747`.
* `sawtoothRow_range1748` (one example): the points `1748` to `1755`.
* `sawtoothRow_range1756` (one example): the points `1756` to `1763`.
* `sawtoothRow_range1764` (one example): the points `1764` to `1771`.
* `sawtoothRow_range1772` (one example): the points `1772` to `1779`.
* `sawtoothRow_range1780` (one example): the points `1780` to `1787`.
* `sawtoothRow_range1788` (one example): the points `1788` to `1795`.
* `sawtoothRow_range1796` (one example): the points `1796` to `1803`.
* `sawtoothRow_range1804` (one example): the points `1804` to `1811`.
* `sawtoothRow_range1812` (one example): the points `1812` to `1819`.
* `sawtoothRow_range1820` (one example): the points `1820` to `1827`.
* `sawtoothRow_range1828` (one example): the points `1828` to `1835`.
* `sawtoothRow_range1836` (one example): the points `1836` to `1843`.
* `sawtoothRow_range1844` (one example): the points `1844` to `1851`.
* `sawtoothRow_range1852` (one example): the points `1852` to `1859`.
* `sawtoothRow_range1860` (one example): the points `1860` to `1867`.
* `sawtoothRow_range1868` (one example): the points `1868` to `1875`.
* `sawtoothRow_range1876` (one example): the points `1876` to `1883`.
* `sawtoothRow_range1884` (one example): the points `1884` to `1891`.
* `sawtoothRow_range1892` (one example): the points `1892` to `1899`.
* `sawtoothRow_range1900` (one example): the points `1900` to `1907`.
* `sawtoothRow_range1908` (one example): the points `1908` to `1915`.
* `sawtoothRow_range1916` (one example): the points `1916` to `1923`.
* `sawtoothRow_range1924` (one example): the points `1924` to `1931`.
* `sawtoothRow_range1932` (one example): the points `1932` to `1939`.
* `sawtoothRow_range1940` (one example): the points `1940` to `1947`.
* `sawtoothRow_range1948` (one example): the points `1948` to `1955`.
* `sawtoothRow_range1956` (one example): the points `1956` to `1963`.
* `sawtoothRow_range1964` (one example): the points `1964` to `1971`.
* `sawtoothRow_range1972` (one example): the points `1972` to `1979`.
* `sawtoothRow_range1980` (one example): the points `1980` to `1987`.
* `sawtoothRow_range1988` (one example): the points `1988` to `1995`.
* `sawtoothRow_range1996` (one example): the points `1996` to `2003`.
* `sawtoothRow_range2004` (one example): the points `2004` to `2007`.
* `sawtoothRow_block1` (one example): the points `1004` to `2007` together.

## Relations

`sawtoothRowTest` (`SawtoothRow.lean`), `sawtoothTest` (`SawtoothPrograms.lean`);
`SawtoothAll.lean` joins the blocks. The weights of the quarter period are tested the same way
(`ExactCert/EigenResidual/PeriodWeights0.lean`).

## What stays open

Nothing here.

Written by `Computation/Exact/generate-sawtooth-rows.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics

/-- The stored numbers of the points `1004 ≤ m < 1012` are their sawtooth word sums. -/
theorem sawtoothRow_range1004 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1004 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1012 ≤ m < 1020` are their sawtooth word sums. -/
theorem sawtoothRow_range1012 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1012 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1020 ≤ m < 1028` are their sawtooth word sums. -/
theorem sawtoothRow_range1020 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1020 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1028 ≤ m < 1036` are their sawtooth word sums. -/
theorem sawtoothRow_range1028 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1028 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1036 ≤ m < 1044` are their sawtooth word sums. -/
theorem sawtoothRow_range1036 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1036 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1044 ≤ m < 1052` are their sawtooth word sums. -/
theorem sawtoothRow_range1044 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1044 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1052 ≤ m < 1060` are their sawtooth word sums. -/
theorem sawtoothRow_range1052 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1052 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1060 ≤ m < 1068` are their sawtooth word sums. -/
theorem sawtoothRow_range1060 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1060 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1068 ≤ m < 1076` are their sawtooth word sums. -/
theorem sawtoothRow_range1068 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1068 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1076 ≤ m < 1084` are their sawtooth word sums. -/
theorem sawtoothRow_range1076 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1076 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1084 ≤ m < 1092` are their sawtooth word sums. -/
theorem sawtoothRow_range1084 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1084 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1092 ≤ m < 1100` are their sawtooth word sums. -/
theorem sawtoothRow_range1092 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1092 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1100 ≤ m < 1108` are their sawtooth word sums. -/
theorem sawtoothRow_range1100 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1100 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1108 ≤ m < 1116` are their sawtooth word sums. -/
theorem sawtoothRow_range1108 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1108 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1116 ≤ m < 1124` are their sawtooth word sums. -/
theorem sawtoothRow_range1116 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1116 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1124 ≤ m < 1132` are their sawtooth word sums. -/
theorem sawtoothRow_range1124 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1124 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1132 ≤ m < 1140` are their sawtooth word sums. -/
theorem sawtoothRow_range1132 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1132 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1140 ≤ m < 1148` are their sawtooth word sums. -/
theorem sawtoothRow_range1140 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1140 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1148 ≤ m < 1156` are their sawtooth word sums. -/
theorem sawtoothRow_range1148 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1148 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1156 ≤ m < 1164` are their sawtooth word sums. -/
theorem sawtoothRow_range1156 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1156 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1164 ≤ m < 1172` are their sawtooth word sums. -/
theorem sawtoothRow_range1164 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1164 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1172 ≤ m < 1180` are their sawtooth word sums. -/
theorem sawtoothRow_range1172 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1172 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1180 ≤ m < 1188` are their sawtooth word sums. -/
theorem sawtoothRow_range1180 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1180 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1188 ≤ m < 1196` are their sawtooth word sums. -/
theorem sawtoothRow_range1188 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1188 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1196 ≤ m < 1204` are their sawtooth word sums. -/
theorem sawtoothRow_range1196 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1196 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1204 ≤ m < 1212` are their sawtooth word sums. -/
theorem sawtoothRow_range1204 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1204 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1212 ≤ m < 1220` are their sawtooth word sums. -/
theorem sawtoothRow_range1212 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1212 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1220 ≤ m < 1228` are their sawtooth word sums. -/
theorem sawtoothRow_range1220 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1220 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1228 ≤ m < 1236` are their sawtooth word sums. -/
theorem sawtoothRow_range1228 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1228 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1236 ≤ m < 1244` are their sawtooth word sums. -/
theorem sawtoothRow_range1236 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1236 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1244 ≤ m < 1252` are their sawtooth word sums. -/
theorem sawtoothRow_range1244 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1244 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1252 ≤ m < 1260` are their sawtooth word sums. -/
theorem sawtoothRow_range1252 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1252 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1260 ≤ m < 1268` are their sawtooth word sums. -/
theorem sawtoothRow_range1260 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1260 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1268 ≤ m < 1276` are their sawtooth word sums. -/
theorem sawtoothRow_range1268 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1268 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1276 ≤ m < 1284` are their sawtooth word sums. -/
theorem sawtoothRow_range1276 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1276 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1284 ≤ m < 1292` are their sawtooth word sums. -/
theorem sawtoothRow_range1284 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1284 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1292 ≤ m < 1300` are their sawtooth word sums. -/
theorem sawtoothRow_range1292 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1292 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1300 ≤ m < 1308` are their sawtooth word sums. -/
theorem sawtoothRow_range1300 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1300 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1308 ≤ m < 1316` are their sawtooth word sums. -/
theorem sawtoothRow_range1308 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1308 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1316 ≤ m < 1324` are their sawtooth word sums. -/
theorem sawtoothRow_range1316 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1316 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1324 ≤ m < 1332` are their sawtooth word sums. -/
theorem sawtoothRow_range1324 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1324 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1332 ≤ m < 1340` are their sawtooth word sums. -/
theorem sawtoothRow_range1332 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1332 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1340 ≤ m < 1348` are their sawtooth word sums. -/
theorem sawtoothRow_range1340 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1340 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1348 ≤ m < 1356` are their sawtooth word sums. -/
theorem sawtoothRow_range1348 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1348 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1356 ≤ m < 1364` are their sawtooth word sums. -/
theorem sawtoothRow_range1356 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1356 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1364 ≤ m < 1372` are their sawtooth word sums. -/
theorem sawtoothRow_range1364 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1364 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1372 ≤ m < 1380` are their sawtooth word sums. -/
theorem sawtoothRow_range1372 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1372 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1380 ≤ m < 1388` are their sawtooth word sums. -/
theorem sawtoothRow_range1380 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1380 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1388 ≤ m < 1396` are their sawtooth word sums. -/
theorem sawtoothRow_range1388 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1388 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1396 ≤ m < 1404` are their sawtooth word sums. -/
theorem sawtoothRow_range1396 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1396 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1404 ≤ m < 1412` are their sawtooth word sums. -/
theorem sawtoothRow_range1404 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1404 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1412 ≤ m < 1420` are their sawtooth word sums. -/
theorem sawtoothRow_range1412 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1412 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1420 ≤ m < 1428` are their sawtooth word sums. -/
theorem sawtoothRow_range1420 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1420 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1428 ≤ m < 1436` are their sawtooth word sums. -/
theorem sawtoothRow_range1428 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1428 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1436 ≤ m < 1444` are their sawtooth word sums. -/
theorem sawtoothRow_range1436 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1436 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1444 ≤ m < 1452` are their sawtooth word sums. -/
theorem sawtoothRow_range1444 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1444 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1452 ≤ m < 1460` are their sawtooth word sums. -/
theorem sawtoothRow_range1452 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1452 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1460 ≤ m < 1468` are their sawtooth word sums. -/
theorem sawtoothRow_range1460 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1460 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1468 ≤ m < 1476` are their sawtooth word sums. -/
theorem sawtoothRow_range1468 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1468 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1476 ≤ m < 1484` are their sawtooth word sums. -/
theorem sawtoothRow_range1476 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1476 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1484 ≤ m < 1492` are their sawtooth word sums. -/
theorem sawtoothRow_range1484 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1484 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1492 ≤ m < 1500` are their sawtooth word sums. -/
theorem sawtoothRow_range1492 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1492 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1500 ≤ m < 1508` are their sawtooth word sums. -/
theorem sawtoothRow_range1500 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1500 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1508 ≤ m < 1516` are their sawtooth word sums. -/
theorem sawtoothRow_range1508 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1508 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1516 ≤ m < 1524` are their sawtooth word sums. -/
theorem sawtoothRow_range1516 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1516 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1524 ≤ m < 1532` are their sawtooth word sums. -/
theorem sawtoothRow_range1524 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1524 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1532 ≤ m < 1540` are their sawtooth word sums. -/
theorem sawtoothRow_range1532 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1532 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1540 ≤ m < 1548` are their sawtooth word sums. -/
theorem sawtoothRow_range1540 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1540 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1548 ≤ m < 1556` are their sawtooth word sums. -/
theorem sawtoothRow_range1548 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1548 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1556 ≤ m < 1564` are their sawtooth word sums. -/
theorem sawtoothRow_range1556 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1556 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1564 ≤ m < 1572` are their sawtooth word sums. -/
theorem sawtoothRow_range1564 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1564 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1572 ≤ m < 1580` are their sawtooth word sums. -/
theorem sawtoothRow_range1572 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1572 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1580 ≤ m < 1588` are their sawtooth word sums. -/
theorem sawtoothRow_range1580 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1580 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1588 ≤ m < 1596` are their sawtooth word sums. -/
theorem sawtoothRow_range1588 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1588 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1596 ≤ m < 1604` are their sawtooth word sums. -/
theorem sawtoothRow_range1596 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1596 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1604 ≤ m < 1612` are their sawtooth word sums. -/
theorem sawtoothRow_range1604 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1604 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1612 ≤ m < 1620` are their sawtooth word sums. -/
theorem sawtoothRow_range1612 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1612 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1620 ≤ m < 1628` are their sawtooth word sums. -/
theorem sawtoothRow_range1620 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1620 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1628 ≤ m < 1636` are their sawtooth word sums. -/
theorem sawtoothRow_range1628 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1628 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1636 ≤ m < 1644` are their sawtooth word sums. -/
theorem sawtoothRow_range1636 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1636 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1644 ≤ m < 1652` are their sawtooth word sums. -/
theorem sawtoothRow_range1644 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1644 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1652 ≤ m < 1660` are their sawtooth word sums. -/
theorem sawtoothRow_range1652 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1652 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1660 ≤ m < 1668` are their sawtooth word sums. -/
theorem sawtoothRow_range1660 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1660 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1668 ≤ m < 1676` are their sawtooth word sums. -/
theorem sawtoothRow_range1668 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1668 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1676 ≤ m < 1684` are their sawtooth word sums. -/
theorem sawtoothRow_range1676 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1676 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1684 ≤ m < 1692` are their sawtooth word sums. -/
theorem sawtoothRow_range1684 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1684 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1692 ≤ m < 1700` are their sawtooth word sums. -/
theorem sawtoothRow_range1692 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1692 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1700 ≤ m < 1708` are their sawtooth word sums. -/
theorem sawtoothRow_range1700 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1700 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1708 ≤ m < 1716` are their sawtooth word sums. -/
theorem sawtoothRow_range1708 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1708 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1716 ≤ m < 1724` are their sawtooth word sums. -/
theorem sawtoothRow_range1716 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1716 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1724 ≤ m < 1732` are their sawtooth word sums. -/
theorem sawtoothRow_range1724 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1724 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1732 ≤ m < 1740` are their sawtooth word sums. -/
theorem sawtoothRow_range1732 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1732 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1740 ≤ m < 1748` are their sawtooth word sums. -/
theorem sawtoothRow_range1740 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1740 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1748 ≤ m < 1756` are their sawtooth word sums. -/
theorem sawtoothRow_range1748 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1748 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1756 ≤ m < 1764` are their sawtooth word sums. -/
theorem sawtoothRow_range1756 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1756 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1764 ≤ m < 1772` are their sawtooth word sums. -/
theorem sawtoothRow_range1764 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1764 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1772 ≤ m < 1780` are their sawtooth word sums. -/
theorem sawtoothRow_range1772 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1772 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1780 ≤ m < 1788` are their sawtooth word sums. -/
theorem sawtoothRow_range1780 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1780 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1788 ≤ m < 1796` are their sawtooth word sums. -/
theorem sawtoothRow_range1788 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1788 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1796 ≤ m < 1804` are their sawtooth word sums. -/
theorem sawtoothRow_range1796 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1796 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1804 ≤ m < 1812` are their sawtooth word sums. -/
theorem sawtoothRow_range1804 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1804 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1812 ≤ m < 1820` are their sawtooth word sums. -/
theorem sawtoothRow_range1812 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1812 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1820 ≤ m < 1828` are their sawtooth word sums. -/
theorem sawtoothRow_range1820 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1820 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1828 ≤ m < 1836` are their sawtooth word sums. -/
theorem sawtoothRow_range1828 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1828 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1836 ≤ m < 1844` are their sawtooth word sums. -/
theorem sawtoothRow_range1836 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1836 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1844 ≤ m < 1852` are their sawtooth word sums. -/
theorem sawtoothRow_range1844 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1844 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1852 ≤ m < 1860` are their sawtooth word sums. -/
theorem sawtoothRow_range1852 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1852 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1860 ≤ m < 1868` are their sawtooth word sums. -/
theorem sawtoothRow_range1860 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1860 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1868 ≤ m < 1876` are their sawtooth word sums. -/
theorem sawtoothRow_range1868 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1868 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1876 ≤ m < 1884` are their sawtooth word sums. -/
theorem sawtoothRow_range1876 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1876 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1884 ≤ m < 1892` are their sawtooth word sums. -/
theorem sawtoothRow_range1884 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1884 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1892 ≤ m < 1900` are their sawtooth word sums. -/
theorem sawtoothRow_range1892 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1892 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1900 ≤ m < 1908` are their sawtooth word sums. -/
theorem sawtoothRow_range1900 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1900 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1908 ≤ m < 1916` are their sawtooth word sums. -/
theorem sawtoothRow_range1908 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1908 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1916 ≤ m < 1924` are their sawtooth word sums. -/
theorem sawtoothRow_range1916 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1916 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1924 ≤ m < 1932` are their sawtooth word sums. -/
theorem sawtoothRow_range1924 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1924 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1932 ≤ m < 1940` are their sawtooth word sums. -/
theorem sawtoothRow_range1932 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1932 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1940 ≤ m < 1948` are their sawtooth word sums. -/
theorem sawtoothRow_range1940 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1940 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1948 ≤ m < 1956` are their sawtooth word sums. -/
theorem sawtoothRow_range1948 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1948 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1956 ≤ m < 1964` are their sawtooth word sums. -/
theorem sawtoothRow_range1956 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1956 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1964 ≤ m < 1972` are their sawtooth word sums. -/
theorem sawtoothRow_range1964 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1964 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1972 ≤ m < 1980` are their sawtooth word sums. -/
theorem sawtoothRow_range1972 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1972 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1980 ≤ m < 1988` are their sawtooth word sums. -/
theorem sawtoothRow_range1980 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1980 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1988 ≤ m < 1996` are their sawtooth word sums. -/
theorem sawtoothRow_range1988 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1988 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1996 ≤ m < 2004` are their sawtooth word sums. -/
theorem sawtoothRow_range1996 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1996 8 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `2004 ≤ m < 2008` are their sawtooth word sums. -/
theorem sawtoothRow_range2004 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 2004 4 := by
  unfold RangeAll
  cega [fast, batch := 1]

/-- The stored numbers of the points `1004 ≤ m < 2008` are their sawtooth word sums. -/
theorem sawtoothRow_block1 :
    RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true) 1004 1004 := by
  have h0 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1004 16 := rangeAll_append sawtoothRow_range1004 sawtoothRow_range1012
  have h1 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1020 16 := rangeAll_append sawtoothRow_range1020 sawtoothRow_range1028
  have h2 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1036 16 := rangeAll_append sawtoothRow_range1036 sawtoothRow_range1044
  have h3 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1052 16 := rangeAll_append sawtoothRow_range1052 sawtoothRow_range1060
  have h4 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1068 16 := rangeAll_append sawtoothRow_range1068 sawtoothRow_range1076
  have h5 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1084 16 := rangeAll_append sawtoothRow_range1084 sawtoothRow_range1092
  have h6 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1100 16 := rangeAll_append sawtoothRow_range1100 sawtoothRow_range1108
  have h7 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1116 16 := rangeAll_append sawtoothRow_range1116 sawtoothRow_range1124
  have h8 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1132 16 := rangeAll_append sawtoothRow_range1132 sawtoothRow_range1140
  have h9 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1148 16 := rangeAll_append sawtoothRow_range1148 sawtoothRow_range1156
  have h10 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1164 16 := rangeAll_append sawtoothRow_range1164 sawtoothRow_range1172
  have h11 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1180 16 := rangeAll_append sawtoothRow_range1180 sawtoothRow_range1188
  have h12 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1196 16 := rangeAll_append sawtoothRow_range1196 sawtoothRow_range1204
  have h13 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1212 16 := rangeAll_append sawtoothRow_range1212 sawtoothRow_range1220
  have h14 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1228 16 := rangeAll_append sawtoothRow_range1228 sawtoothRow_range1236
  have h15 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1244 16 := rangeAll_append sawtoothRow_range1244 sawtoothRow_range1252
  have h16 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1260 16 := rangeAll_append sawtoothRow_range1260 sawtoothRow_range1268
  have h17 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1276 16 := rangeAll_append sawtoothRow_range1276 sawtoothRow_range1284
  have h18 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1292 16 := rangeAll_append sawtoothRow_range1292 sawtoothRow_range1300
  have h19 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1308 16 := rangeAll_append sawtoothRow_range1308 sawtoothRow_range1316
  have h20 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1324 16 := rangeAll_append sawtoothRow_range1324 sawtoothRow_range1332
  have h21 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1340 16 := rangeAll_append sawtoothRow_range1340 sawtoothRow_range1348
  have h22 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1356 16 := rangeAll_append sawtoothRow_range1356 sawtoothRow_range1364
  have h23 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1372 16 := rangeAll_append sawtoothRow_range1372 sawtoothRow_range1380
  have h24 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1388 16 := rangeAll_append sawtoothRow_range1388 sawtoothRow_range1396
  have h25 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1404 16 := rangeAll_append sawtoothRow_range1404 sawtoothRow_range1412
  have h26 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1420 16 := rangeAll_append sawtoothRow_range1420 sawtoothRow_range1428
  have h27 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1436 16 := rangeAll_append sawtoothRow_range1436 sawtoothRow_range1444
  have h28 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1452 16 := rangeAll_append sawtoothRow_range1452 sawtoothRow_range1460
  have h29 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1468 16 := rangeAll_append sawtoothRow_range1468 sawtoothRow_range1476
  have h30 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1484 16 := rangeAll_append sawtoothRow_range1484 sawtoothRow_range1492
  have h31 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1500 16 := rangeAll_append sawtoothRow_range1500 sawtoothRow_range1508
  have h32 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1516 16 := rangeAll_append sawtoothRow_range1516 sawtoothRow_range1524
  have h33 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1532 16 := rangeAll_append sawtoothRow_range1532 sawtoothRow_range1540
  have h34 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1548 16 := rangeAll_append sawtoothRow_range1548 sawtoothRow_range1556
  have h35 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1564 16 := rangeAll_append sawtoothRow_range1564 sawtoothRow_range1572
  have h36 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1580 16 := rangeAll_append sawtoothRow_range1580 sawtoothRow_range1588
  have h37 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1596 16 := rangeAll_append sawtoothRow_range1596 sawtoothRow_range1604
  have h38 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1612 16 := rangeAll_append sawtoothRow_range1612 sawtoothRow_range1620
  have h39 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1628 16 := rangeAll_append sawtoothRow_range1628 sawtoothRow_range1636
  have h40 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1644 16 := rangeAll_append sawtoothRow_range1644 sawtoothRow_range1652
  have h41 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1660 16 := rangeAll_append sawtoothRow_range1660 sawtoothRow_range1668
  have h42 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1676 16 := rangeAll_append sawtoothRow_range1676 sawtoothRow_range1684
  have h43 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1692 16 := rangeAll_append sawtoothRow_range1692 sawtoothRow_range1700
  have h44 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1708 16 := rangeAll_append sawtoothRow_range1708 sawtoothRow_range1716
  have h45 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1724 16 := rangeAll_append sawtoothRow_range1724 sawtoothRow_range1732
  have h46 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1740 16 := rangeAll_append sawtoothRow_range1740 sawtoothRow_range1748
  have h47 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1756 16 := rangeAll_append sawtoothRow_range1756 sawtoothRow_range1764
  have h48 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1772 16 := rangeAll_append sawtoothRow_range1772 sawtoothRow_range1780
  have h49 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1788 16 := rangeAll_append sawtoothRow_range1788 sawtoothRow_range1796
  have h50 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1804 16 := rangeAll_append sawtoothRow_range1804 sawtoothRow_range1812
  have h51 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1820 16 := rangeAll_append sawtoothRow_range1820 sawtoothRow_range1828
  have h52 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1836 16 := rangeAll_append sawtoothRow_range1836 sawtoothRow_range1844
  have h53 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1852 16 := rangeAll_append sawtoothRow_range1852 sawtoothRow_range1860
  have h54 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1868 16 := rangeAll_append sawtoothRow_range1868 sawtoothRow_range1876
  have h55 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1884 16 := rangeAll_append sawtoothRow_range1884 sawtoothRow_range1892
  have h56 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1900 16 := rangeAll_append sawtoothRow_range1900 sawtoothRow_range1908
  have h57 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1916 16 := rangeAll_append sawtoothRow_range1916 sawtoothRow_range1924
  have h58 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1932 16 := rangeAll_append sawtoothRow_range1932 sawtoothRow_range1940
  have h59 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1948 16 := rangeAll_append sawtoothRow_range1948 sawtoothRow_range1956
  have h60 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1964 16 := rangeAll_append sawtoothRow_range1964 sawtoothRow_range1972
  have h61 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1980 16 := rangeAll_append sawtoothRow_range1980 sawtoothRow_range1988
  have h62 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1996 12 := rangeAll_append sawtoothRow_range1996 sawtoothRow_range2004
  have h63 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1004 32 := rangeAll_append h0 h1
  have h64 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1036 32 := rangeAll_append h2 h3
  have h65 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1068 32 := rangeAll_append h4 h5
  have h66 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1100 32 := rangeAll_append h6 h7
  have h67 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1132 32 := rangeAll_append h8 h9
  have h68 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1164 32 := rangeAll_append h10 h11
  have h69 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1196 32 := rangeAll_append h12 h13
  have h70 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1228 32 := rangeAll_append h14 h15
  have h71 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1260 32 := rangeAll_append h16 h17
  have h72 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1292 32 := rangeAll_append h18 h19
  have h73 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1324 32 := rangeAll_append h20 h21
  have h74 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1356 32 := rangeAll_append h22 h23
  have h75 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1388 32 := rangeAll_append h24 h25
  have h76 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1420 32 := rangeAll_append h26 h27
  have h77 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1452 32 := rangeAll_append h28 h29
  have h78 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1484 32 := rangeAll_append h30 h31
  have h79 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1516 32 := rangeAll_append h32 h33
  have h80 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1548 32 := rangeAll_append h34 h35
  have h81 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1580 32 := rangeAll_append h36 h37
  have h82 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1612 32 := rangeAll_append h38 h39
  have h83 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1644 32 := rangeAll_append h40 h41
  have h84 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1676 32 := rangeAll_append h42 h43
  have h85 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1708 32 := rangeAll_append h44 h45
  have h86 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1740 32 := rangeAll_append h46 h47
  have h87 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1772 32 := rangeAll_append h48 h49
  have h88 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1804 32 := rangeAll_append h50 h51
  have h89 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1836 32 := rangeAll_append h52 h53
  have h90 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1868 32 := rangeAll_append h54 h55
  have h91 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1900 32 := rangeAll_append h56 h57
  have h92 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1932 32 := rangeAll_append h58 h59
  have h93 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1964 32 := rangeAll_append h60 h61
  have h94 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1004 64 := rangeAll_append h63 h64
  have h95 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1068 64 := rangeAll_append h65 h66
  have h96 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1132 64 := rangeAll_append h67 h68
  have h97 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1196 64 := rangeAll_append h69 h70
  have h98 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1260 64 := rangeAll_append h71 h72
  have h99 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1324 64 := rangeAll_append h73 h74
  have h100 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1388 64 := rangeAll_append h75 h76
  have h101 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1452 64 := rangeAll_append h77 h78
  have h102 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1516 64 := rangeAll_append h79 h80
  have h103 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1580 64 := rangeAll_append h81 h82
  have h104 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1644 64 := rangeAll_append h83 h84
  have h105 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1708 64 := rangeAll_append h85 h86
  have h106 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1772 64 := rangeAll_append h87 h88
  have h107 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1836 64 := rangeAll_append h89 h90
  have h108 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1900 64 := rangeAll_append h91 h92
  have h109 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1964 44 := rangeAll_append h93 h62
  have h110 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1004 128 := rangeAll_append h94 h95
  have h111 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1132 128 := rangeAll_append h96 h97
  have h112 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1260 128 := rangeAll_append h98 h99
  have h113 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1388 128 := rangeAll_append h100 h101
  have h114 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1516 128 := rangeAll_append h102 h103
  have h115 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1644 128 := rangeAll_append h104 h105
  have h116 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1772 128 := rangeAll_append h106 h107
  have h117 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1900 108 := rangeAll_append h108 h109
  have h118 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1004 256 := rangeAll_append h110 h111
  have h119 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1260 256 := rangeAll_append h112 h113
  have h120 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1516 256 := rangeAll_append h114 h115
  have h121 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1772 236 := rangeAll_append h116 h117
  have h122 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1004 512 := rangeAll_append h118 h119
  have h123 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1516 492 := rangeAll_append h120 h121
  have h124 : RangeAll (fun m : Fin 8032 ↦ sawtoothRowTest m = true)
      1004 1004 := rangeAll_append h122 h123
  exact h124

end NavierStokes.Nonuniqueness.Exact.OddPairing
