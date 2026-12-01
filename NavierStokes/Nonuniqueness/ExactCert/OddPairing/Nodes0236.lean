/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0224
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1888` to `1895` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1888` to `1895`
add?

## The idea

For each of these nodes the kernel computes the rows of the 25 residual tables and of the
weighted velocity of the eigenfunction from the stored coefficients, and tests the stored
value of the node: the form `⟨V, V⟩`, and for every field the forms `⟨R_j, V⟩` and
`⟨T_j, T_j⟩`, each against a stored number with a tolerance, with the caps of the rows. The
stored numbers are floating point values written here as literals; they prove nothing. A
node is two declarations, because the kernel keeps every value that it computes until the
end of a declaration. Each is closed by `cega`, which in the default build has the kernel
evaluate the test.

## Main results

All for one example, the November data.

* `node1888` to `node1895`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1888_first`, `_second` to `node1895_first`, `_second`: the two tests of a
  node.

## Relations

`firstCheck` and `fieldsCheck` are those of `NodeCheck.lean`. The import of an earlier module of
nodes orders the build only: nothing of that module is used here.

## What stays open

That a passed test encloses the integrals in `θ` at the node is not proved in this module.
Written by `Computation/Exact/generate-odd-pairing.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics

/-- The stored value of the node `1888`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1888 : ℕ :=
  consChunk 288 0x800000000000000000042ca48000000000000000000b503a7ffffffffffffffffff5ccf8 <|
  consChunk 288 0x800000000000000000036b1a7ffffffffffffffffffc00f27ffffffffffffffffffb3928 <|
  consChunk 288 0x7ffffffffffffffffffd8ccf80000000000000000001515a7ffffffffffffffffffd0ba6 <|
  consChunk 288 0x8000000000000000000123277ffffffffffffffffffe56f28000000000000000000242ff <|
  consChunk 288 0x7ffffffffffffffffffec7397fffffffffffffffffffc5cd800000000000000000017270 <|
  consChunk 288 0x7fffffffffffffffffff37ff80000000000000000000d2377fffffffffffffffffff9400 <|
  consChunk 288 0x80000000000000000000547380000000000000000000d8c77fffffffffffffffffffde70 <|
  consChunk 288 0x7fffffffffffffffffffb1bf8000000000000000000058d77fffffffffffffffffff7774 <|
  consChunk 288 0x80000000000000009cbb9fd780000000000000008df950877fffffffffffffffffffb277 <|
  consChunk 288 0x8000000000000000596c1e3d80000000000000006dad219580000000000000009029c6ca <|
  consChunk 288 0x800000000000000006d03e9d800000000000000038d6836f80000000000000004ba81b81 <|
  consChunk 288 0x8000000000000000163a61fe800000000000000022f35bf980000000000000002e78c4e6 <|
  consChunk 288 0x8000000000000000005086ad80000000000000000fda3bbf8000000000000000087444b8 <|
  consChunk 288 0x800000000000000004822bd0800000000000000001c9193e80000000000000000bc717cb <|
  consChunk 288 0x800000000000000005a54ec88000000000000000006d2753800000000000000005c75475 <|
  consChunk 288 0x8000000000000000016cabb98000000000000000027fd8e880000000000000000154cfc3 <|
  consChunk 288 0x80000000000000000000e610800000000000000000ec8f15800000000000000001187bf2 <|
  0x800000000000020858e7610380000000000000059e18f9b380000000000000015e6158db

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1888` pass. -/
theorem node1888_first : firstCheck 1888 node1888 = true := by
  cega

/-- The fields `13` to `24` of the node `1888` pass. -/
theorem node1888_second : fieldsCheck 13 12 1888 node1888 = true := by
  cega

/-- The stored value of the node `1889`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1889 : ℕ :=
  consChunk 288 0x80000000000000000003e31f8000000000000000000aac277ffffffffffffffffff66280 <|
  consChunk 288 0x80000000000000000003300a7ffffffffffffffffffc44477ffffffffffffffffffb87d6 <|
  consChunk 288 0x7ffffffffffffffffffdb977800000000000000000013b8a7ffffffffffffffffffd3ea7 <|
  consChunk 288 0x800000000000000000010eaa7ffffffffffffffffffe7536800000000000000000021ac3 <|
  consChunk 288 0x7ffffffffffffffffffedd727fffffffffffffffffffc875800000000000000000015849 <|
  consChunk 288 0x7fffffffffffffffffff470e80000000000000000000c4017fffffffffffffffffff9c96 <|
  consChunk 288 0x800000000000000000004d7280000000000000000000c98b7fffffffffffffffffffdfdf <|
  consChunk 288 0x7fffffffffffffffffffb6d58000000000000000000051b97fffffffffffffffffff80cb <|
  consChunk 288 0x800000000000000082f88e39800000000000000075bbf9eb7fffffffffffffffffffb89c <|
  consChunk 288 0x80000000000000004c3ae16780000000000000005cccc494800000000000000078fbebd6 <|
  consChunk 288 0x800000000000000005ea99e38000000000000000313ef4f18000000000000000410574ba <|
  consChunk 288 0x800000000000000013a07aaf80000000000000001eb46153800000000000000028920b3c <|
  consChunk 288 0x8000000000000000003c860780000000000000000e0eb7968000000000000000077e9f45 <|
  consChunk 288 0x800000000000000003d7c093800000000000000001abdca280000000000000000a67f03d <|
  consChunk 288 0x800000000000000004faee6b8000000000000000005166568000000000000000053becaa <|
  consChunk 288 0x80000000000000000155de7d800000000000000002147d4d80000000000000000141c783 <|
  consChunk 288 0x80000000000000000000daa1800000000000000000de37be800000000000000000dd8f80 <|
  0x8000000000000208b462d75a800000000000000558f48fe7800000000000000166f3aa4b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1889` pass. -/
theorem node1889_first : firstCheck 1889 node1889 = true := by
  cega

/-- The fields `13` to `24` of the node `1889` pass. -/
theorem node1889_second : fieldsCheck 13 12 1889 node1889 = true := by
  cega

/-- The stored value of the node `1890`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1890 : ℕ :=
  consChunk 288 0x800000000000000000031be4800000000000000000098b8c7ffffffffffffffffff76c70 <|
  consChunk 288 0x80000000000000000002917f7ffffffffffffffffffcf0767ffffffffffffffffffc474b <|
  consChunk 288 0x7ffffffffffffffffffe39188000000000000000000106a87ffffffffffffffffffdc9f3 <|
  consChunk 288 0x80000000000000000000d5257ffffffffffffffffffece9d80000000000000000001a949 <|
  consChunk 288 0x7fffffffffffffffffff1ed47fffffffffffffffffffc908800000000000000000010b7a <|
  consChunk 288 0x7fffffffffffffffffff76d5800000000000000000009e2f7fffffffffffffffffffb900 <|
  consChunk 288 0x8000000000000000000034ec800000000000000000009cbc7fffffffffffffffffffdfa3 <|
  consChunk 288 0x7fffffffffffffffffffc38d8000000000000000000038f57fffffffffffffffffff9a15 <|
  consChunk 288 0x80000000000000003f86eaaa8000000000000000391f430b7fffffffffffffffffffcd30 <|
  consChunk 288 0x80000000000000002649f7d780000000000000002deeaa0c80000000000000003b1adbb3 <|
  consChunk 288 0x80000000000000000308e94280000000000000001983974480000000000000002114ac0c <|
  consChunk 288 0x80000000000000000a68a24b8000000000000000101570cf800000000000000014fcd2e2 <|
  consChunk 288 0x800000000000000000183e468000000000000000077e8a9c800000000000000003f947d9 <|
  consChunk 288 0x800000000000000001ed0ec4800000000000000000f327cf800000000000000005849bf5 <|
  consChunk 288 0x800000000000000002a6640c8000000000000000001ff937800000000000000002dbb495 <|
  consChunk 288 0x800000000000000000c4f74880000000000000000100b806800000000000000000b89554 <|
  consChunk 288 0x80000000000000000000cfad8000000000000000007e5936800000000000000000621b48 <|
  0x80000000000001d02d4fa0ce80000000000000051166c4eb800000000000000171489636

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1890` pass. -/
theorem node1890_first : firstCheck 1890 node1890 = true := by
  cega

/-- The fields `13` to `24` of the node `1890` pass. -/
theorem node1890_second : fieldsCheck 13 12 1890 node1890 = true := by
  cega

/-- The stored value of the node `1891`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1891 : ℕ :=
  consChunk 288 0x8000000000000000000203cf800000000000000000081be67ffffffffffffffffff8c018 <|
  consChunk 288 0x80000000000000000001b2f37ffffffffffffffffffde00a7ffffffffffffffffffd4f34 <|
  consChunk 288 0x7ffffffffffffffffffeee2380000000000000000000bdcf7ffffffffffffffffffe8e16 <|
  consChunk 288 0x8000000000000000000083d17fffffffffffffffffff4e218000000000000000000108a1 <|
  consChunk 288 0x7fffffffffffffffffff7c087fffffffffffffffffffc836800000000000000000009e04 <|
  consChunk 288 0x7fffffffffffffffffffbbb78000000000000000000069317fffffffffffffffffffe230 <|
  consChunk 288 0x800000000000000000001118800000000000000000005cdc7fffffffffffffffffffde4b <|
  consChunk 288 0x7fffffffffffffffffffd52d8000000000000000000014ce7fffffffffffffffffffbda4 <|
  consChunk 288 0x800000000000000009b0bf6e800000000000000009d542cb7fffffffffffffffffffeb17 <|
  consChunk 288 0x8000000000000000069c474c800000000000000007760aef8000000000000000093c3d2b <|
  consChunk 288 0x8000000000000000008a0e7d800000000000000004f9a2c4800000000000000005ee0f8a <|
  consChunk 288 0x80000000000000000217c2d38000000000000000030c245c800000000000000003c9c8f8 <|
  consChunk 288 0x800000000000000000017ad3800000000000000001847fff800000000000000000c5d6f1 <|
  consChunk 288 0x80000000000000000053a2418000000000000000003630788000000000000000011a4287 <|
  consChunk 288 0x8000000000000000008d496d800000000000000000016fb580000000000000000097ffb1 <|
  consChunk 288 0x8000000000000000002fda20800000000000000000268cc0800000000000000000299fe2 <|
  consChunk 288 0x80000000000000000000c5308000000000000000001bc3968000000000000000000b190d <|
  0x80000000000001a083d81ca78000000000000004eca56e948000000000000001727a3a5a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1891` pass. -/
theorem node1891_first : firstCheck 1891 node1891 = true := by
  cega

/-- The fields `13` to `24` of the node `1891` pass. -/
theorem node1891_second : fieldsCheck 13 12 1891 node1891 = true := by
  cega

/-- The stored value of the node `1892`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1892 : ℕ :=
  consChunk 288 0x80000000000000000000d700800000000000000000069a527ffffffffffffffffffa2444 <|
  consChunk 288 0x80000000000000000000c3f97ffffffffffffffffffee0c77ffffffffffffffffffe6971 <|
  consChunk 288 0x7fffffffffffffffffffb0f8800000000000000000006fe87fffffffffffffffffff60e3 <|
  consChunk 288 0x800000000000000000002c657fffffffffffffffffffd78d800000000000000000005bc1 <|
  consChunk 288 0x7fffffffffffffffffffe0797fffffffffffffffffffc6ea80000000000000000000280a <|
  consChunk 288 0x800000000000000000000621800000000000000000003050800000000000000000000eb4 <|
  consChunk 288 0x7fffffffffffffffffffea4c8000000000000000000018047fffffffffffffffffffdc99 <|
  consChunk 288 0x7fffffffffffffffffffe80d7fffffffffffffffffffeda67fffffffffffffffffffe3d7 <|
  consChunk 288 0x80000000000000000d77df1780000000000000000e827477800000000000000000000b74 <|
  consChunk 288 0x80000000000000000700279b800000000000000008ce032680000000000000000c1fc1a0 <|
  consChunk 288 0x8000000000000000007ad92f8000000000000000044cb974800000000000000005adb5d9 <|
  consChunk 288 0x8000000000000000017196218000000000000000023baca88000000000000000030dc4bc <|
  consChunk 288 0x8000000000000000000ae2fb800000000000000000fdaeed800000000000000000816c74 <|
  consChunk 288 0x8000000000000000005981978000000000000000000f8b6b800000000000000000c0dcfa <|
  consChunk 288 0x800000000000000000637aaa8000000000000000000ec5cf8000000000000000004a041e <|
  consChunk 288 0x8000000000000000000fc58580000000000000000038408b80000000000000000009f8ab <|
  consChunk 288 0x80000000000000000000bb268000000000000000000775aa8000000000000000001f5970 <|
  0x80000000000001a378b52be38000000000000004eac69d2e8000000000000001699b284a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1892` pass. -/
theorem node1892_first : firstCheck 1892 node1892 = true := by
  cega

/-- The fields `13` to `24` of the node `1892` pass. -/
theorem node1892_second : fieldsCheck 13 12 1892 node1892 = true := by
  cega

/-- The stored value of the node `1893`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1893 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffd32a80000000000000000005459c7ffffffffffffffffffb5e47 <|
  consChunk 288 0x7ffffffffffffffffffff5687fffffffffffffffffffbf1d7fffffffffffffffffff5e70 <|
  consChunk 288 0x8000000000000000000058ef800000000000000000002c4380000000000000000000170a <|
  consChunk 288 0x7fffffffffffffffffffe109800000000000000000004df27fffffffffffffffffffc68d <|
  consChunk 288 0x8000000000000000000037057fffffffffffffffffffc6187fffffffffffffffffffc255 <|
  consChunk 288 0x8000000000000000000046197fffffffffffffffffffff248000000000000000000034dd <|
  consChunk 288 0x7fffffffffffffffffffc9127fffffffffffffffffffdcab7fffffffffffffffffffdb54 <|
  consChunk 288 0x7ffffffffffffffffffff86a7fffffffffffffffffffcc188000000000000000000004dc <|
  consChunk 288 0x800000000000000047679a38800000000000000042faa3ba80000000000000000000273c <|
  consChunk 288 0x800000000000000026dba72f800000000000000030957ab48000000000000000410ee38e <|
  consChunk 288 0x800000000000000002e5ca02800000000000000017cf8319800000000000000020494a78 <|
  consChunk 288 0x800000000000000008e9f17880000000000000000e35cf2e8000000000000000134b6d01 <|
  consChunk 288 0x8000000000000000002ca6498000000000000000064a6bd18000000000000000035e62d6 <|
  consChunk 288 0x800000000000000001f6a34b8000000000000000009dec94800000000000000004b74ab2 <|
  consChunk 288 0x800000000000000002453c968000000000000000003cdf248000000000000000022da288 <|
  consChunk 288 0x8000000000000000007dac1080000000000000000125cd4b80000000000000000072f4e8 <|
  consChunk 288 0x80000000000000000000b18b80000000000000000051dbb28000000000000000008d6593 <|
  0x80000000000001bc2fc5954b8000000000000004ea39d16d80000000000000016080b06e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1893` pass. -/
theorem node1893_first : firstCheck 1893 node1893 = true := by
  cega

/-- The fields `13` to `24` of the node `1893` pass. -/
theorem node1893_second : fieldsCheck 13 12 1893 node1893 = true := by
  cega

/-- The stored value of the node `1894`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1894 : ℕ :=
  consChunk 288 0x7fffffffffffffffffff2a408000000000000000000450a47ffffffffffffffffffc3eac <|
  consChunk 288 0x7fffffffffffffffffff6ec880000000000000000000514d80000000000000000000012f <|
  consChunk 288 0x80000000000000000000c5217fffffffffffffffffffff48800000000000000000008d79 <|
  consChunk 288 0x7fffffffffffffffffffb06d8000000000000000000099e07fffffffffffffffffff6613 <|
  consChunk 288 0x800000000000000000006e927fffffffffffffffffffc6837fffffffffffffffffff80f9 <|
  consChunk 288 0x800000000000000000006eae7fffffffffffffffffffdf10800000000000000000004cd8 <|
  consChunk 288 0x7fffffffffffffffffffb4537fffffffffffffffffffb68c7fffffffffffffffffffdb1c <|
  consChunk 288 0x80000000000000000000033b7fffffffffffffffffffb719800000000000000000001a5b <|
  consChunk 288 0x8000000000000000877fcfc780000000000000007bc576938000000000000000000038bd <|
  consChunk 288 0x80000000000000004bbaa53380000000000000005dd0b76780000000000000007c2ae315 <|
  consChunk 288 0x800000000000000005cad8dc80000000000000002f4475e080000000000000003fa6250f <|
  consChunk 288 0x80000000000000001249f07180000000000000001d0876388000000000000000270cd52f <|
  consChunk 288 0x8000000000000000004aeed980000000000000000d0224c5800000000000000006fc25e9 <|
  consChunk 288 0x800000000000000003d43b2d8000000000000000016b1f26800000000000000009b1dfbc <|
  consChunk 288 0x800000000000000004a14a4980000000000000000065b340800000000000000004b10b33 <|
  consChunk 288 0x8000000000000000011dfc528000000000000000022a61588000000000000000010d7bd3 <|
  consChunk 288 0x80000000000000000000a85b800000000000000000bd5ab9800000000000000000fa0a4e <|
  0x80000000000001eb4cc431418000000000000004e5464a00800000000000000158c29285

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1894` pass. -/
theorem node1894_first : firstCheck 1894 node1894 = true := by
  cega

/-- The fields `13` to `24` of the node `1894` pass. -/
theorem node1894_second : fieldsCheck 13 12 1894 node1894 = true := by
  cega

/-- The stored value of the node `1895`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1895 : ℕ :=
  consChunk 288 0x7ffffffffffffffffffef84b80000000000000000003d8007ffffffffffffffffffcaae5 <|
  consChunk 288 0x7fffffffffffffffffff464f800000000000000000007fe280000000000000000000385f <|
  consChunk 288 0x80000000000000000000e3157fffffffffffffffffffeff180000000000000000000b07c <|
  consChunk 288 0x7fffffffffffffffffffa2cd80000000000000000000ae307fffffffffffffffffff4aab <|
  consChunk 288 0x800000000000000000007d867fffffffffffffffffffc89c7fffffffffffffffffff6f3e <|
  consChunk 288 0x80000000000000000000789d7fffffffffffffffffffd558800000000000000000005242 <|
  consChunk 288 0x7fffffffffffffffffffafef7fffffffffffffffffffac3b7fffffffffffffffffffdc4d <|
  consChunk 288 0x8000000000000000000006ca7fffffffffffffffffffb2918000000000000000000020c5 <|
  consChunk 288 0x800000000000000098cdffc3800000000000000089fdeb82800000000000000000003cc1 <|
  consChunk 288 0x80000000000000005726326e80000000000000006b2192e680000000000000008c9f10ad <|
  consChunk 288 0x800000000000000006c5e797800000000000000037494561800000000000000049da4f44 <|
  consChunk 288 0x800000000000000015d2b1ee80000000000000002274b11a80000000000000002e0012eb <|
  consChunk 288 0x8000000000000000004cca7880000000000000000f9816068000000000000000085deba4 <|
  consChunk 288 0x80000000000000000467b3a6800000000000000001cdc01980000000000000000b939310 <|
  consChunk 288 0x800000000000000005848b70800000000000000000679c79800000000000000005c0d307 <|
  consChunk 288 0x8000000000000000016c67cd8000000000000000026ebc848000000000000000015a080c <|
  consChunk 288 0x800000000000000000009f93800000000000000000f137418000000000000000010b8ac1 <|
  0x800000000000020b6ad7b2d48000000000000004d74887da80000000000000015393b04d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1895` pass. -/
theorem node1895_first : firstCheck 1895 node1895 = true := by
  cega

/-- The fields `13` to `24` of the node `1895` pass. -/
theorem node1895_second : fieldsCheck 13 12 1895 node1895 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
