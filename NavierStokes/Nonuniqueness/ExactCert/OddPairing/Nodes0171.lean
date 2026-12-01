/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0159
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1368` to `1375` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1368` to `1375`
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

* `node1368` to `node1375`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1368_first`, `_second` to `node1375_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1368`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1368 : ℕ :=
  consChunk 288 0x8000000000000001ef652891800000000000000a97c001cc7ffffffffffffff6909545f1 <|
  consChunk 288 0x8000000000000001934ddf0a7ffffffffffffffdd9fa2eca7ffffffffffffffd0a644f25 <|
  consChunk 288 0x7fffffffffffffff16526d0b8000000000000000d96da3fd7ffffffffffffffec33cc0df <|
  consChunk 288 0x80000000000000006f4c54e17fffffffffffffff890b95e58000000000000000df5fece5 <|
  consChunk 288 0x7fffffffffffffffa4f0b2ee7fffffffffffffffaa443ba180000000000000006e78fdcf <|
  consChunk 288 0x7fffffffffffffffe47ed5f48000000000000000659802ad7fffffffffffffffff4f94c1 <|
  consChunk 288 0x7ffffffffffffffff38d24bb80000000000000003d2debd37fffffffffffffffcbbf9f5d <|
  consChunk 288 0x7fffffffffffffffd2ea84d47ffffffffffffffff2cd43e77fffffffffffffffbf86ea9e <|
  consChunk 288 0x8000000000000000923af5478000000000000000831da2017ffffffffffffffffdf58248 <|
  consChunk 288 0x800000000000000058666d22800000000000000069e4d3f780000000000000008820eb19 <|
  consChunk 288 0x800000000000000006fdc9e880000000000000003b0c6ea080000000000000004c6c5dda <|
  consChunk 288 0x800000000000000018231cb98000000000000000251fcdab80000000000000003063b77c <|
  consChunk 288 0x80000000000000000037b69c800000000000000011564204800000000000000009293413 <|
  consChunk 288 0x8000000000000000047193f7800000000000000002324da280000000000000000cc990d6 <|
  consChunk 288 0x80000000000000000625a3e48000000000000000004995eb8000000000000000069b8f69 <|
  consChunk 288 0x800000000000000001c95e54800000000000000002507fd4800000000000000001ab4f7f <|
  consChunk 288 0x8000000000000001184ce5ae800000000000000001264226800000000000000000e26837 <|
  0x8000000000000002a65ffafb80000000000005106244617c80000000000000000861065c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1368` pass. -/
theorem node1368_first : firstCheck 1368 node1368 = true := by
  cega

/-- The fields `13` to `24` of the node `1368` pass. -/
theorem node1368_second : fieldsCheck 13 12 1368 node1368 = true := by
  cega

/-- The stored value of the node `1369`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1369 : ℕ :=
  consChunk 288 0x8000000000000001e7f404ba800000000000000a6ee01e367ffffffffffffff6b500e8c3 <|
  consChunk 288 0x80000000000000018d3eec537ffffffffffffffde23f678c7ffffffffffffffd15c9ce36 <|
  consChunk 288 0x7fffffffffffffff19d44a1e8000000000000000d6284c2e7ffffffffffffffec7fde8b3 <|
  consChunk 288 0x80000000000000006da0258f7fffffffffffffff8ad38a598000000000000000dc065a37 <|
  consChunk 288 0x7fffffffffffffffa64db99c7fffffffffffffffab8f52c880000000000000006cd1fed5 <|
  consChunk 288 0x7fffffffffffffffe4e725e5800000000000000064112bf87fffffffffffffffff51aad6 <|
  consChunk 288 0x7ffffffffffffffff3bdc48c80000000000000003c43c6737fffffffffffffffcc895396 <|
  consChunk 288 0x7fffffffffffffffd397cbb27ffffffffffffffff30115227fffffffffffffffc07eccef <|
  consChunk 288 0x800000000000000063ff7337800000000000000057fd0f687ffffffffffffffffdfcb14e <|
  consChunk 288 0x800000000000000041cfdce180000000000000004c7d115180000000000000005f0bb0e1 <|
  consChunk 288 0x80000000000000000587f69380000000000000002ea36c6c80000000000000003a9c5c10 <|
  consChunk 288 0x8000000000000000142bd5ac80000000000000001e859c9c800000000000000026eeeae4 <|
  consChunk 288 0x8000000000000000000ff64a80000000000000000eab0e7a800000000000000007b93052 <|
  consChunk 288 0x8000000000000000034cd9038000000000000000021b8fc380000000000000000ab4a340 <|
  consChunk 288 0x800000000000000005226fe1800000000000000000120e48800000000000000005e5fe5b <|
  consChunk 288 0x800000000000000001b9bbd48000000000000000018e7563800000000000000001a0f296 <|
  consChunk 288 0x800000000000000114120b128000000000000000011bfbdc8000000000000000007174f6 <|
  0x8000000000000002898f8e06800000000000050652fe7cbb800000000000000008507c7d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1369` pass. -/
theorem node1369_first : firstCheck 1369 node1369 = true := by
  cega

/-- The fields `13` to `24` of the node `1369` pass. -/
theorem node1369_second : fieldsCheck 13 12 1369 node1369 = true := by
  cega

/-- The stored value of the node `1370`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1370 : ℕ :=
  consChunk 288 0x8000000000000001e016c102800000000000000a461724f47ffffffffffffff6d95dbd83 <|
  consChunk 288 0x800000000000000186daf4037ffffffffffffffdead70a0a7ffffffffffffffd217e120b <|
  consChunk 288 0x7fffffffffffffff1da335128000000000000000d2cdb1417ffffffffffffffecd0d1660 <|
  consChunk 288 0x80000000000000006bd2310f7fffffffffffffff8cd575898000000000000000d869d628 <|
  consChunk 288 0x7fffffffffffffffa7d4bfc57fffffffffffffffacd2f4b480000000000000006afa12fc <|
  consChunk 288 0x7fffffffffffffffe571a0af80000000000000006276748c7fffffffffffffffff6966dc <|
  consChunk 288 0x7ffffffffffffffff3da752080000000000000003b3cd7387fffffffffffffffcd4decd6 <|
  consChunk 288 0x7fffffffffffffffd44a90577ffffffffffffffff320c6e17fffffffffffffffc1846ce8 <|
  consChunk 288 0x800000000000000038387865800000000000000031395c1d7ffffffffffffffffe13a9de <|
  consChunk 288 0x80000000000000002614eaa280000000000000002bb54210800000000000000035b2468f <|
  consChunk 288 0x800000000000000003382e2780000000000000001bbe30808000000000000000223e2a27 <|
  consChunk 288 0x80000000000000000c124f1c8000000000000000120b998b800000000000000016c0c08c <|
  consChunk 288 0x80000000000000000006119f800000000000000008cca83c800000000000000004959836 <|
  consChunk 288 0x800000000000000001e6a12980000000000000000148904d800000000000000006675da7 <|
  consChunk 288 0x8000000000000000031a4e448000000000000000000587088000000000000000038d5c80 <|
  consChunk 288 0x80000000000000000112f2a6800000000000000000de8d1f800000000000000000fe8900 <|
  consChunk 288 0x80000000000000010fe82ad5800000000000000000ac0f088000000000000000003a6366 <|
  0x80000000000000023db5baa780000000000004fc783980a48000000000000000084016b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1370` pass. -/
theorem node1370_first : firstCheck 1370 node1370 = true := by
  cega

/-- The fields `13` to `24` of the node `1370` pass. -/
theorem node1370_second : fieldsCheck 13 12 1370 node1370 = true := by
  cega

/-- The stored value of the node `1371`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1371 : ℕ :=
  consChunk 288 0x8000000000000001d7eca621800000000000000a1d8222027ffffffffffffff6fd8fd253 <|
  consChunk 288 0x8000000000000001803abaa37ffffffffffffffdf3a70de77ffffffffffffffd2d657fe7 <|
  consChunk 288 0x7fffffffffffffff21aa3e4b8000000000000000cf656ac97ffffffffffffffed25446ae <|
  consChunk 288 0x800000000000000069ebd9d87fffffffffffffff8f0251c58000000000000000d49c9f4d <|
  consChunk 288 0x7fffffffffffffffa97adb0d7fffffffffffffffae0fccf6800000000000000068fde103 <|
  consChunk 288 0x7fffffffffffffffe615fa34800000000000000060cdc0c77fffffffffffffffff919d50 <|
  consChunk 288 0x7ffffffffffffffff3e7caf980000000000000003a20855a7fffffffffffffffce0dfb8a <|
  consChunk 288 0x7fffffffffffffffd5010f277ffffffffffffffff330e8527fffffffffffffffc293d017 <|
  consChunk 288 0x8000000000000000324c383180000000000000002e2766bc7ffffffffffffffffe36b20b <|
  consChunk 288 0x80000000000000001b944f8c8000000000000000220f834280000000000000002d85992c <|
  consChunk 288 0x800000000000000001f1395980000000000000001190ad85800000000000000016fbf91c <|
  consChunk 288 0x800000000000000006623073800000000000000009ce38b480000000000000000d00bb6c <|
  consChunk 288 0x8000000000000000002208df8000000000000000047a18f38000000000000000024aa494 <|
  consChunk 288 0x800000000000000001606b85800000000000000000657a858000000000000000035c3cd9 <|
  consChunk 288 0x800000000000000001b070dd8000000000000000002e00f080000000000000000179b4dd <|
  consChunk 288 0x8000000000000000005c8089800000000000000000cee6cd80000000000000000048ccde <|
  consChunk 288 0x80000000000000010bcefbea800000000000000000321b8a800000000000000000691320 <|
  0x80000000000000023ebc212980000000000004f2b6baacb78000000000000000082fd496

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1371` pass. -/
theorem node1371_first : firstCheck 1371 node1371 = true := by
  cega

/-- The fields `13` to `24` of the node `1371` pass. -/
theorem node1371_second : fieldsCheck 13 12 1371 node1371 = true := by
  cega

/-- The stored value of the node `1372`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1372 : ℕ :=
  consChunk 288 0x8000000000000001cfab7f618000000000000009f5555fc67ffffffffffffff72165c71f <|
  consChunk 288 0x80000000000000017988db6a7ffffffffffffffdfc828be57ffffffffffffffd39501811 <|
  consChunk 288 0x7fffffffffffffff25c5a4a48000000000000000cbfcb4067ffffffffffffffed7ad9d14 <|
  consChunk 288 0x800000000000000067fd11e77fffffffffffffff9140845a8000000000000000d0be144f <|
  consChunk 288 0x7fffffffffffffffab2d67ed7fffffffffffffffaf46e164800000000000000066f321c9 <|
  consChunk 288 0x7fffffffffffffffe6c6148580000000000000005f2132b77fffffffffffffffffc1a4ed <|
  consChunk 288 0x7ffffffffffffffff3ed7132800000000000000038fb84187fffffffffffffffceca5cd1 <|
  consChunk 288 0x7fffffffffffffffd5b8285f7ffffffffffffffff339286c7fffffffffffffffc3a61af4 <|
  consChunk 288 0x800000000000000056b9c67d800000000000000050f7ce5a7ffffffffffffffffe5f7c69 <|
  consChunk 288 0x80000000000000002a9c10e18000000000000000372ad54380000000000000004ce16eeb <|
  consChunk 288 0x800000000000000002bd8f12800000000000000018302c0b800000000000000021cb732c <|
  consChunk 288 0x800000000000000007ae40b980000000000000000c7378d4800000000000000011952280 <|
  consChunk 288 0x8000000000000000004cee848000000000000000052ea9a2800000000000000002b35d18 <|
  consChunk 288 0x80000000000000000224d3248000000000000000002b6b65800000000000000004064ce4 <|
  consChunk 288 0x80000000000000000206a6028000000000000000006a37218000000000000000015a6895 <|
  consChunk 288 0x8000000000000000002a79718000000000000000016ad294800000000000000000141533 <|
  consChunk 288 0x800000000000000107c6369a80000000000000000011d905800000000000000000d65dec <|
  0x80000000000000023ea5cb1480000000000004e903e590e28000000000000000081fb5cd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1372` pass. -/
theorem node1372_first : firstCheck 1372 node1372 = true := by
  cega

/-- The fields `13` to `24` of the node `1372` pass. -/
theorem node1372_second : fieldsCheck 13 12 1372 node1372 = true := by
  cega

/-- The stored value of the node `1373`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1373 : ℕ :=
  consChunk 288 0x8000000000000001c79398af8000000000000009cdd03aac7ffffffffffffff744a441da <|
  consChunk 288 0x800000000000000172f845037ffffffffffffffe0533cbb07ffffffffffffffd45043f43 <|
  consChunk 288 0x7fffffffffffffff29caca9f8000000000000000c8a3720e7ffffffffffffffedcebd58d <|
  consChunk 288 0x80000000000000006618ce1d7fffffffffffffff93718db08000000000000000ccf3b6e7 <|
  consChunk 288 0x7fffffffffffffffacd62e067fffffffffffffffb0795d2e800000000000000064f3cbfd <|
  consChunk 288 0x7fffffffffffffffe771209380000000000000005d7ce6987fffffffffffffffffef40b1 <|
  consChunk 288 0x7ffffffffffffffff3f47866800000000000000037dd00237fffffffffffffffcf840caa <|
  consChunk 288 0x7fffffffffffffffd66c13a27ffffffffffffffff342a3e27fffffffffffffffc4b318e4 <|
  consChunk 288 0x80000000000000008767a52380000000000000007cea0ee37ffffffffffffffffe868cdf <|
  consChunk 288 0x8000000000000000469f251e800000000000000059846468800000000000000079d503b6 <|
  consChunk 288 0x800000000000000004f4444a800000000000000029f9821c80000000000000003999dbe0 <|
  consChunk 288 0x80000000000000000ed2811e800000000000000017b89e14800000000000000020a7d921 <|
  consChunk 288 0x80000000000000000063a82280000000000000000a4870b3800000000000000005745057 <|
  consChunk 288 0x8000000000000000039047da800000000000000000c8aa84800000000000000007d00081 <|
  consChunk 288 0x800000000000000003d075d080000000000000000088db2380000000000000000344b2e1 <|
  consChunk 288 0x800000000000000000a442468000000000000000023187238000000000000000008aae40 <|
  consChunk 288 0x800000000000000103cd947580000000000000000065457f80000000000000000128394d <|
  0x80000000000000023d847eaf80000000000004df5c5cd5518000000000000000080fb9f8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1373` pass. -/
theorem node1373_first : firstCheck 1373 node1373 = true := by
  cega

/-- The fields `13` to `24` of the node `1373` pass. -/
theorem node1373_second : fieldsCheck 13 12 1373 node1373 = true := by
  cega

/-- The stored value of the node `1374`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1374 : ℕ :=
  consChunk 288 0x8000000000000001bfe1a0e08000000000000009a72ebc217ffffffffffffff76713615f <|
  consChunk 288 0x80000000000000016cb90a487ffffffffffffffe0d8816d27ffffffffffffffd504b766d <|
  consChunk 288 0x7fffffffffffffff2d918bf28000000000000000c568b0e67ffffffffffffffee1e4332f <|
  consChunk 288 0x80000000000000006450df167fffffffffffffff9578b4c28000000000000000c960f329 <|
  consChunk 288 0x7fffffffffffffffae603c6e7fffffffffffffffb1a8547c800000000000000063186595 <|
  consChunk 288 0x7fffffffffffffffe807492980000000000000005bec49b680000000000000000010da97 <|
  consChunk 288 0x7ffffffffffffffff4055e07800000000000000036d34dc27fffffffffffffffd03bf201 <|
  consChunk 288 0x7fffffffffffffffd71935a67ffffffffffffffff355e9ca7fffffffffffffffc5b30988 <|
  consChunk 288 0x80000000000000009c45644980000000000000008dd3952c7ffffffffffffffffea4da22 <|
  consChunk 288 0x8000000000000000588108b680000000000000006ccf22d580000000000000008f5e8e25 <|
  consChunk 288 0x800000000000000006c3294180000000000000003836022680000000000000004abf7192 <|
  consChunk 288 0x800000000000000015e64fae8000000000000000224efc8080000000000000002dcbf5c3 <|
  consChunk 288 0x80000000000000000053994380000000000000000f8f0d508000000000000000084733e9 <|
  consChunk 288 0x80000000000000000477212a800000000000000001bb0df380000000000000000b972fd4 <|
  consChunk 288 0x80000000000000000592ac8f80000000000000000070db26800000000000000005a30aca <|
  consChunk 288 0x80000000000000000164a9118000000000000000027f83a88000000000000000014a6d03 <|
  consChunk 288 0x8000000000000000ffe4d04b800000000000000000e778788000000000000000011b5d2f <|
  0x80000000000000026909e2cf80000000000004d5bdd48cfd800000000000000007ffe0b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1374` pass. -/
theorem node1374_first : firstCheck 1374 node1374 = true := by
  cega

/-- The fields `13` to `24` of the node `1374` pass. -/
theorem node1374_second : fieldsCheck 13 12 1374 node1374 = true := by
  cega

/-- The stored value of the node `1375`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1375 : ℕ :=
  consChunk 288 0x8000000000000001b8c182f08000000000000009819c1fb27ffffffffffffff7888b415d <|
  consChunk 288 0x800000000000000166edf66e7ffffffffffffffe155abdab7ffffffffffffffd5afe3bb2 <|
  consChunk 288 0x7fffffffffffffff30fceb318000000000000000c2575b517ffffffffffffffee677c1cb <|
  consChunk 288 0x800000000000000062b216f67fffffffffffffff97413a1c8000000000000000c61f7578 <|
  consChunk 288 0x7fffffffffffffffafbc6f1c7fffffffffffffffb2d48dc780000000000000006172b7bf <|
  consChunk 288 0x7fffffffffffffffe87d1bdb80000000000000005a779ffd8000000000000000001f92ed <|
  consChunk 288 0x7ffffffffffffffff4263a02800000000000000035e8d0b17fffffffffffffffd0f2affb <|
  consChunk 288 0x7fffffffffffffffd7bce95a7ffffffffffffffff379255d7fffffffffffffffc6a04ee1 <|
  consChunk 288 0x80000000000000008422293f800000000000000075c338597ffffffffffffffffeb550fe <|
  consChunk 288 0x8000000000000000518d940b8000000000000000612a6d5080000000000000007bc2229b <|
  consChunk 288 0x800000000000000006ad565e80000000000000003732a51b8000000000000000472311f1 <|
  consChunk 288 0x800000000000000017183ebc80000000000000002381fa3280000000000000002e31f816 <|
  consChunk 288 0x80000000000000000029d074800000000000000010ac2ce8800000000000000008d9904d <|
  consChunk 288 0x8000000000000000041b81648000000000000000023b396280000000000000000c40b259 <|
  consChunk 288 0x800000000000000005db40b980000000000000000035d05080000000000000000682dc61 <|
  consChunk 288 0x800000000000000001cd5d0e800000000000000002148b6f800000000000000001b59669 <|
  consChunk 288 0x8000000000000000fc0ba6248000000000000000012d62cb800000000000000000ba4839 <|
  0x8000000000000002a927cea780000000000004cc2f365e90800000000000000007f029b2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1375` pass. -/
theorem node1375_first : firstCheck 1375 node1375 = true := by
  cega

/-- The fields `13` to `24` of the node `1375` pass. -/
theorem node1375_second : fieldsCheck 13 12 1375 node1375 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
