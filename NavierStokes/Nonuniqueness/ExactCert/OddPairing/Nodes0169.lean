/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0157
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1352` to `1359` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1352` to `1359`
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

* `node1352` to `node1359`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1352_first`, `_second` to `node1359_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1352`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1352 : ℕ :=
  consChunk 288 0x800000000000000275c22338800000000000000d845f0cf87ffffffffffffff3f5df5959 <|
  consChunk 288 0x800000000000000200bd4ff67ffffffffffffffd4401ef707ffffffffffffffc3b11d27a <|
  consChunk 288 0x7ffffffffffffffed77eec15800000000000000114f601fa7ffffffffffffffe6d8993c1 <|
  consChunk 288 0x80000000000000008d4846f57fffffffffffffff6979a79c80000000000000011b8f9ee4 <|
  consChunk 288 0x7fffffffffffffff8cb8ed037fffffffffffffff9274224f80000000000000008be4cb79 <|
  consChunk 288 0x7fffffffffffffffdda403f9800000000000000081321f367fffffffffffffffff952163 <|
  consChunk 288 0x7fffffffffffffffefb103d580000000000000004d6f29017fffffffffffffffbd395700 <|
  consChunk 288 0x7fffffffffffffffc698f3bb7fffffffffffffffeeba1a3d7fffffffffffffffae0892e9 <|
  consChunk 288 0x80000000000000005f93aa848000000000000000591760c67ffffffffffffffffdbb8a1c <|
  consChunk 288 0x80000000000000002fc92ab080000000000000003d3311a3800000000000000054e83e23 <|
  consChunk 288 0x80000000000000000300524280000000000000001b9fd7e0800000000000000026127bd1 <|
  consChunk 288 0x800000000000000008d375bf80000000000000000e196f88800000000000000013917ee2 <|
  consChunk 288 0x800000000000000000520515800000000000000005f7b91080000000000000000310e7d7 <|
  consChunk 288 0x80000000000000000264bd8d80000000000000000035ed528000000000000000049e65ea <|
  consChunk 288 0x80000000000000000257f785800000000000000000722451800000000000000001927743 <|
  consChunk 288 0x80000000000000000035ffbe8000000000000000019021048000000000000000001a2958 <|
  consChunk 288 0x800000000000000165fecd5b800000000000000000159bb8800000000000000000ebbda7 <|
  0x80000000000000025919272380000000000005bcc8d159868000000000000000097e1c05

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1352` pass. -/
theorem node1352_first : firstCheck 1352 node1352 = true := by
  cega

/-- The fields `13` to `24` of the node `1352` pass. -/
theorem node1352_second : fieldsCheck 13 12 1352 node1352 = true := by
  cega

/-- The stored value of the node `1353`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1353 : ℕ :=
  consChunk 288 0x80000000000000026d698aa9800000000000000d50df98a17ffffffffffffff423b0c4bd <|
  consChunk 288 0x8000000000000001f9ead9717ffffffffffffffd4da0f5327ffffffffffffffc48a6c871 <|
  consChunk 288 0x7ffffffffffffffedb2fc4e18000000000000001110cd8017ffffffffffffffe72c9d3b2 <|
  consChunk 288 0x80000000000000008b7f29ac7fffffffffffffff6b2d05c0800000000000000117f85e5e <|
  consChunk 288 0x7fffffffffffffff8e0bf7dd7fffffffffffffff9425442f80000000000000008a448f60 <|
  consChunk 288 0x7fffffffffffffffddd670c780000000000000007f7671997fffffffffffffffff641614 <|
  consChunk 288 0x7ffffffffffffffff01d84b580000000000000004c8cce197fffffffffffffffbe42af99 <|
  consChunk 288 0x7fffffffffffffffc765ecf67fffffffffffffffef2ac3427fffffffffffffffaf1f6909 <|
  consChunk 288 0x80000000000000008e46caee8000000000000000831ac1ab7ffffffffffffffffd9f373e <|
  consChunk 288 0x80000000000000004b4e023280000000000000005e9c40048000000000000000803e9cc7 <|
  consChunk 288 0x800000000000000005313acf80000000000000002d72832680000000000000003da8515a <|
  consChunk 288 0x80000000000000001019b1f680000000000000001979610f800000000000000022a2f0ab <|
  consChunk 288 0x80000000000000000065720a80000000000000000b2dc0c7800000000000000005ddb711 <|
  consChunk 288 0x800000000000000003c91c95800000000000000000dd6ac480000000000000000879f419 <|
  consChunk 288 0x8000000000000000042aec4b8000000000000000008c0efd8000000000000000038f448e <|
  consChunk 288 0x800000000000000000b930f48000000000000000024e20e7800000000000000000993da2 <|
  consChunk 288 0x80000000000000016088b6ca8000000000000000006e4dee80000000000000000135fc3e <|
  0x800000000000000254761b9f80000000000005b145c2581e8000000000000000096b17ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1353` pass. -/
theorem node1353_first : firstCheck 1353 node1353 = true := by
  cega

/-- The fields `13` to `24` of the node `1353` pass. -/
theorem node1353_second : fieldsCheck 13 12 1353 node1353 = true := by
  cega

/-- The stored value of the node `1354`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1354 : ℕ :=
  consChunk 288 0x800000000000000264e14ef4800000000000000d1de116cc7ffffffffffffff45114de7d <|
  consChunk 288 0x8000000000000001f2f388fa7ffffffffffffffd575d04937ffffffffffffffc564d29f6 <|
  consChunk 288 0x7ffffffffffffffedf07fa2580000000000000010d1f95cb7ffffffffffffffe782e0887 <|
  consChunk 288 0x800000000000000089a4f1cc7fffffffffffffff6d006528800000000000000114405177 <|
  consChunk 288 0x7fffffffffffffff8f75e9b47fffffffffffffff95cdfa578000000000000000888a2a1f <|
  consChunk 288 0x7fffffffffffffffde1d757980000000000000007db26f3a7fffffffffffffffff411c6d <|
  consChunk 288 0x7ffffffffffffffff07c8e0080000000000000004b9add3b7fffffffffffffffbf467a86 <|
  consChunk 288 0x7fffffffffffffffc834479e7fffffffffffffffef8df0207fffffffffffffffb03c3354 <|
  consChunk 288 0x80000000000000009ed7f78280000000000000008ffc65bd7ffffffffffffffffd8cee58 <|
  consChunk 288 0x80000000000000005b2e96fd80000000000000006f434f07800000000000000091fe2661 <|
  consChunk 288 0x800000000000000006e2d18780000000000000003aa63fe380000000000000004d48a917 <|
  consChunk 288 0x800000000000000016e730d480000000000000002394062f80000000000000002f11353d <|
  consChunk 288 0x80000000000000000051616080000000000000001046bd74800000000000000008985d60 <|
  consChunk 288 0x800000000000000004960fe3800000000000000001d25be180000000000000000c1c95d0 <|
  consChunk 288 0x800000000000000005da96b78000000000000000006e3617800000000000000005e6864e <|
  consChunk 288 0x8000000000000000017c15ac80000000000000000289bea98000000000000000015be09e <|
  consChunk 288 0x80000000000000015b28fbf9800000000000000000f221928000000000000000011d5356 <|
  0x800000000000000276af444080000000000005a5cd7b0787800000000000000009583ec1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1354` pass. -/
theorem node1354_first : firstCheck 1354 node1354 = true := by
  cega

/-- The fields `13` to `24` of the node `1354` pass. -/
theorem node1354_second : fieldsCheck 13 12 1354 node1354 = true := by
  cega

/-- The stored value of the node `1355`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1355 : ℕ :=
  consChunk 288 0x80000000000000025bf73767800000000000000ceb2c9cb27ffffffffffffff47e3e0a19 <|
  consChunk 288 0x8000000000000001ebaf8f467ffffffffffffffd616069487ffffffffffffffc6432ecf9 <|
  consChunk 288 0x7ffffffffffffffee328741080000000000000010921807b7ffffffffffffffe7dd9861c <|
  consChunk 288 0x800000000000000087ab103f7fffffffffffffff6f0b36848000000000000001104a43bd <|
  consChunk 288 0x7fffffffffffffff9107e0647fffffffffffffff976d9cea800000000000000086a17b86 <|
  consChunk 288 0x7fffffffffffffffde85e80280000000000000007bdc9e517fffffffffffffffff33dcf8 <|
  consChunk 288 0x7ffffffffffffffff0c75d6380000000000000004a8d975e7fffffffffffffffc04421ba <|
  consChunk 288 0x7fffffffffffffffc90713317fffffffffffffffefdcc8907fffffffffffffffb16560ac <|
  consChunk 288 0x80000000000000008371fbc3800000000000000074f4c2f87ffffffffffffffffd8a59d2 <|
  consChunk 288 0x8000000000000000523d333480000000000000006152449580000000000000007b5e2013 <|
  consChunk 288 0x800000000000000006aee7688000000000000000384bce8a800000000000000048006ae3 <|
  consChunk 288 0x8000000000000000179da15380000000000000002411079a80000000000000002e982d5b <|
  consChunk 288 0x80000000000000000026443d8000000000000000110d5a19800000000000000009006843 <|
  consChunk 288 0x800000000000000004218c6e8000000000000000024b43a680000000000000000c85c328 <|
  consChunk 288 0x80000000000000000602360080000000000000000030fe8d800000000000000006aa6e8d <|
  consChunk 288 0x800000000000000001de6156800000000000000002110fba800000000000000001c20807 <|
  consChunk 288 0x800000000000000155df3a1780000000000000000134a5ba800000000000000000b58005 <|
  0x8000000000000002b2493a9e800000000000059a6a893f3a80000000000000000945900b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1355` pass. -/
theorem node1355_first : firstCheck 1355 node1355 = true := by
  cega

/-- The fields `13` to `24` of the node `1355` pass. -/
theorem node1355_second : fieldsCheck 13 12 1355 node1355 = true := by
  cega

/-- The stored value of the node `1356`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1356 : ℕ :=
  consChunk 288 0x800000000000000252972369800000000000000cb8a9d3857ffffffffffffff4ab41e8b7 <|
  consChunk 288 0x8000000000000001e40ef34b7ffffffffffffffd6bbc3b657ffffffffffffffc726afc12 <|
  consChunk 288 0x7ffffffffffffffee79e2b1a8000000000000001050d53b37ffffffffffffffe83da775b <|
  consChunk 288 0x8000000000000000858bd8bd7fffffffffffffff7156a9dd80000000000000010c0a822b <|
  consChunk 288 0x7fffffffffffffff92c8991a7fffffffffffffff990407e1800000000000000084827bdc <|
  consChunk 288 0x7fffffffffffffffdf14c9e8800000000000000079f131a37fffffffffffffffff3f3649 <|
  consChunk 288 0x7ffffffffffffffff0fb6c0c800000000000000049604fca7fffffffffffffffc13b81b1 <|
  consChunk 288 0x7fffffffffffffffc9df9d437ffffffffffffffff014b28b7fffffffffffffffb29d88b6 <|
  consChunk 288 0x8000000000000000520de0f0800000000000000047bb97347ffffffffffffffffd99a6ac <|
  consChunk 288 0x8000000000000000377c14d880000000000000003fdd3a8880000000000000004e7735fd <|
  consChunk 288 0x800000000000000004bc83df80000000000000002815838d800000000000000031de6008 <|
  consChunk 288 0x8000000000000000119371b980000000000000001a6e8c558000000000000000217d1996 <|
  consChunk 288 0x800000000000000000074ff380000000000000000cd0ea08800000000000000006ba7636 <|
  consChunk 288 0x800000000000000002c737f6800000000000000001e43c3180000000000000000954eed8 <|
  consChunk 288 0x8000000000000000047b9631800000000000000000064c52800000000000000005367cac <|
  consChunk 288 0x8000000000000000018e9d5f80000000000000000144f34980000000000000000177820f <|
  consChunk 288 0x800000000000000150ab103c800000000000000000ff0f408000000000000000005274fa <|
  0x800000000000000267aef7aa800000000000058f3572f088800000000000000009330bb2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1356` pass. -/
theorem node1356_first : firstCheck 1356 node1356 = true := by
  cega

/-- The fields `13` to `24` of the node `1356` pass. -/
theorem node1356_second : fieldsCheck 13 12 1356 node1356 = true := by
  cega

/-- The stored value of the node `1357`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1357 : ℕ :=
  consChunk 288 0x800000000000000248ced99b800000000000000c866309817ffffffffffffff4d815c258 <|
  consChunk 288 0x8000000000000001dc1c97ae7ffffffffffffffd76652ba97ffffffffffffffc80e9b366 <|
  consChunk 288 0x7ffffffffffffffeec5faf0e800000000000000100e63b997ffffffffffffffe8a272d38 <|
  consChunk 288 0x8000000000000000834b957e7fffffffffffffff73dbeb51800000000000000107891706 <|
  consChunk 288 0x7fffffffffffffff94b325467fffffffffffffff9a91a77980000000000000008232c75e <|
  consChunk 288 0x7fffffffffffffffdfc64f9f800000000000000077f2c0207fffffffffffffffff60ae67 <|
  consChunk 288 0x7ffffffffffffffff11aed258000000000000000481652657fffffffffffffffc22cf370 <|
  consChunk 288 0x7fffffffffffffffcabd328a7ffffffffffffffff037d4f37fffffffffffffffb3e2ee4e <|
  consChunk 288 0x8000000000000000329d813f80000000000000002ce4515f7ffffffffffffffffdb91805 <|
  consChunk 288 0x80000000000000002078cab8800000000000000025ec2cab80000000000000002f975fbf <|
  consChunk 288 0x800000000000000002a1237e800000000000000017041d3c80000000000000001cb4e9dc <|
  consChunk 288 0x800000000000000009a4113880000000000000000e737a2b8000000000000000125f3006 <|
  consChunk 288 0x8000000000000000000dbcbc800000000000000006f9ddc48000000000000000039cce24 <|
  consChunk 288 0x8000000000000000019e8afb800000000000000000f0f6238000000000000000051b64c6 <|
  consChunk 288 0x8000000000000000027fdc4080000000000000000010c8d4800000000000000002b73fc5 <|
  consChunk 288 0x800000000000000000cd1291800000000000000000ca6aac800000000000000000b9025a <|
  consChunk 288 0x80000000000000014b8c1f578000000000000000007d25b580000000000000000043fed1 <|
  0x8000000000000002438d54f080000000000005842f65934680000000000000000920b176

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1357` pass. -/
theorem node1357_first : firstCheck 1357 node1357 = true := by
  cega

/-- The fields `13` to `24` of the node `1357` pass. -/
theorem node1357_second : fieldsCheck 13 12 1357 node1357 = true := by
  cega

/-- The stored value of the node `1358`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1358 : ℕ :=
  consChunk 288 0x80000000000000023eca7b01800000000000000c5481bfe67ffffffffffffff50491f190 <|
  consChunk 288 0x8000000000000001d3fb6ba87ffffffffffffffd81367a177ffffffffffffffc8f87ff9b <|
  consChunk 288 0x7ffffffffffffffef14f8b3b8000000000000000fcb6f9d67ffffffffffffffe90a09b4d <|
  consChunk 288 0x800000000000000080f771777fffffffffffffff7685d9c3800000000000000102dfbc86 <|
  consChunk 288 0x7fffffffffffffff96b828337fffffffffffffff9c17653880000000000000007fc4336e <|
  consChunk 288 0x7fffffffffffffffe08ed111800000000000000075e999487fffffffffffffffff910d39 <|
  consChunk 288 0x7ffffffffffffffff12c45b2800000000000000046ba0ee87fffffffffffffffc3193b71 <|
  consChunk 288 0x7fffffffffffffffcb9d4f5a7ffffffffffffffff04c920e7fffffffffffffffb52ff29f <|
  consChunk 288 0x80000000000000003e73724980000000000000003a06b97c7ffffffffffffffffde37427 <|
  consChunk 288 0x80000000000000001fb78cbd8000000000000000286b5e61800000000000000037a1c09b <|
  consChunk 288 0x80000000000000000214d6fe800000000000000012ccf54c8000000000000000198fa427 <|
  consChunk 288 0x800000000000000006388844800000000000000009d4909a80000000000000000d87bc36 <|
  consChunk 288 0x8000000000000000003435b78000000000000000044122d08000000000000000022ece4f <|
  consChunk 288 0x80000000000000000196c0f080000000000000000037f747800000000000000003436c0e <|
  consChunk 288 0x800000000000000001a8077880000000000000000047a839800000000000000001344584 <|
  consChunk 288 0x8000000000000000003710db80000000000000000103fecf8000000000000000002231fc <|
  consChunk 288 0x800000000000000146820a23800000000000000000193a5380000000000000000094d279 <|
  0x8000000000000002442b22d6800000000000057940e80cf88000000000000000090e8044

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1358` pass. -/
theorem node1358_first : firstCheck 1358 node1358 = true := by
  cega

/-- The fields `13` to `24` of the node `1358` pass. -/
theorem node1358_second : fieldsCheck 13 12 1358 node1358 = true := by
  cega

/-- The stored value of the node `1359`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1359 : ℕ :=
  consChunk 288 0x800000000000000234ca7651800000000000000c23448cb27ffffffffffffff5307b7df1 <|
  consChunk 288 0x8000000000000001cbde759e7ffffffffffffffd8bfa5ef57ffffffffffffffc9e0c5cbe <|
  consChunk 288 0x7ffffffffffffffef642f3cc8000000000000000f88f6acf7ffffffffffffffe971967be <|
  consChunk 288 0x80000000000000007ea27c147fffffffffffffff7935cd6c8000000000000000fe3405a9 <|
  consChunk 288 0x7fffffffffffffff98c150457fffffffffffffff9d967a1280000000000000007d50c57a <|
  consChunk 288 0x7fffffffffffffffe15d692e800000000000000073e1e00c7fffffffffffffffffc5fac4 <|
  consChunk 288 0x7ffffffffffffffff1389e8e8000000000000000455abc9a7fffffffffffffffc401618f <|
  consChunk 288 0x7fffffffffffffffcc7c339e7ffffffffffffffff05c1a0b7fffffffffffffffb67c5d0e <|
  consChunk 288 0x80000000000000006b8db6f180000000000000006418154c7ffffffffffffffffe1130ba <|
  consChunk 288 0x8000000000000000359014f68000000000000000450d9aa680000000000000005fb39730 <|
  consChunk 288 0x800000000000000003892c0180000000000000001ea67c4880000000000000002ac305cc <|
  consChunk 288 0x80000000000000000a087db6800000000000000010416a44800000000000000016d7ec1e <|
  consChunk 288 0x8000000000000000005b3d30800000000000000006d28783800000000000000003967c32 <|
  consChunk 288 0x800000000000000002b328bc8000000000000000004fb55b80000000000000000544a79c <|
  consChunk 288 0x8000000000000000029e78098000000000000000007dedc2800000000000000001e63b85 <|
  consChunk 288 0x80000000000000000045fc1b800000000000000001c1368a8000000000000000002deaac <|
  consChunk 288 0x8000000000000001418c751680000000000000000024daf180000000000000000101fe93 <|
  0x80000000000000024366e906800000000000056e62ba3572800000000000000008fc77a8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1359` pass. -/
theorem node1359_first : firstCheck 1359 node1359 = true := by
  cega

/-- The fields `13` to `24` of the node `1359` pass. -/
theorem node1359_second : fieldsCheck 13 12 1359 node1359 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
