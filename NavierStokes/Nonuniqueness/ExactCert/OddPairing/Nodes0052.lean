/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0040
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `416` to `423` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `416` to `423`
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

* `node0416` to `node0423`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0416_first`, `_second` to `node0423_first`, `_second`: the two tests of a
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

/-- The stored value of the node `416`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0416 : ℕ :=
  consChunk 288 0x80000000000000155b6af68f7fffffffffffffec8856eb8980000000000000354d5b18b9 <|
  consChunk 288 0x7ffffffffffffff0d28f07a57ffffffffffffffc3b419cae7fffffffffffffe7c0dc52e3 <|
  consChunk 288 0x7ffffffffffffffd555f280b7ffffffffffffffd552ae3a7800000000000000d5894bb32 <|
  consChunk 288 0x800000000000000283f460227ffffffffffffff7fe692742800000000000000d5cc91d91 <|
  consChunk 288 0x80000000000000095b100ad58000000000000003e20009ff7ffffffffffffffb57495679 <|
  consChunk 288 0x800000000000000562a970767fffffffffffffff91262c4d8000000000000006c30c4e4b <|
  consChunk 288 0x8000000000000005586295d68000000000000004d22a14a27ffffffffffffffcd27acd71 <|
  consChunk 288 0x80000000000000006db40721800000000000000776598a457ffffffffffffffb89d93d3b <|
  consChunk 288 0x8000000000d07a0b7e9070eb80000000047e49eb7153aa847ffffffffffffffe064841cb <|
  consChunk 288 0x80000000000bdf98b9f3a46f8000000000c6355612c75922800000000093f7bd51a87040 <|
  consChunk 288 0x8000000000039719b8af4cc9800000000045f22a9896eb02800000000050b86c148429df <|
  consChunk 288 0x80000000001835124f3ae5e9800000000036405b160d99b280000000000520f0bd6d0509 <|
  consChunk 288 0x80000000000b29a7cec35a6780000000000824e87fb2a186800000000002c9945f6e7230 <|
  consChunk 288 0x8000000000041d2837cbc35680000000000f3a218b8141898000000000215897f21d1881 <|
  consChunk 288 0x80000000000a04cd7c3797d880000000000ba957fba07d6680000000000b6d129482d03e <|
  consChunk 288 0x80000000001179dc9277d65080000000000b0d954045ef0e80000000000bfde528c2c83c <|
  consChunk 288 0x80000000000000005bd08a2f800000000002c97348ca95e380000000000818aefa32fcd8 <|
  0x800000000000817e8864641f8000000000008020aee0932780000000000000000370a0c1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `416` pass. -/
theorem node0416_first : firstCheck 416 node0416 = true := by
  cega

/-- The fields `13` to `24` of the node `416` pass. -/
theorem node0416_second : fieldsCheck 13 12 416 node0416 = true := by
  cega

/-- The stored value of the node `417`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0417 : ℕ :=
  consChunk 288 0x80000000000000160c8d57597fffffffffffffec1ee24f258000000000000036be737adb <|
  consChunk 288 0x7ffffffffffffff050498f467ffffffffffffffc61d2ab2f7fffffffffffffe73a7b87c8 <|
  consChunk 288 0x7ffffffffffffffcfb92071c7ffffffffffffffd5855ee98800000000000000d842d2279 <|
  consChunk 288 0x80000000000000026424ccaf7ffffffffffffff804edac78800000000000000dbe7ff434 <|
  consChunk 288 0x8000000000000009943b830a8000000000000003e09a16497ffffffffffffffaf6804e8c <|
  consChunk 288 0x80000000000000053826a8f77fffffffffffffffafc467058000000000000006ec31dbb2 <|
  consChunk 288 0x80000000000000059c33ddc780000000000000052c7088cd7ffffffffffffffcdd0790e0 <|
  consChunk 288 0x80000000000000009c6af5c980000000000000077c77a5047ffffffffffffffb828de887 <|
  consChunk 288 0x8000000000cdac2428e76c7580000000047e4a4da3ce82da7ffffffffffffffe47a7f24a <|
  consChunk 288 0x80000000000b22e6bbcdae618000000000c5085465c78d02800000000096adb68f23bda6 <|
  consChunk 288 0x8000000000036eaedba77d9b8000000000449c29c7545bce800000000052772ec178c667 <|
  consChunk 288 0x80000000001731018e3a1307800000000037190e4e47f1c68000000000057959f2c28b81 <|
  consChunk 288 0x80000000000b1718521cf38c800000000008dfc544b1e74780000000000289a8d9d3f050 <|
  consChunk 288 0x8000000000041c9b792a282580000000000f29af885493258000000000219d371db97769 <|
  consChunk 288 0x80000000000ace8e996e54b580000000000b8eb74b78179180000000000a7ea898a6d884 <|
  consChunk 288 0x800000000010e5929253e77f80000000000af9bdeb94c39580000000000c5419c919ade0 <|
  consChunk 288 0x80000000000000005d3ee8898000000000027a2806f6012e8000000000083abcf45e883b <|
  0x80000000000081ae348323e6800000000000804a9f9a85f08000000000000000037be3e4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `417` pass. -/
theorem node0417_first : firstCheck 417 node0417 = true := by
  cega

/-- The fields `13` to `24` of the node `417` pass. -/
theorem node0417_second : fieldsCheck 13 12 417 node0417 = true := by
  cega

/-- The stored value of the node `418`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0418 : ℕ :=
  consChunk 288 0x8000000000000016bf9c43807fffffffffffffebb563a3c180000000000000383363234d <|
  consChunk 288 0x7fffffffffffffefcb2c8bc27ffffffffffffffc8cbab0e77fffffffffffffe6b5969177 <|
  consChunk 288 0x7ffffffffffffffc9ee64a147ffffffffffffffd5c6dde97800000000000000dae51c6a1 <|
  consChunk 288 0x800000000000000241a0dff67ffffffffffffff80f4c567d800000000000000e1f85216f <|
  consChunk 288 0x8000000000000009cc4e7d0f8000000000000003df0df5787ffffffffffffffa92e54304 <|
  consChunk 288 0x800000000000000509d04d337fffffffffffffffd07ba0208000000000000007140e10c0 <|
  consChunk 288 0x8000000000000005df64bcad8000000000000005881637867ffffffffffffffce87fc98e <|
  consChunk 288 0x8000000000000000cdbcfc3880000000000000077eb96c037ffffffffffffffb7df23a36 <|
  consChunk 288 0x8000000000cae1105041cd5580000000047e453f981814437ffffffffffffffe8c6b691d <|
  consChunk 288 0x80000000000a72cc7e2b38cd8000000000c3d24c5cccee2a800000000099675159f1513e <|
  consChunk 288 0x80000000000346c5755606848000000000433d8e044d9aa6800000000054304bf90feb5e <|
  consChunk 288 0x8000000000162be8791154a9800000000037e3d5ea13898b800000000005e25e2577f99e <|
  consChunk 288 0x80000000000b050d01bec7c1800000000009a51603580b028000000000024ee3b390e644 <|
  consChunk 288 0x8000000000041ee22ad6fb6080000000000f1444f6da1f9b800000000021d32b155eb6d4 <|
  consChunk 288 0x80000000000b9edc50b13cf780000000000b738be63fee0480000000000997c829a51ec4 <|
  consChunk 288 0x800000000010493e0a3dc2ae80000000000ae107d1dc45dc80000000000ca67a570aa883 <|
  consChunk 288 0x80000000000000005eb528348000000000023665faea71108000000000086153bd08feae <|
  0x80000000000081ddb4e993b7800000000000807459bf7e5a800000000000000003873bbe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `418` pass. -/
theorem node0418_first : firstCheck 418 node0418 = true := by
  cega

/-- The fields `13` to `24` of the node `418` pass. -/
theorem node0418_second : fieldsCheck 13 12 418 node0418 = true := by
  cega

/-- The stored value of the node `419`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0419 : ℕ :=
  consChunk 288 0x800000000000001774d4ec637fffffffffffffeb4c20ef6d8000000000000039abf05060 <|
  consChunk 288 0x7fffffffffffffef436c7a0a7ffffffffffffffcbbd7c7507fffffffffffffe632086c40 <|
  consChunk 288 0x7ffffffffffffffc3f40e28d7ffffffffffffffd61853493800000000000000dd6c9e9fc <|
  consChunk 288 0x80000000000000021c7082327ffffffffffffff81d8af33a800000000000000e7fcf50fa <|
  consChunk 288 0x800000000000000a0310a7df8000000000000003dd5d213e7ffffffffffffffa2c9e1019 <|
  consChunk 288 0x8000000000000004d79710867ffffffffffffffff36424fd80000000000000073a88435d <|
  consChunk 288 0x800000000000000621d08c248000000000000005e4fa57227ffffffffffffffcf4de987b <|
  consChunk 288 0x8000000000000001019931d680000000000000077d04088b7ffffffffffffffb7c24f12c <|
  consChunk 288 0x8000000000c81ac5efd85a0d80000000047e3f8a2649ee1e7ffffffffffffffed47d94c3 <|
  consChunk 288 0x800000000009cf30e9b505b38000000000c2915eb3d9942680000000009c2240ecb9d831 <|
  consChunk 288 0x8000000000031f800a0ded97800000000041d7ccef5a390b800000000055e485b718a69b <|
  consChunk 288 0x800000000015263197e37aef8000000000389f7e1a9b71ef8000000000065baa08576f08 <|
  consChunk 288 0x80000000000af382d806d52180000000000a744001cba455800000000002196b2f20205f <|
  consChunk 288 0x8000000000042451903626a580000000000ef9fde2e3f5c1800000000021fa86702df048 <|
  consChunk 288 0x80000000000c7480c702607c80000000000b57dbbbbb01e9800000000008b97ad6171fb5 <|
  consChunk 288 0x80000000000fa5afa65043ce80000000000ac3a5e1ef322880000000000cf4742aa84137 <|
  consChunk 288 0x800000000000000060336ecf800000000001fe6a7034ebc08000000000088c8b6e39f67a <|
  0x800000000000820d6519163a800000000000809e38c46b5180000000000000000392a86e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `419` pass. -/
theorem node0419_first : firstCheck 419 node0419 = true := by
  cega

/-- The fields `13` to `24` of the node `419` pass. -/
theorem node0419_second : fieldsCheck 13 12 419 node0419 = true := by
  cega

/-- The stored value of the node `420`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0420 : ℕ :=
  consChunk 288 0x80000000000000182cb3a47a7fffffffffffffeae3a29a55800000000000003b27a1f24d <|
  consChunk 288 0x7fffffffffffffeeb96a65127ffffffffffffffceed746567fffffffffffffe5af759f58 <|
  consChunk 288 0x7ffffffffffffffbdc65e6067ffffffffffffffd67bb6668800000000000000dfd3757c2 <|
  consChunk 288 0x8000000000000001f4aa540a7ffffffffffffff82f9830b3800000000000000edf7157ab <|
  consChunk 288 0x800000000000000a3838f11f8000000000000003db86c1867ffffffffffffff9c3e4e37e <|
  consChunk 288 0x8000000000000004a162fb0d800000000000000018a0509e80000000000000075f8347f2 <|
  consChunk 288 0x80000000000000066355e66a80000000000000064305543e7ffffffffffffffd021c0820 <|
  consChunk 288 0x800000000000000137e64fa280000000000000077742797f7ffffffffffffffb7d3bcfd7 <|
  consChunk 288 0x8000000000c55ae83d399d2680000000047e3d5b445b2cbd7fffffffffffffff1fc35131 <|
  consChunk 288 0x800000000009381291e429738000000000c143ec5858a66f80000000009edc5e69b6588c <|
  consChunk 288 0x800000000002f8fcb0d234a18000000000406c3b8b2cc11e8000000000579487490545bd <|
  consChunk 288 0x8000000000142059ee97edec8000000000394aee1fc67fc8800000000006e4d5c2c92661 <|
  consChunk 288 0x80000000000ae276cf72dcc480000000000b4ca1b8351a30800000000001e967f3a2ebbe <|
  consChunk 288 0x8000000000042d3bcf91451580000000000edaf7db8e2ecf800000000022136357be9839 <|
  consChunk 288 0x80000000000d4e3a4854d93680000000000b3baceafac945800000000007e4b45b8834b5 <|
  consChunk 288 0x80000000000efbc67acfa5f280000000000aa1d9b8291d8180000000000d3d7dd8fc6493 <|
  consChunk 288 0x800000000000000061b9e2a2800000000001d25ff686ff4b800000000008bc6fd2ec2744 <|
  0x800000000000823d8c3a448680000000000080c883c56fce8000000000000000039e2a10

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `420` pass. -/
theorem node0420_first : firstCheck 420 node0420 = true := by
  cega

/-- The fields `13` to `24` of the node `420` pass. -/
theorem node0420_second : fieldsCheck 13 12 420 node0420 = true := by
  cega

/-- The stored value of the node `421`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0421 : ℕ :=
  consChunk 288 0x8000000000000018e7d99ce07fffffffffffffea7c979ff6800000000000003ca5da241b <|
  consChunk 288 0x7fffffffffffffee2da215df7ffffffffffffffd2549928c7fffffffffffffe52d62bb2c <|
  consChunk 288 0x7ffffffffffffffb7605e47e7ffffffffffffffd6f37a962800000000000000e21256123 <|
  consChunk 288 0x8000000000000001ca6e63687ffffffffffffff845544e44800000000000000f3e8efd88 <|
  consChunk 288 0x800000000000000a6b73f02e8000000000000003d988f2987ffffffffffffff95900fb35 <|
  consChunk 288 0x80000000000000046717617080000000000000004058096f800000000000000782df094d <|
  consChunk 288 0x8000000000000006a3d5a5298000000000000006a224745c7ffffffffffffffd102e95b4 <|
  consChunk 288 0x80000000000000017085368a80000000000000076d645f367ffffffffffffffb8147044b <|
  consChunk 288 0x8000000000c2a26f57b0a21e80000000047e415ac103b8207fffffffffffffff6e1c7a51 <|
  consChunk 288 0x800000000008ad8b660ef7098000000000bfe8f8e5a881c48000000000a194199a2bb19c <|
  consChunk 288 0x800000000002d352c379eb1080000000003efbdff9400bea80000000005940a41c2d2f9a <|
  consChunk 288 0x8000000000131b00d4c1028d800000000039e54d6df3b71f8000000000077d70c56fd8d5 <|
  consChunk 288 0x80000000000ad1e61351452880000000000c2d8a255bf367800000000001bf04e5d23a1f <|
  consChunk 288 0x80000000000439ed9af4c0c780000000000eb75002a6f20f8000000000221dd21a4bf6f5 <|
  consChunk 288 0x80000000000e2ac40ac485d680000000000b1f0598a33eb48000000000071a4cf41beeb7 <|
  consChunk 288 0x80000000000e4c71b8df54fa80000000000a7bf6a2625b7780000000000d811a6d8a3a84 <|
  consChunk 288 0x80000000000000006348aa9a800000000001b25dcade2300800000000008f1002bbd3a3d <|
  0x800000000000826e54dcba5b80000000000080f36545a90d800000000000000003a9c0c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `421` pass. -/
theorem node0421_first : firstCheck 421 node0421 = true := by
  cega

/-- The fields `13` to `24` of the node `421` pass. -/
theorem node0421_second : fieldsCheck 13 12 421 node0421 = true := by
  cega

/-- The stored value of the node `422`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0422 : ℕ :=
  consChunk 288 0x8000000000000019a6ea89607fffffffffffffea17b14e22800000000000003e25f8b61a <|
  consChunk 288 0x7fffffffffffffeda0927e037ffffffffffffffd5ebc3a1a7fffffffffffffe4ab51e173 <|
  consChunk 288 0x7ffffffffffffffb0bcfba867ffffffffffffffd78220211800000000000000e421ccb9d <|
  consChunk 288 0x80000000000000019ddf00157ffffffffffffff85e9cd376800000000000000f9d4dee3e <|
  consChunk 288 0x800000000000000a9c6c85288000000000000003d7624a4d7ffffffffffffff8ec3cd7bd <|
  consChunk 288 0x8000000000000004289855f480000000000000006ab2d3fb8000000000000007a47ad990 <|
  consChunk 288 0x8000000000000006e3314e2980000000000000070243f41a7ffffffffffffffd1f0d081a <|
  consChunk 288 0x8000000000000001ab542a2580000000000000075f5c27ba7ffffffffffffffb88559f8f <|
  consChunk 288 0x8000000000bff177abc670ae80000000047e4c16399391b27fffffffffffffffbf6581d5 <|
  consChunk 288 0x8000000000082fcc6ee2471c8000000000be8068c688c5448000000000a448c9c4a8c028 <|
  consChunk 288 0x800000000002ae9238e5e00580000000003d8756c5dbf62d80000000005ae8aa29deb773 <|
  consChunk 288 0x80000000001216ef5d47438a80000000003a6e1ce02bab31800000000008250f8c519a9c <|
  consChunk 288 0x80000000000ac1ce212a605480000000000d1631076da4638000000000019a6d08f8c8e2 <|
  consChunk 288 0x8000000000044aacf6eef1c380000000000e8f226a37455180000000002219cd885dcdd5 <|
  consChunk 288 0x80000000000f08de3abf8a0680000000000b01ebc91bfb4b8000000000065aff86af8afe <|
  consChunk 288 0x80000000000d98b05502597f80000000000a52634cd0cf4180000000000dbedbc397265c <|
  consChunk 288 0x800000000000000064dfee4b8000000000019e669f5b7e1d8000000000092a2ec7ac182f <|
  0x800000000000829fc27d7232800000000000811ee0b5864c800000000000000003b56ca4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `422` pass. -/
theorem node0422_first : firstCheck 422 node0422 = true := by
  cega

/-- The fields `13` to `24` of the node `422` pass. -/
theorem node0422_second : fieldsCheck 13 12 422 node0422 = true := by
  cega

/-- The stored value of the node `423`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0423 : ℕ :=
  consChunk 288 0x800000000000001a6a6995ba7fffffffffffffe9b57e6661800000000000003fa77e542a <|
  consChunk 288 0x7fffffffffffffed12a571b87ffffffffffffffd9ad4be957fffffffffffffe428e0f7aa <|
  consChunk 288 0x7ffffffffffffffa9d8309417ffffffffffffffd829c177e800000000000000e5fb86646 <|
  consChunk 288 0x80000000000000016f193b787ffffffffffffff87b58c552800000000000000ffbc60ec8 <|
  consChunk 288 0x800000000000000acad4d4f08000000000000003d51346cf7ffffffffffffff87ddbfc72 <|
  consChunk 288 0x8000000000000003e5d06ac4800000000000000097d1bf168000000000000007c4380062 <|
  consChunk 288 0x80000000000000072149477780000000000000076348e8197ffffffffffffffd2eb02da5 <|
  consChunk 288 0x8000000000000001e8320b6080000000000000074d1d04497ffffffffffffffb927a1e99 <|
  consChunk 288 0x8000000000bd4742fba10f5380000000047e5be48d7d1279800000000000000013793280 <|
  consChunk 288 0x800000000007bf13687210538000000000bd0b0db80d81888000000000a6facc3f7829c3 <|
  consChunk 288 0x8000000000028ac4b274c84180000000003c0ed10a3e6c4780000000005c8bd2727cc98f <|
  consChunk 288 0x8000000000111515e4f00aaa80000000003ae53e2c40a2e3800000000008db575ba2934e <|
  consChunk 288 0x80000000000ab22cd46f43d180000000000e05b2531fc0888000000000017bc80f510f42 <|
  consChunk 288 0x8000000000045fb930a398c080000000000e628adbd5c15e8000000000220737cc59950d <|
  consChunk 288 0x80000000000fe7539f47da1080000000000ae46546a3923d800000000005a76b9cf6b6dd <|
  consChunk 288 0x80000000000ce18e6ac1374a80000000000a25999855236680000000000df66386c504a5 <|
  consChunk 288 0x8000000000000000667fd5ed80000000000196672404f16b80000000000967e086b81dcd <|
  0x80000000000082d1ada4e7e8800000000000814ace90e9b5800000000000000003c12dd0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `423` pass. -/
theorem node0423_first : firstCheck 423 node0423 = true := by
  cega

/-- The fields `13` to `24` of the node `423` pass. -/
theorem node0423_second : fieldsCheck 13 12 423 node0423 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
