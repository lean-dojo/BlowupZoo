/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0139
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1208` to `1215` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1208` to `1215`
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

* `node1208` to `node1215`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1208_first`, `_second` to `node1215_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1208`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1208 : ℕ :=
  consChunk 288 0x800000000000001c2302e5348000000000000098ac3727f97fffffffffffff7720837b23 <|
  consChunk 288 0x80000000000000167d302e777fffffffffffffe0d17fdc8a7fffffffffffffd5860dc7d2 <|
  consChunk 288 0x7ffffffffffffff301f74c12800000000000000bfac9ee577fffffffffffffeded6d9b22 <|
  consChunk 288 0x80000000000000064433741b7ffffffffffffff98db49073800000000000000cbcc60d55 <|
  consChunk 288 0x7ffffffffffffffb2d0636e87ffffffffffffffb20b4e59b80000000000000066e6e4ad5 <|
  consChunk 288 0x7ffffffffffffffe503f1f908000000000000005dc694bd57ffffffffffffffff56a2208 <|
  consChunk 288 0x7fffffffffffffff66ffb1bd80000000000000032f5ad0967ffffffffffffffcffb04991 <|
  consChunk 288 0x7ffffffffffffffd9b7c3c567fffffffffffffff387168a77ffffffffffffffc33d83fb9 <|
  consChunk 288 0x80000000000000868f8121c380000000000000d73ed7edb180000000000000000197378f <|
  consChunk 288 0x80000000000000243730c97f800000000000002b68f3fa4f8000000000000037820565dc <|
  consChunk 288 0x800000000000002b3bc2328f80000000000000332a57978f80000000000000238e3d953c <|
  consChunk 288 0x800000000000002831aa2f06800000000000001dcdde2b2580000000000000129c37b43d <|
  consChunk 288 0x80000000000000007a304a29800000000000002fe5b01d678000000000000000a52a9356 <|
  consChunk 288 0x800000000000000f0722378380000000000000001ecb1801800000000000003efe94b9e2 <|
  consChunk 288 0x8000000000000031b5cf94d48000000000000001bc4333e88000000000000019086fce16 <|
  consChunk 288 0x80000000000000001549212b8000000000000018aa8e5f1d800000000000000a0b35f001 <|
  consChunk 288 0x800000000000000fd5c30134800000000000000b1469de3a800000000000001439d25c17 <|
  0x8000000000000c83bd0f099b800000000000144098a2fbf18000000000000001ac433878

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1208` pass. -/
theorem node1208_first : firstCheck 1208 node1208 = true := by
  cega

/-- The fields `13` to `24` of the node `1208` pass. -/
theorem node1208_second : fieldsCheck 13 12 1208 node1208 = true := by
  cega

/-- The stored value of the node `1209`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1209 : ℕ :=
  consChunk 288 0x800000000000001b91be32eb8000000000000095d6bba3497fffffffffffff79c7958fa5 <|
  consChunk 288 0x8000000000000016168f4b0c7fffffffffffffe16f9976d17fffffffffffffd64cb951e2 <|
  consChunk 288 0x7ffffffffffffff33ccd77fb800000000000000bc9a62a417fffffffffffffee4ddc5077 <|
  consChunk 288 0x8000000000000006258ae9967ffffffffffffff9a6272edf800000000000000c78b107ae <|
  consChunk 288 0x7ffffffffffffffb3b5772517ffffffffffffffb3913900a8000000000000006470d3563 <|
  consChunk 288 0x7ffffffffffffffe5e2fcfc38000000000000005bb49618e7ffffffffffffffff643a1af <|
  consChunk 288 0x7fffffffffffffff65be7253800000000000000327f5894e7ffffffffffffffd0fcd4bb2 <|
  consChunk 288 0x7ffffffffffffffda215c7b97fffffffffffffff3c966eeb7ffffffffffffffc4bfdf3c4 <|
  consChunk 288 0x800000000000006b7a75cc7e80000000000000ac938c9cd07ffffffffffffffffe0411cb <|
  consChunk 288 0x800000000000001cf5e3b9528000000000000022b4210a25800000000000002c4fc5a33f <|
  consChunk 288 0x80000000000000212d01fa39800000000000002857201120800000000000001c5b0f641f <|
  consChunk 288 0x800000000000002034f091ef8000000000000017d955ba53800000000000000f0e348348 <|
  consChunk 288 0x800000000000000061c9130e8000000000000025be98700a80000000000000009645c17e <|
  consChunk 288 0x800000000000000bdcd76b398000000000000000187274e88000000000000031b78f4c46 <|
  consChunk 288 0x80000000000000271f482393800000000000000159caf8e38000000000000013bbc197c6 <|
  consChunk 288 0x8000000000000000105d615c800000000000001376e1e4418000000000000007d30352be <|
  consChunk 288 0x800000000000000f8938903c8000000000000008ba00e07e80000000000000100407b487 <|
  0x8000000000000b6d973452c7800000000000141275e6d1d38000000000000001abaf976d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1209` pass. -/
theorem node1209_first : firstCheck 1209 node1209 = true := by
  cega

/-- The fields `13` to `24` of the node `1209` pass. -/
theorem node1209_second : fieldsCheck 13 12 1209 node1209 = true := by
  cega

/-- The stored value of the node `1210`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1210 : ℕ :=
  consChunk 288 0x800000000000001b030ba45d80000000000000930dc6c4a97fffffffffffff7c5fdcf8f8 <|
  consChunk 288 0x8000000000000015b053fca47fffffffffffffe20ad271267fffffffffffffd71131adc1 <|
  consChunk 288 0x7ffffffffffffff377c5073a800000000000000b985a0cfc7fffffffffffffeeac5e6ba0 <|
  consChunk 288 0x8000000000000006072f10a67ffffffffffffff9bf76af5e800000000000000c35de6f2a <|
  consChunk 288 0x7ffffffffffffffb4abd81937ffffffffffffffb50d221a5800000000000000620ba5286 <|
  consChunk 288 0x7ffffffffffffffe6ba8995b80000000000000059b0fe7977ffffffffffffffff73ea2b8 <|
  consChunk 288 0x7fffffffffffffff64b7426f80000000000000031f9cbdb97ffffffffffffffd1f66dc26 <|
  consChunk 288 0x7ffffffffffffffda91a3f887fffffffffffffff40653cf27ffffffffffffffc6342c108 <|
  consChunk 288 0x800000000000005486e356fa800000000000008950a106ec7ffffffffffffffffaff32a6 <|
  consChunk 288 0x800000000000001705326c0d800000000000001b3dbcfcf080000000000000233116b699 <|
  consChunk 288 0x8000000000000018dc5e3159800000000000001f675769bc80000000000000162c6207ea <|
  consChunk 288 0x800000000000001962bd9a7b8000000000000012eb2a07a6800000000000000bf2119a0e <|
  consChunk 288 0x80000000000000004d6c19ab800000000000001d467c077980000000000000008dcdbd03 <|
  consChunk 288 0x80000000000000093ac09ede800000000000000013e491dd800000000000002682fb59f1 <|
  consChunk 288 0x800000000000001e324fedcd800000000000000107b2de26800000000000000f4b10ee53 <|
  consChunk 288 0x80000000000000000c140f8a800000000000000f1ab55f448000000000000005fb092c30 <|
  consChunk 288 0x800000000000000f3e4bbcbc8000000000000006bacae726800000000000000c7639fcf8 <|
  0x8000000000000a5ec43bb0c580000000000013e430b3a06b8000000000000001ab2afe1a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1210` pass. -/
theorem node1210_first : firstCheck 1210 node1210 = true := by
  cega

/-- The fields `13` to `24` of the node `1210` pass. -/
theorem node1210_second : fieldsCheck 13 12 1210 node1210 = true := by
  cega

/-- The stored value of the node `1211`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1211 : ℕ :=
  consChunk 288 0x800000000000001a774c73b68000000000000090518ac19e7fffffffffffff7ee94f3922 <|
  consChunk 288 0x80000000000000154adcd46e7fffffffffffffe2a2ddd21b7fffffffffffffd7d3175560 <|
  consChunk 288 0x7ffffffffffffff3b28b45fc800000000000000b670452e37fffffffffffffef08b1446b <|
  consChunk 288 0x8000000000000005e93e04827ffffffffffffff9d960b6fd800000000000000bf48693b0 <|
  consChunk 288 0x7ffffffffffffffb5b065aab7ffffffffffffffb67f746808000000000000005fb9c5f81 <|
  consChunk 288 0x7ffffffffffffffe788d735380000000000000057bcbe8167ffffffffffffffff848ab39 <|
  consChunk 288 0x7fffffffffffffff63f8d0df8000000000000003167246817ffffffffffffffd2e81e350 <|
  consChunk 288 0x7ffffffffffffffdb08087377fffffffffffffff43f1d1027ffffffffffffffc799d460f <|
  consChunk 288 0x80000000000000418039edc0800000000000006c93272b9b7ffffffffffffffff87919fb <|
  consChunk 288 0x800000000000001240eaf1ec8000000000000015080e930c800000000000001be6c6b317 <|
  consChunk 288 0x800000000000001224a95b4b8000000000000018291fa7e98000000000000011054a5ff1 <|
  consChunk 288 0x8000000000000013aeaf462a800000000000000ee8a15b30800000000000000950f0be54 <|
  consChunk 288 0x80000000000000003ca1c3dc80000000000000165503dc6580000000000000008b813bec <|
  consChunk 288 0x800000000000000712efa6c2800000000000000011419d34800000000000001d3d627af5 <|
  consChunk 288 0x8000000000000016d18a433e8000000000000000c48df89a800000000000000ba39f7a54 <|
  consChunk 288 0x800000000000000008ea1129800000000000000b82b8e98c80000000000000047a7194cc <|
  consChunk 288 0x800000000000000ef4f2bcfc800000000000000511d18732800000000000000983c1e3a4 <|
  0x8000000000000959098acabd80000000000013b5c52b59098000000000000001aab5e990

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1211` pass. -/
theorem node1211_first : firstCheck 1211 node1211 = true := by
  cega

/-- The fields `13` to `24` of the node `1211` pass. -/
theorem node1211_second : fieldsCheck 13 12 1211 node1211 = true := by
  cega

/-- The stored value of the node `1212`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1212 : ℕ :=
  consChunk 288 0x8000000000000019ef0fb076800000000000008da26dc1b67fffffffffffff8163b54222 <|
  consChunk 288 0x8000000000000014e6adb7837fffffffffffffe33747c6ac7fffffffffffffd891df6808 <|
  consChunk 288 0x7ffffffffffffff3ecaeeb39800000000000000b35d0bb877fffffffffffffef6271ef9c <|
  consChunk 288 0x8000000000000005cbe348a57ffffffffffffff9f38caffc800000000000000bb4fca1b8 <|
  consChunk 288 0x7ffffffffffffffb6bef2f217ffffffffffffffb7e8a61488000000000000005d7ec249e <|
  consChunk 288 0x7ffffffffffffffe84b71c1980000000000000055d94d9a77ffffffffffffffff948420c <|
  consChunk 288 0x7fffffffffffffff6397992480000000000000030ca3da4b7ffffffffffffffd3d241fe1 <|
  consChunk 288 0x7ffffffffffffffdb83c29f97fffffffffffffff475665c97ffffffffffffffc8efeb2d4 <|
  consChunk 288 0x800000000000003214ca07868000000000000055640d39807ffffffffffffffff65c87c1 <|
  consChunk 288 0x800000000000000e77db3a70800000000000001002d0c8b880000000000000161b8c0738 <|
  consChunk 288 0x800000000000000cdcefdee9800000000000001263b7e47e800000000000000cdcb7d280 <|
  consChunk 288 0x800000000000000f091c54f4800000000000000bb276afe080000000000000072d59a749 <|
  consChunk 288 0x80000000000000002ee796f58000000000000010bf9d86e680000000000000008d97f78a <|
  consChunk 288 0x800000000000000556cff87c80000000000000001071388b8000000000000015bf94d6f4 <|
  consChunk 288 0x8000000000000010dc9bb87b80000000000000008ec45ee38000000000000008b16f16c7 <|
  consChunk 288 0x80000000000000000737e52d80000000000000089ac2c14280000000000000034802de03 <|
  consChunk 288 0x800000000000000ead24095f8000000000000003b94b7f5d80000000000000071efd1d5a <|
  0x800000000000085cb4a5dce38000000000001387e7300f928000000000000001aa413225

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1212` pass. -/
theorem node1212_first : firstCheck 1212 node1212 = true := by
  cega

/-- The fields `13` to `24` of the node `1212` pass. -/
theorem node1212_second : fieldsCheck 13 12 1212 node1212 = true := by
  cega

/-- The stored value of the node `1213`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1213 : ℕ :=
  consChunk 288 0x80000000000000196aebf97e800000000000008b00e4e42f7fffffffffffff83ced0b075 <|
  consChunk 288 0x80000000000000148452a9847fffffffffffffe3c79599817fffffffffffffd94cf4b2c4 <|
  consChunk 288 0x7ffffffffffffff425b8b8ee800000000000000b04ef69e37fffffffffffffefb9382a0a <|
  consChunk 288 0x8000000000000005af4cd7e87ffffffffffffffa0d9d3b25800000000000000b77988dfa <|
  consChunk 288 0x7ffffffffffffffb7d30afbd7ffffffffffffffb9492edf58000000000000005b5e4d9ef <|
  consChunk 288 0x7ffffffffffffffe8ffd52e3800000000000000540832c637ffffffffffffffffa22e551 <|
  consChunk 288 0x7fffffffffffffff63a84bf880000000000000030262f8d67ffffffffffffffd4b53b256 <|
  consChunk 288 0x7ffffffffffffffdc03f01e87fffffffffffffff4aae27e17ffffffffffffffca3582206 <|
  consChunk 288 0x8000000000000025daeaadec8000000000000042cdfa8e8c7ffffffffffffffff4926f69 <|
  consChunk 288 0x800000000000000b70737aab800000000000000c0b79d733800000000000001172952e55 <|
  consChunk 288 0x8000000000000008d76cf51e800000000000000dd79439348000000000000009993b9601 <|
  consChunk 288 0x800000000000000b5a49ea7c800000000000000923d8ca7f80000000000000057df09a14 <|
  consChunk 288 0x800000000000000023cd1c83800000000000000c584499d0800000000000000090535806 <|
  consChunk 288 0x8000000000000003f77186ab800000000000000010b0e0a2800000000000000fdb3813be <|
  consChunk 288 0x800000000000000c2e2c7ad2800000000000000064b9246e80000000000000065e5caba8 <|
  consChunk 288 0x800000000000000006bf8ea880000000000000064ded7af3800000000000000259be4d74 <|
  consChunk 288 0x800000000000000e66d65a6c8000000000000002a9ee83a5800000000000000539253b44 <|
  0x800000000000076be898d74c8000000000001359c980dee68000000000000001a9de4c4b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1213` pass. -/
theorem node1213_first : firstCheck 1213 node1213 = true := by
  cega

/-- The fields `13` to `24` of the node `1213` pass. -/
theorem node1213_second : fieldsCheck 13 12 1213 node1213 = true := by
  cega

/-- The stored value of the node `1214`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1214 : ℕ :=
  consChunk 288 0x8000000000000018eb580a6180000000000000886d4d37f27fffffffffffff862a81d691 <|
  consChunk 288 0x800000000000001424416ba07fffffffffffffe45366c0e87fffffffffffffda03da419e <|
  consChunk 288 0x7ffffffffffffff45d44f417800000000000000ad48bbce97ffffffffffffff00cb23494 <|
  consChunk 288 0x8000000000000005939fe8627ffffffffffffffa27424862800000000000000b3ca02c18 <|
  consChunk 288 0x7ffffffffffffffb8e8bdcc77ffffffffffffffbaa17df6c800000000000000595b400ba <|
  consChunk 288 0x7ffffffffffffffe9a4156f9800000000000000524a8a2bb7ffffffffffffffffac320b5 <|
  consChunk 288 0x7fffffffffffffff643a20f18000000000000002f7dc63b27ffffffffffffffd5916a169 <|
  consChunk 288 0x7ffffffffffffffdc87b0cb47fffffffffffffff4e0fc4fd7ffffffffffffffcb6a00ec8 <|
  consChunk 288 0x800000000000001c64cfd08b8000000000000033f9b95b387ffffffffffffffff3061b11 <|
  consChunk 288 0x8000000000000008f679ec0f8000000000000008f9e9ddfc800000000000000d9f9f178b <|
  consChunk 288 0x8000000000000005e2b9b1b5800000000000000a461bff578000000000000007184df1c7 <|
  consChunk 288 0x8000000000000008831dafee8000000000000007174d2024800000000000000430f5d88c <|
  consChunk 288 0x80000000000000001b044bd28000000000000008ef6fd59680000000000000008f485907 <|
  consChunk 288 0x8000000000000002e65180ca800000000000000010bdbfa5800000000000000b5b27dec4 <|
  consChunk 288 0x80000000000000089c219e89800000000000000044e3e930800000000000000492c21443 <|
  consChunk 288 0x800000000000000006bb204f800000000000000487099eaa8000000000000001a50d053f <|
  consChunk 288 0x800000000000000e2200a6e78000000000000001dae067b28000000000000003c2719e35 <|
  0x8000000000000688f848fd02800000000000132b68d9ce518000000000000001a98dc142

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1214` pass. -/
theorem node1214_first : firstCheck 1214 node1214 = true := by
  cega

/-- The fields `13` to `24` of the node `1214` pass. -/
theorem node1214_second : fieldsCheck 13 12 1214 node1214 = true := by
  cega

/-- The stored value of the node `1215`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1215 : ℕ :=
  consChunk 288 0x8000000000000018708a8f608000000000000085e7cb127f7fffffffffffff8876e67c5b <|
  consChunk 288 0x8000000000000013c6c07c5c7fffffffffffffe4da8fedb17fffffffffffffdab6480581 <|
  consChunk 288 0x7ffffffffffffff4931838ad800000000000000aa4c4a0c27ffffffffffffff05cbba9f1 <|
  consChunk 288 0x800000000000000578efceb97ffffffffffffffa4047ee0d800000000000000b04345980 <|
  consChunk 288 0x7ffffffffffffffb9fd49a0e7ffffffffffffffbbf1f1b828000000000000005776c2401 <|
  consChunk 288 0x7ffffffffffffffea37670d680000000000000050a0a178f7ffffffffffffffffb1d74a9 <|
  consChunk 288 0x7fffffffffffffff6552468d8000000000000002ed3101937ffffffffffffffd66727391 <|
  consChunk 288 0x7ffffffffffffffdd0e404037fffffffffffffff5188fffa7ffffffffffffffcc8d6bfbb <|
  consChunk 288 0x80000000000000154fd6725280000000000000283eb1ba327ffffffffffffffff1a8965d <|
  consChunk 288 0x8000000000000006e83d46ee8000000000000006ad5f4afd800000000000000a775d4ca0 <|
  consChunk 288 0x8000000000000003cc8768c680000000000000077bf20541800000000000000539b33c5c <|
  consChunk 288 0x800000000000000661b3632980000000000000056e84a530800000000000000334968111 <|
  consChunk 288 0x80000000000000001456782e8000000000000006582531188000000000000000879fa3d0 <|
  consChunk 288 0x8000000000000002162d7ed780000000000000000f84550c800000000000000806d4be0b <|
  consChunk 288 0x8000000000000005f9a938a080000000000000002dc9d6e38000000000000003375d92f5 <|
  consChunk 288 0x8000000000000000065f39b08000000000000003312667aa80000000000000011f749b0f <|
  consChunk 288 0x800000000000000dde9a2205800000000000000142427b868000000000000002aa60a651 <|
  0x80000000000005b7184fc7f580000000000012fcd66735a28000000000000001a94e582f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1215` pass. -/
theorem node1215_first : firstCheck 1215 node1215 = true := by
  cega

/-- The fields `13` to `24` of the node `1215` pass. -/
theorem node1215_second : fieldsCheck 13 12 1215 node1215 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
