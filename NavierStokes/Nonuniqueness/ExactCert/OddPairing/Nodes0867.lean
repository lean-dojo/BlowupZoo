/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0855
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6936` to `6943` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6936` to `6943`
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

* `node6936` to `node6943`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6936_first`, `_second` to `node6943_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6936`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6936 : ℕ :=
  consChunk 288 0x7ffffffffffffe89e3f87b657ffffffffffff8faec9cd4027fffffffffffff9da7458875 <|
  consChunk 288 0x7ffffffffffffdd17e365cb180000000000000ba0a5938d0800000000000038524d0062d <|
  consChunk 288 0x80000000000000f72d9f239c7ffffffffffffe9093808a76800000000000004bad7f9e05 <|
  consChunk 288 0x7ffffffffffffec547508bf1800000000000001b002280e77fffffffffffff59c4f31a62 <|
  consChunk 288 0x80000000000000415d6c0ee88000000000000076e4ed38e980000000000000062eed5dcb <|
  consChunk 288 0x7fffffffffffffe155b3cd567fffffffffffff8486adc118800000000000007115697681 <|
  consChunk 288 0x7fffffffffffffb541a53e5c7fffffffffffffe41582d387800000000000004e9c2f38e7 <|
  consChunk 288 0x8000000000000012fb32db1480000000000000549080a8df800000000000004a7bc3f80e <|
  consChunk 288 0x8000000015d870baff65c61d8000000004a695f24929cdd6800000000000002c71a40389 <|
  consChunk 288 0x800000000293aa0e50d371168000000003c1377a6340386c8000000007060b5b7f6f664f <|
  consChunk 288 0x80000000002954f46b468dca8000000000f64d9cbe8122b480000000017ccf9ab6d927c8 <|
  consChunk 288 0x800000000031be4eabad098d80000000005f0f00d9efe00f80000000008c3a5de7b45541 <|
  consChunk 288 0x80000000000d28f43458b1448000000000295cd9467e142f80000000000fa5383d4ecb37 <|
  consChunk 288 0x800000000012b9d954eea789800000000004278320f692b080000000001118ceb2706ab3 <|
  consChunk 288 0x8000000000055fdf6c4cbf40800000000006c093bc0c059b8000000000070e7ba6be2ef6 <|
  consChunk 288 0x8000000000022b7f9955fa5880000000000b18e2a8146da28000000000030e2f5185a85a <|
  consChunk 288 0x80000000000000c5837bb26780000000000263b25d0f51fa8000000000030a899f472b3d <|
  0x800000000001d4a0cd1954f3800000000001a6b92a1627f380000000000000008ab89213

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6936` pass. -/
theorem node6936_first : firstCheck 6936 node6936 = true := by
  cega

/-- The fields `13` to `24` of the node `6936` pass. -/
theorem node6936_second : fieldsCheck 13 12 6936 node6936 = true := by
  cega

/-- The stored value of the node `6937`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6937 : ℕ :=
  consChunk 288 0x7ffffffffffffea133df35d77ffffffffffff90aa0f20f577fffffffffffff84fc3cccb6 <|
  consChunk 288 0x7ffffffffffffdd4b837c0ae80000000000000aba0c732d78000000000000381eb418ae8 <|
  consChunk 288 0x80000000000000f27573a2ef7ffffffffffffe8dbed1479e80000000000000435355478a <|
  consChunk 288 0x7ffffffffffffebf56a33d858000000000000014031b252e7fffffffffffff5b8838833b <|
  consChunk 288 0x800000000000003d36dcc0a680000000000000773f2845bf800000000000000909017d5c <|
  consChunk 288 0x7fffffffffffffe071fc0c227fffffffffffff83e4e87e098000000000000074d0947b01 <|
  consChunk 288 0x7fffffffffffffb182965a457fffffffffffffe779ffe56a800000000000004f2b43e4a2 <|
  consChunk 288 0x8000000000000010d24c575a8000000000000056e23c996a800000000000004b2072c648 <|
  consChunk 288 0x80000000164065aa588345718000000004c7b63fdb7fedb1800000000000002d82df5473 <|
  consChunk 288 0x8000000002a2f36a186ae9218000000003d1b294f1a415d780000000072f430a748464d6 <|
  consChunk 288 0x800000000029d2910a938aa08000000000fc14cce7289f038000000001835f8e5fcd6f95 <|
  consChunk 288 0x800000000032d268ca04302e8000000000612767c7bffe4a80000000008ed346f3131d6f <|
  consChunk 288 0x80000000000d64cef837ce7880000000002a5d8bf81fe13a80000000000fe4aad49d66c1 <|
  consChunk 288 0x8000000000131a1de738161380000000000449023e30a6ab8000000000116a349ceaf4ed <|
  consChunk 288 0x8000000000057d286c11f373800000000006ddcbdf50310380000000000738d56d379468 <|
  consChunk 288 0x8000000000023d8079c9a18780000000000b535d3c9687138000000000032f9904ac05eb <|
  consChunk 288 0x80000000000000caffce5f0a80000000000274d47aa9b2d28000000000031a38fee8efb6 <|
  0x800000000001d799ba4fd6ba800000000001ac5dc0cc160180000000000000008ce884de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6937` pass. -/
theorem node6937_first : firstCheck 6937 node6937 = true := by
  cega

/-- The fields `13` to `24` of the node `6937` pass. -/
theorem node6937_second : fieldsCheck 13 12 6937 node6937 = true := by
  cega

/-- The stored value of the node `6938`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6938 : ℕ :=
  consChunk 288 0x7ffffffffffffeba0508c6677ffffffffffff91c5afe5f2d7fffffffffffff6af092e919 <|
  consChunk 288 0x7ffffffffffffdd87ca9d3aa800000000000009c4f29aac2800000000000037df0b46e78 <|
  consChunk 288 0x80000000000000ed511cddb27ffffffffffffe8b01bed98c800000000000003a79017f50 <|
  consChunk 288 0x7ffffffffffffeb94da41db1800000000000000ca0f17ced7fffffffffffff5d800740ea <|
  consChunk 288 0x8000000000000038cacb4b1880000000000000778a08df01800000000000000c07423094 <|
  consChunk 288 0x7fffffffffffffdf89f102ba7fffffffffffff8350f84d5a8000000000000078a8a992bf <|
  consChunk 288 0x7fffffffffffffad9e8ec8287fffffffffffffeb13887054800000000000004fb5e27a1a <|
  consChunk 288 0x800000000000000e88cb1d968000000000000059437c55e8800000000000004bc1270f3d <|
  consChunk 288 0x8000000016ab34ad29a814d98000000004e9fa4a8ba17594800000000000002e98e1730f <|
  consChunk 288 0x8000000002b2b5a523272cc98000000003e2973e15322c06800000000759c28b14eb5977 <|
  consChunk 288 0x80000000002a520fc3695f8480000000010208106e35724880000000018a1aa36bc8f53e <|
  consChunk 288 0x800000000033f0306580f1d88000000000634e486f6c123f8000000000917eda0b028616 <|
  consChunk 288 0x80000000000da2254452148680000000002b6555da11090280000000001024adbf0c45f8 <|
  consChunk 288 0x8000000000137c9ea448192c8000000000046b9716aab828800000000011bedb89fec3f7 <|
  consChunk 288 0x8000000000059bfacc83be13800000000006fbadeef3da6f800000000007642c1c191323 <|
  consChunk 288 0x800000000002500eb3ef108780000000000b8f2574a68d1f80000000000352773b7cbeb8 <|
  consChunk 288 0x80000000000000d0a9986dc7800000000002866627a4f5878000000000032aa655c6f482 <|
  0x800000000001da9d566a5a1f800000000001b220335c4a5580000000000000008f241ccf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6938` pass. -/
theorem node6938_first : firstCheck 6938 node6938 = true := by
  cega

/-- The fields `13` to `24` of the node `6938` pass. -/
theorem node6938_second : fieldsCheck 13 12 6938 node6938 = true := by
  cega

/-- The stored value of the node `6939`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6939 : ℕ :=
  consChunk 288 0x7ffffffffffffed46a29e2047ffffffffffff930378103007fffffffffffff4f7370b9ff <|
  consChunk 288 0x7ffffffffffffddcd38f9c34800000000000008c0a45c22f800000000000037929d71084 <|
  consChunk 288 0x80000000000000e7bac82dfc7ffffffffffffe885e7d2377800000000000003118721d06 <|
  consChunk 288 0x7ffffffffffffeb32c5b6af18000000000000004d4d56f477fffffffffffff5faf3c344c <|
  consChunk 288 0x800000000000003415bc1fb38000000000000077c4827c43800000000000000f2b31bf7c <|
  consChunk 288 0x7fffffffffffffde9d993b5e7fffffffffffff82cbf44724800000000000007c9e6e8c56 <|
  consChunk 288 0x7fffffffffffffa99449de627fffffffffffffeee4ac4d3180000000000000503ba5cf08 <|
  consChunk 288 0x800000000000000c1d3682c0800000000000005bb489d088800000000000004c5d6b255c <|
  consChunk 288 0x800000001718fa38f25086fb80000000050d6e824b2de1e9800000000000002fb39514a9 <|
  consChunk 288 0x8000000002c2f58d5ccae5888000000003f3e976eb6bfc2d80000000078596f2da67d345 <|
  consChunk 288 0x80000000002ad383eeef35258000000001082912cd1bdc528000000001910291cfb41a4a <|
  consChunk 288 0x80000000003518184fe188548000000000658426c9412b948000000000943de079a021e1 <|
  consChunk 288 0x80000000000de1049672c6f780000000002c7473c65d4f78800000000010653c5d1e7fb0 <|
  consChunk 288 0x800000000013e16d47dc777b8000000000048f4a1459d07880000000001216f18c401ee6 <|
  consChunk 288 0x800000000005bc6e869d1d778000000000071a3f2c335e07800000000007908691933488 <|
  consChunk 288 0x800000000002632dd87832c580000000000bcc444d6e7d1e80000000000376d9285172b1 <|
  consChunk 288 0x80000000000000d6828c47788000000000029869b54143bc8000000000033bdc4efaa8f8 <|
  0x800000000001ddabe8b9cbe5800000000001b801693597518000000000000000916ba797

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6939` pass. -/
theorem node6939_first : firstCheck 6939 node6939 = true := by
  cega

/-- The fields `13` to `24` of the node `6939` pass. -/
theorem node6939_second : fieldsCheck 13 12 6939 node6939 = true := by
  cega

/-- The stored value of the node `6940`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6940 : ℕ :=
  consChunk 288 0x7ffffffffffffef076152ce87ffffffffffff94653dd0dea7fffffffffffff3273ec879b <|
  consChunk 288 0x7ffffffffffffde1c4bab28f800000000000007ac6fe867780000000000003738b7475cf <|
  consChunk 288 0x80000000000000e1acda2ae67ffffffffffffe85d731490480000000000000272bd775f7 <|
  consChunk 288 0x7ffffffffffffeacf2a51d8f7ffffffffffffffc9a1cbf487fffffffffffff6218679bec <|
  consChunk 288 0x800000000000002f144dc8c18000000000000077ed75836480000000000000127613a8e8 <|
  consChunk 288 0x7fffffffffffffddad2fec277fffffffffffff8256df66aa8000000000000080b2ca49df <|
  consChunk 288 0x7fffffffffffffa5625e853c7ffffffffffffff2efeb2be68000000000000050bc1e832b <|
  consChunk 288 0x80000000000000098e0f87ea800000000000005e359218a5800000000000004cf4db83c0 <|
  consChunk 288 0x800000001789d697b5593c81800000000532209e8bf3981b8000000000000030d2f81f5d <|
  consChunk 288 0x8000000002d3b8d9eaa1b2b4800000000405ae61204b2ea08000000007b2cf4c6cc493c9 <|
  consChunk 288 0x80000000002b570d5d743b5880000000010e79f0827741bb80000000019819a8a43a47f7 <|
  consChunk 288 0x8000000000364ab05d5cb3a3800000000067c9bf0baf92e0800000000097116d458b5568 <|
  consChunk 288 0x80000000000e217a7ec70b2680000000002d8b3a8762a0ca800000000010a65a7decddbb <|
  consChunk 288 0x80000000001448a3a5fff61c800000000004b42340787c5580000000001272b178dc93ff <|
  consChunk 288 0x800000000005dea0aab3261f8000000000073984b829490e800000000007bdf1231ecbd0 <|
  consChunk 288 0x80000000000276e0f90afdf480000000000c0ac6e114e6078000000000039cce326ffa08 <|
  consChunk 288 0x80000000000000dc8c6ecc01800000000002aae0ffb567118000000000034de6f0528c9d <|
  0x800000000001e0c58b79d981800000000001be020673ca08800000000000000093bf7559

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6940` pass. -/
theorem node6940_first : firstCheck 6940 node6940 = true := by
  cega

/-- The fields `13` to `24` of the node `6940` pass. -/
theorem node6940_second : fieldsCheck 13 12 6940 node6940 = true := by
  cega

/-- The stored value of the node `6941`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6941 : ℕ :=
  consChunk 288 0x7fffffffffffff0e3bd4990d7ffffffffffff95ece3d39d07fffffffffffff13e0f1eb8e <|
  consChunk 288 0x7ffffffffffffde757ddcf9480000000000000687a42978c800000000000036d0a5cbd45 <|
  consChunk 288 0x80000000000000db21e0c93d7ffffffffffffe836df4f3ed800000000000001cad952e4b <|
  consChunk 288 0x7ffffffffffffea6a036f8097ffffffffffffff3ec3a83897fffffffffffff64bdd9123f <|
  consChunk 288 0x8000000000000029c332113d800000000000007803ae631b8000000000000015e8f47b35 <|
  consChunk 288 0x7fffffffffffffdcb92091b67fffffffffffff81f2abe3b48000000000000084e6c25ff0 <|
  consChunk 288 0x7fffffffffffffa1074126617ffffffffffffff737b9e9d8800000000000005136d20374 <|
  consChunk 288 0x8000000000000006d9ce24be8000000000000060c6a73492800000000000004d8725255d <|
  consChunk 288 0x8000000017fded9fa4c468e98000000005581f80b1aaf8638000000000000031f7194e0e <|
  consChunk 288 0x8000000002e50611716778e0800000000417ec1b807dbd028000000007e17c63d200d58e <|
  consChunk 288 0x80000000002bdcd6acf31c76800000000114fd296ebcf91d80000000019f62b9ead4350c <|
  consChunk 288 0x80000000003788a181f32e4f80000000006a1ffe24b1f441800000000099fad2ff738b60 <|
  consChunk 288 0x80000000000e6394bdc0c19680000000002eaa139ecf2824800000000010e81302ebae6e <|
  consChunk 288 0x800000000014b2628d6f4494800000000004da2a67d78732800000000012d2614395381f <|
  consChunk 288 0x80000000000602b2d098a9258000000000075983a4d4ab10800000000007ec7cca17bac2 <|
  consChunk 288 0x8000000000028b2ab3d4efdc80000000000c4abdd2daac72800000000003c4660794b061 <|
  consChunk 288 0x80000000000000e2c918349f800000000002bdcd6ef647db80000000000360d37f29c051 <|
  0x800000000001e3ea92ceeb26800000000001c4230d21d9f48000000000000000961fd8c2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6941` pass. -/
theorem node6941_first : firstCheck 6941 node6941 = true := by
  cega

/-- The fields `13` to `24` of the node `6941` pass. -/
theorem node6941_second : fieldsCheck 13 12 6941 node6941 = true := by
  cega

/-- The stored value of the node `6942`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6942 : ℕ :=
  consChunk 288 0x7fffffffffffff2dcee810c77ffffffffffff979c5df65af7ffffffffffffef3a906deb7 <|
  consChunk 288 0x7ffffffffffffded94bd2464800000000000005518da4bc280000000000003659b2b877f <|
  consChunk 288 0x80000000000000d4146c77207ffffffffffffe8124e34c6180000000000000119818da16 <|
  consChunk 288 0x7ffffffffffffea034b109117fffffffffffffeac6a424827fffffffffffff67a1c0edf6 <|
  consChunk 288 0x80000000000000241f19df6c800000000000007805e57e71800000000000001984c07d47 <|
  consChunk 288 0x7fffffffffffffdbc1f8f3007fffffffffffff81a045a56f80000000000000893b730a5e <|
  consChunk 288 0x7fffffffffffff9c814a8f347ffffffffffffffbbe90c42c8000000000000051ab3a70bc <|
  consChunk 288 0x8000000000000003fedcce64800000000000006367c760df800000000000004e13feca4d <|
  consChunk 288 0x80000000187565f6c646c84b80000000057f7af8586e00548000000000000033201175a2 <|
  consChunk 288 0x8000000002f6e44ff401637880000000042aa972d67fe2ef800000000811b0535b92ae78 <|
  consChunk 288 0x80000000002c651199eb432380000000011bb581c646f3dc8000000001a6e0eed3c52914 <|
  consChunk 288 0x800000000038d2a5c9af575380000000006c87f0d4dfecbd80000000009cfb8e0899a30b <|
  consChunk 288 0x80000000000ea7617c9536b480000000002fd17608c6f26f8000000000112a74dcd2b13e <|
  consChunk 288 0x8000000000151ecf4cae17b880000000000501675a567c18800000000013364e8d871e55 <|
  consChunk 288 0x80000000000628c9dfa229008000000000077a41162a50108000000000081c3d5562c036 <|
  consChunk 288 0x800000000002a00d58f56e2980000000000c8c3c05d7685b800000000003edb0bdf84263 <|
  consChunk 288 0x80000000000000e93a750259800000000002d130106084c280000000000374b041aa8b3d <|
  0x800000000001e71b1f157e71800000000001ca65315fbdef8000000000000000988d271c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6942` pass. -/
theorem node6942_first : firstCheck 6942 node6942 = true := by
  cega

/-- The fields `13` to `24` of the node `6942` pass. -/
theorem node6942_second : fieldsCheck 13 12 6942 node6942 = true := by
  cega

/-- The stored value of the node `6943`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6943 : ℕ :=
  consChunk 288 0x7fffffffffffff4f439eb2a87ffffffffffff9975b7c014a7ffffffffffffed1b9f828a4 <|
  consChunk 288 0x7ffffffffffffdf483739cc38000000000000040971f51a1800000000000035d31f6a9e7 <|
  consChunk 288 0x80000000000000cc7ed772a97ffffffffffffe7efe2d6c198000000000000005e59e5e9b <|
  consChunk 288 0x7ffffffffffffe99afb565967fffffffffffffe124a8e0a07fffffffffffff6ac6606b39 <|
  consChunk 288 0x800000000000001e24977fef8000000000000077f2bfc1f4800000000000001d4a648cc9 <|
  consChunk 288 0x7fffffffffffffdac8547f2a7fffffffffffff8160a1da9b800000000000008db2031ef4 <|
  consChunk 288 0x7fffffffffffff97cec243d9800000000000000086ffbad9800000000000005218c7600d <|
  consChunk 288 0x8000000000000000fb930780800000000000006618e82cdc800000000000004e9b1e71b0 <|
  consChunk 288 0x8000000018f0680e6c5ab87a8000000005a84377e3a3a06680000000000000344df9c36c <|
  consChunk 288 0x8000000003095af925d05e1880000000043ded786c2f3aeb8000000008437deb44f8b13d <|
  consChunk 288 0x80000000002ceff21ae4e01f800000000122a5d84d10bba78000000001ae978e1715c1c1 <|
  consChunk 288 0x80000000003a297df9b3d7ba80000000006f02ad064449858000000000a0152815c0deeb <|
  consChunk 288 0x80000000000eecef966a858980000000003101dc83cccfe78000000000116d8f037153ec <|
  consChunk 288 0x8000000000158e106136fe1b80000000000529e238e17fe58000000000139eca2f0f0342 <|
  consChunk 288 0x800000000006510c7704b5d98000000000079bc26cc9c95a8000000000084d4701088244 <|
  consChunk 288 0x800000000002b58b2210bcdf80000000000ccf54e3c60c1680000000000418bf01085160 <|
  consChunk 288 0x80000000000000efe286f944800000000002e509c48b0fe8800000000003898c2b59f75a <|
  0x800000000001ea57719ca9ae800000000001d0c9570e94f080000000000000009b07b86e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6943` pass. -/
theorem node6943_first : firstCheck 6943 node6943 = true := by
  cega

/-- The fields `13` to `24` of the node `6943` pass. -/
theorem node6943_second : fieldsCheck 13 12 6943 node6943 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
