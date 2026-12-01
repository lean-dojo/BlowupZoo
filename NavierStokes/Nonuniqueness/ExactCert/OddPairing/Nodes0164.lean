/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0152
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1312` to `1319` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1312` to `1319`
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

* `node1312` to `node1319`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1312_first`, `_second` to `node1319_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1312`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1312 : ℕ :=
  consChunk 288 0x80000000000000049a1866ae8000000000000019492703c67fffffffffffffe97a6ba362 <|
  consChunk 288 0x8000000000000003bf215bf47ffffffffffffffae294c1967ffffffffffffff8f2ef88c1 <|
  consChunk 288 0x7ffffffffffffffdd5522b6c8000000000000002061e577d7ffffffffffffffd0f31a670 <|
  consChunk 288 0x800000000000000108489f907ffffffffffffffee67314c08000000000000002126f07c4 <|
  consChunk 288 0x7fffffffffffffff285fc4717fffffffffffffff33126cb8800000000000000105ab2646 <|
  consChunk 288 0x7fffffffffffffffbfbbf0ec8000000000000000f1ae02267fffffffffffffffff39d0eb <|
  consChunk 288 0x7fffffffffffffffe17c8b28800000000000000090d4cc777fffffffffffffff8314fb97 <|
  consChunk 288 0x7fffffffffffffff949e51ca7fffffffffffffffdfac13e77fffffffffffffff66a9d4aa <|
  consChunk 288 0x80000000000000006c7da8d88000000000000000650c030f7ffffffffffffffffbc1a8ee <|
  consChunk 288 0x800000000000000036336e1b8000000000000000457aed9c800000000000000060621f67 <|
  consChunk 288 0x8000000000000000036f4c1380000000000000001f3ff61180000000000000002b2f2f9e <|
  consChunk 288 0x80000000000000000a076dae8000000000000000100eec02800000000000000016555836 <|
  consChunk 288 0x8000000000000000005cadd2800000000000000006c8b2468000000000000000037ff95c <|
  consChunk 288 0x800000000000000002b86b1e8000000000000000003fd925800000000000000005412dc3 <|
  consChunk 288 0x800000000000000002a7be7f8000000000000000008102d0800000000000000001cdc804 <|
  consChunk 288 0x8000000000000000003db40a800000000000000001c6d6888000000000000000002045ae <|
  consChunk 288 0x80000000000000029dad6bd78000000000000000001ab6478000000000000000010ac8eb <|
  0x800000000000009c34b2791f80000000000007ea36ae1a318000000000000001a79c5c7c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1312` pass. -/
theorem node1312_first : firstCheck 1312 node1312 = true := by
  cega

/-- The fields `13` to `24` of the node `1312` pass. -/
theorem node1312_second : fieldsCheck 13 12 1312 node1312 = true := by
  cega

/-- The stored value of the node `1313`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1313 : ℕ :=
  consChunk 288 0x80000000000000048909c80a8000000000000018e43d61657fffffffffffffe9d43cdab2 <|
  consChunk 288 0x8000000000000003b1355f477ffffffffffffffaf5fa6ced7ffffffffffffff90e1552e9 <|
  consChunk 288 0x7ffffffffffffffddd0c54178000000000000001fe4f946b7ffffffffffffffd19fce19e <|
  consChunk 288 0x800000000000000104912a3c7ffffffffffffffeea2686d580000000000000020af7704b <|
  consChunk 288 0x7fffffffffffffff2b3c94047fffffffffffffff36586d5d8000000000000001022ba803 <|
  consChunk 288 0x7fffffffffffffffc055ebad8000000000000000ee2773ed7ffffffffffffffffefc6da4 <|
  consChunk 288 0x7fffffffffffffffe2315f3580000000000000008eea565c7fffffffffffffff85159084 <|
  consChunk 288 0x7fffffffffffffff96397c787fffffffffffffffe068c6177fffffffffffffff68e30375 <|
  consChunk 288 0x8000000000000000955524518000000000000000895d8f1d7ffffffffffffffffba37a82 <|
  consChunk 288 0x80000000000000004f9106a6800000000000000063b8082f800000000000000086c065b2 <|
  consChunk 288 0x8000000000000000058bf5918000000000000000304fb5008000000000000000415ddf56 <|
  consChunk 288 0x8000000000000000114f978280000000000000001b4d3c9e8000000000000000250a0dc8 <|
  consChunk 288 0x80000000000000000067cba880000000000000000c098711800000000000000006518950 <|
  consChunk 288 0x80000000000000000400b644800000000000000000fa4eec8000000000000000091ebfde <|
  consChunk 288 0x800000000000000004798ec28000000000000000008f33f8800000000000000003e4bfad <|
  consChunk 288 0x800000000000000000d058bf8000000000000000026b4907800000000000000000afb566 <|
  consChunk 288 0x80000000000000029311332c8000000000000000007e758f800000000000000001408bc9 <|
  0x800000000000009c234eb6aa80000000000007d986dd94f48000000000000001a79dde94

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1313` pass. -/
theorem node1313_first : firstCheck 1313 node1313 = true := by
  cega

/-- The fields `13` to `24` of the node `1313` pass. -/
theorem node1313_second : fieldsCheck 13 12 1313 node1313 = true := by
  cega

/-- The stored value of the node `1314`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1314 : ℕ :=
  consChunk 288 0x800000000000000477d37384800000000000001880985f6a7fffffffffffffea2cf51959 <|
  consChunk 288 0x8000000000000003a32bd4077ffffffffffffffb096af5dd7ffffffffffffff9292a958a <|
  consChunk 288 0x7ffffffffffffffde4f0b6068000000000000001f686d2337ffffffffffffffd24e8fcb9 <|
  consChunk 288 0x800000000000000100c7e9877ffffffffffffffeee0029ec8000000000000002035e6e97 <|
  consChunk 288 0x7fffffffffffffff2e345ffe7fffffffffffffff398e21908000000000000000fe8de4f3 <|
  consChunk 288 0x7fffffffffffffffc10af6d68000000000000000ea9ac3537ffffffffffffffffed29112 <|
  consChunk 288 0x7fffffffffffffffe2d2d54780000000000000008ced85067fffffffffffffff870b9c79 <|
  consChunk 288 0x7fffffffffffffff97d41d437fffffffffffffffe11209167fffffffffffffff6b21095d <|
  consChunk 288 0x80000000000000009d900f7b80000000000000008e5802c77ffffffffffffffffb93236d <|
  consChunk 288 0x80000000000000005ba4b54080000000000000006f4c706a800000000000000091244f95 <|
  consChunk 288 0x80000000000000000704698580000000000000003b9a9fe180000000000000004e23cdc8 <|
  consChunk 288 0x8000000000000000179d04588000000000000000247ede1f8000000000000000301ac318 <|
  consChunk 288 0x8000000000000000004b2d20800000000000000010ce7df9800000000000000008de0f61 <|
  consChunk 288 0x8000000000000000049c117d800000000000000001f3e45480000000000000000c7ebcef <|
  consChunk 288 0x8000000000000000060833c6800000000000000000655c238000000000000000062eef64 <|
  consChunk 288 0x800000000000000001978eee80000000000000000283169f800000000000000001778095 <|
  consChunk 288 0x800000000000000288a30c7a8000000000000000010588d88000000000000000011114d9 <|
  0x80000000000000aaa9fa503e80000000000007c8f18f7b108000000000000001a7a2886d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1314` pass. -/
theorem node1314_first : firstCheck 1314 node1314 = true := by
  cega

/-- The fields `13` to `24` of the node `1314` pass. -/
theorem node1314_second : fieldsCheck 13 12 1314 node1314 = true := by
  cega

/-- The stored value of the node `1315`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1315 : ℕ :=
  consChunk 288 0x800000000000000466372e9d80000000000000181df0cad77fffffffffffffea84d56198 <|
  consChunk 288 0x800000000000000394d368817ffffffffffffffb1d1afebe7ffffffffffffff94468bec1 <|
  consChunk 288 0x7ffffffffffffffded27e7a18000000000000001eeb41d497ffffffffffffffd3021bd4d <|
  consChunk 288 0x8000000000000000fcdaeef77ffffffffffffffef21cdb168000000000000001fb7fdfbd <|
  consChunk 288 0x7fffffffffffffff315c3e367fffffffffffffff3cb2da1a8000000000000000fab903da <|
  consChunk 288 0x7fffffffffffffffc1ead2e08000000000000000e6fc2bf57ffffffffffffffffec592c3 <|
  consChunk 288 0x7fffffffffffffffe358b12a80000000000000008acfdce47fffffffffffffff88f677d7 <|
  consChunk 288 0x7fffffffffffffff997202ad7fffffffffffffffe19f845b7fffffffffffffff6d6be56d <|
  consChunk 288 0x80000000000000007e1c508e80000000000000006f9ca3207ffffffffffffffffb9792e5 <|
  consChunk 288 0x8000000000000000505401d680000000000000005e7ec1f0800000000000000076bca344 <|
  consChunk 288 0x800000000000000006a0ee7c800000000000000037bb7f03800000000000000046dc5bc0 <|
  consChunk 288 0x800000000000000017b862a080000000000000002407e86480000000000000002e5f1021 <|
  consChunk 288 0x8000000000000000001e35a580000000000000001125dfa18000000000000000090a682d <|
  consChunk 288 0x800000000000000004089a7e8000000000000000025f56b280000000000000000c9634a4 <|
  consChunk 288 0x800000000000000006095f6d800000000000000000259e16800000000000000006c9091a <|
  consChunk 288 0x800000000000000001ef77fe800000000000000001f95cf2800000000000000001d36e03 <|
  consChunk 288 0x80000000000000027e621cd780000000000000000140e0a0800000000000000000a299ed <|
  0x80000000000000b8a03f6a9a80000000000007b8839a7d3d8000000000000001a7a7927a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1315` pass. -/
theorem node1315_first : firstCheck 1315 node1315 = true := by
  cega

/-- The fields `13` to `24` of the node `1315` pass. -/
theorem node1315_second : fieldsCheck 13 12 1315 node1315 = true := by
  cega

/-- The stored value of the node `1316`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1316 : ℕ :=
  consChunk 288 0x8000000000000004541ea3c38000000000000017bc27f90e7fffffffffffffeadbf87e91 <|
  consChunk 288 0x8000000000000003861a5dae7ffffffffffffffb311dc2317ffffffffffffff95fe56c9b <|
  consChunk 288 0x7ffffffffffffffdf5c0130e8000000000000001e6d165ae7ffffffffffffffd3bb6e2fc <|
  consChunk 288 0x8000000000000000f8c4105c7ffffffffffffffef6868fa98000000000000001f34eca8c <|
  consChunk 288 0x7fffffffffffffff34bb82477fffffffffffffff3fc696f28000000000000000f6a42b07 <|
  consChunk 288 0x7fffffffffffffffc2fae4b88000000000000000e3476f7d7ffffffffffffffffed8719c <|
  consChunk 288 0x7fffffffffffffffe3c0518f8000000000000000888c3fc07fffffffffffffff8ad614dd <|
  consChunk 288 0x7fffffffffffffff9b14aab37fffffffffffffffe20e7d8e7fffffffffffffff6fc67d37 <|
  consChunk 288 0x800000000000000050355f79800000000000000045dc48c37ffffffffffffffffbb31845 <|
  consChunk 288 0x80000000000000003689fd6080000000000000003eb1332c80000000000000004cac7d65 <|
  consChunk 288 0x800000000000000004af2d068000000000000000279d99128000000000000000313258c1 <|
  consChunk 288 0x80000000000000001175a7e380000000000000001a2c36be80000000000000002122270a <|
  consChunk 288 0x80000000000000000005923680000000000000000cb91b10800000000000000006abae79 <|
  consChunk 288 0x800000000000000002bae3bb800000000000000001e3d03180000000000000000946c0b8 <|
  consChunk 288 0x80000000000000000475e67f80000000000000000003dc3b80000000000000000530a170 <|
  consChunk 288 0x8000000000000000018f1eef8000000000000000013ca6e180000000000000000177b7e2 <|
  consChunk 288 0x8000000000000002744d8de4800000000000000000ff9ca18000000000000000004e51d5 <|
  0x80000000000000a1bcfa632780000000000007a854ddb8828000000000000001a7a7baa7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1316` pass. -/
theorem node1316_first : firstCheck 1316 node1316 = true := by
  cega

/-- The fields `13` to `24` of the node `1316` pass. -/
theorem node1316_second : fieldsCheck 13 12 1316 node1316 = true := by
  cega

/-- The stored value of the node `1317`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1317 : ℕ :=
  consChunk 288 0x8000000000000004419f5e7d80000000000000175b4c20f67fffffffffffffeb324f4a24 <|
  consChunk 288 0x80000000000000037711b1197ffffffffffffffb4561b5fe7ffffffffffffff97b8eb594 <|
  consChunk 288 0x7ffffffffffffffdfeaa65758000000000000001dee389527ffffffffffffffd47995209 <|
  consChunk 288 0x8000000000000000f48a03427ffffffffffffffefb3281658000000000000001ead7bb66 <|
  consChunk 288 0x7fffffffffffffff384a65567fffffffffffffff42ca131c8000000000000000f25822a1 <|
  consChunk 288 0x7fffffffffffffffc43532308000000000000000df8096687fffffffffffffffff07437a <|
  consChunk 288 0x7fffffffffffffffe40d30ec80000000000000008627de927fffffffffffffff8cab091d <|
  consChunk 288 0x7fffffffffffffff9cbaff377fffffffffffffffe2625ef77fffffffffffffff722e186b <|
  consChunk 288 0x800000000000000038e939d6800000000000000032ca9d3c7ffffffffffffffffbe2f308 <|
  consChunk 288 0x80000000000000002304ca228000000000000000298b4023800000000000000034e7005b <|
  consChunk 288 0x800000000000000002c3d5648000000000000000182a526d80000000000000001e91c7da <|
  consChunk 288 0x800000000000000009dd77f680000000000000000edfe3238000000000000000131d04df <|
  consChunk 288 0x800000000000000000154cbc800000000000000007176b4a800000000000000003ac179c <|
  consChunk 288 0x800000000000000001bfcda0800000000000000000e5c0e48000000000000000053a2bc3 <|
  consChunk 288 0x8000000000000000029123128000000000000000001b6908800000000000000002afe9b1 <|
  consChunk 288 0x800000000000000000c458be800000000000000000e52fdf800000000000000000af1f02 <|
  consChunk 288 0x80000000000000026a648da480000000000000000077103380000000000000000057de89 <|
  0x800000000000009d560f326580000000000007985fca29fa8000000000000001a7a3fd0d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1317` pass. -/
theorem node1317_first : firstCheck 1317 node1317 = true := by
  cega

/-- The fields `13` to `24` of the node `1317` pass. -/
theorem node1317_second : fieldsCheck 13 12 1317 node1317 = true := by
  cega

/-- The stored value of the node `1318`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1318 : ℕ :=
  consChunk 288 0x80000000000000042ef5484b8000000000000016fb9303297fffffffffffffeb87a5ffaf <|
  consChunk 288 0x800000000000000367e8c2037ffffffffffffffb59b523127ffffffffffffff9972fff15 <|
  consChunk 288 0x7ffffffffffffffe07bec47c8000000000000001d6f900e97ffffffffffffffd539eec0d <|
  consChunk 288 0x8000000000000000f03eaf407fffffffffffffff0003d76b8000000000000001e23d994f <|
  consChunk 288 0x7fffffffffffffff3bf3f2d07fffffffffffffff45bea7c48000000000000000eded2555 <|
  consChunk 288 0x7fffffffffffffffc589d4ee8000000000000000dbb2e61d7fffffffffffffffff4823a0 <|
  consChunk 288 0x7fffffffffffffffe44813d6800000000000000083b0efdc7fffffffffffffff8e767379 <|
  consChunk 288 0x7fffffffffffffff9e61a1637fffffffffffffffe2a3e9567fffffffffffffff749b13b7 <|
  consChunk 288 0x80000000000000004adfd3cc800000000000000045a361ac7ffffffffffffffffc1ffb5f <|
  consChunk 288 0x8000000000000000256bd99a8000000000000000300bb9098000000000000000427eb1ec <|
  consChunk 288 0x8000000000000000026f6d87800000000000000015c313b880000000000000001df1e9d7 <|
  consChunk 288 0x80000000000000000710c34180000000000000000b4793fd80000000000000000fb19b73 <|
  consChunk 288 0x800000000000000000407b7e800000000000000004cd89988000000000000000027a1a1b <|
  consChunk 288 0x800000000000000001e1326a800000000000000000346340800000000000000003b586b9 <|
  consChunk 288 0x800000000000000001e11c1a80000000000000000058d15e8000000000000000014f5b76 <|
  consChunk 288 0x80000000000000000033f0b880000000000000000138ca178000000000000000001d7615 <|
  consChunk 288 0x800000000000000260a64e6680000000000000000016e4a9800000000000000000b656ce <|
  0x800000000000009e997eb75480000000000007888fbd98108000000000000001a7a0aead

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1318` pass. -/
theorem node1318_first : firstCheck 1318 node1318 = true := by
  cega

/-- The fields `13` to `24` of the node `1318` pass. -/
theorem node1318_second : fieldsCheck 13 12 1318 node1318 = true := by
  cega

/-- The stored value of the node `1319`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1319 : ℕ :=
  consChunk 288 0x80000000000000041c74f50f80000000000000169d4c26f97fffffffffffffebdbb158ce <|
  consChunk 288 0x800000000000000358e27a3d7ffffffffffffffb6dd19b6c7ffffffffffffff9b27e3b83 <|
  consChunk 288 0x7ffffffffffffffe10c4e9068000000000000001cf267fe07ffffffffffffffd5f8c2d23 <|
  consChunk 288 0x8000000000000000ebfb1cb77fffffffffffffff04d22ad08000000000000001d9b1b4be <|
  consChunk 288 0x7fffffffffffffff3f9ac5617fffffffffffffff48a60d6b8000000000000000e985642c <|
  consChunk 288 0x7fffffffffffffffc6e28bdc8000000000000000d7ee4b967fffffffffffffffff8d67d4 <|
  consChunk 288 0x7fffffffffffffffe47d16418000000000000000813b78c87fffffffffffffff9039c4bd <|
  consChunk 288 0x7fffffffffffffffa003b1f37fffffffffffffffe2df41fc7fffffffffffffff7702a063 <|
  consChunk 288 0x80000000000000007718505f80000000000000006eb5c0227ffffffffffffffffc603b6e <|
  consChunk 288 0x80000000000000003b8412ff80000000000000004ca0f66680000000000000006a0aff0b <|
  consChunk 288 0x800000000000000003f5a0a0800000000000000022241f1980000000000000002f986ed6 <|
  consChunk 288 0x80000000000000000b450e8a8000000000000000123bc958800000000000000019965339 <|
  consChunk 288 0x80000000000000000063d3ef800000000000000007ac79028000000000000000040a7edf <|
  consChunk 288 0x80000000000000000300c9d08000000000000000005fca87800000000000000005ec2075 <|
  consChunk 288 0x800000000000000002ef9f5a80000000000000000089d12d8000000000000000022b3fc1 <|
  consChunk 288 0x80000000000000000052a3b0800000000000000001f1cb98800000000000000000393f17 <|
  consChunk 288 0x80000000000000025712069d8000000000000000002d78848000000000000000011bb940 <|
  0x800000000000009f88700bfe8000000000000778de4dfc518000000000000001a79f2358

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1319` pass. -/
theorem node1319_first : firstCheck 1319 node1319 = true := by
  cega

/-- The fields `13` to `24` of the node `1319` pass. -/
theorem node1319_second : fieldsCheck 13 12 1319 node1319 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
