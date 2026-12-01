/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `16` to `23` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `16` to `23`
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

* `node0016` to `node0023`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0016_first`, `_second` to `node0023_first`, `_second`: the two tests of a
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

/-- The stored value of the node `16`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0016 : ℕ :=
  consChunk 288 0x800000000000000106e8455380000000000000010cd883147fffffffffffffff0b2b6459 <|
  consChunk 288 0x8000000000000000e6e953267fffffffffffffff156d2d5c7fffffffffffffff0b02dd7e <|
  consChunk 288 0x7fffffffffffffff244d2f1980000000000000004ad350ae7fffffffffffffff2524b6bf <|
  consChunk 288 0x80000000000000008c6e454e7fffffffffffffff49e037658000000000000000d58c7a7a <|
  consChunk 288 0x7fffffffffffffff645e5bc58000000000000000a4a61e128000000000000000ad598df6 <|
  consChunk 288 0x7fffffffffffffff330fc8c780000000000000001a68a7ae7fffffffffffffff62e957b9 <|
  consChunk 288 0x8000000000000000bae2c62c8000000000000000970a90f4800000000000000059c94d3b <|
  consChunk 288 0x7fffffffffffffffc3ba7d708000000000000000b7a451567fffffffffffffffbca4d838 <|
  consChunk 288 0x80000000000c319ecc3b19d880000000000a1f50d3fd68807fffffffffffffff566945f6 <|
  consChunk 288 0x8000000000097537161880ca80000000000a4d09b2fdff8380000000000be7a101e424f2 <|
  consChunk 288 0x800000000000f5d1f0e027708000000000083e8d27f895da8000000000092ccf52c4945d <|
  consChunk 288 0x800000000005b6f44225603c800000000007d9d11b2e51338000000000085003557b93b0 <|
  consChunk 288 0x800000000004ae28d660afb58000000000052d16b346d97880000000000365284357fffb <|
  consChunk 288 0x8000000000001ee71fada611800000000004412d0d5e14248000000000042c1fabfbe4d6 <|
  consChunk 288 0x800000000003ee6779759ce88000000000016468683843bf8000000000073d5197f24138 <|
  consChunk 288 0x800000000005d0e33b38fffd800000000000c862ff8852aa80000000000605cab56ed0bc <|
  consChunk 288 0x8000000000000000005aa29f800000000004f590ce3150cf800000000000a0c8663bcc10 <|
  0x8000000000000763448e78bb800000000000077a56540d3e800000000000000000263ba9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `16` pass. -/
theorem node0016_first : firstCheck 16 node0016 = true := by
  cega

/-- The fields `13` to `24` of the node `16` pass. -/
theorem node0016_second : fieldsCheck 13 12 16 node0016 = true := by
  cega

/-- The stored value of the node `17`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0017 : ℕ :=
  consChunk 288 0x8000000000000001283ef21380000000000000012f0435f07ffffffffffffffeec03f29d <|
  consChunk 288 0x800000000000000103e18e2f7ffffffffffffffef7df5a7f7ffffffffffffffeec0909c6 <|
  consChunk 288 0x7fffffffffffffff090aec4b80000000000000005423b4887fffffffffffffff09d1eada <|
  consChunk 288 0x80000000000000009d9c9dac7fffffffffffffff33987a308000000000000000efdf0b35 <|
  consChunk 288 0x7fffffffffffffff51b171aa8000000000000000b92a207d8000000000000000c2514ffc <|
  consChunk 288 0x7fffffffffffffff1a796b8d80000000000000001d3609d77fffffffffffffff4fd8f28f <|
  consChunk 288 0x8000000000000000d132c1058000000000000000a8b4ecf8800000000000000064b49acc <|
  consChunk 288 0x7fffffffffffffffbd174e1b8000000000000000cd30071d7fffffffffffffffb51ed296 <|
  consChunk 288 0x80000000000db6fbcabe9b2480000000000b62dea19d7bd27fffffffffffffff42b8abd0 <|
  consChunk 288 0x80000000000a9eca1b2e948080000000000b931a360e5ace80000000000d622d2205b82b <|
  consChunk 288 0x800000000001135b7057a6978000000000093de6139aeb2380000000000a4b5d1c2de028 <|
  consChunk 288 0x800000000006615a5e42d6cd800000000008c7625de8c3e38000000000094e93abb2d569 <|
  consChunk 288 0x8000000000053ff273819ebc800000000005c404127e29d9800000000003ca9b7dc532c1 <|
  consChunk 288 0x8000000000002174c7706bcb800000000004be9055f1a29c800000000004a3d8aa096aff <|
  consChunk 288 0x8000000000045987d99afdf08000000000018da6418ea8e98000000000080d8851b3c2b3 <|
  consChunk 288 0x80000000000670869b00c0f1800000000000dbcc1013ee69800000000006b1587335761a <|
  consChunk 288 0x8000000000000000006632568000000000057aac30ae4afd800000000000affb2baf7837 <|
  0x80000000000007ba3efbbfe180000000000007d2c014791e800000000000000000289e27

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `17` pass. -/
theorem node0017_first : firstCheck 17 node0017 = true := by
  cega

/-- The fields `13` to `24` of the node `17` pass. -/
theorem node0017_second : fieldsCheck 13 12 17 node0017 = true := by
  cega

/-- The stored value of the node `18`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0018 : ℕ :=
  consChunk 288 0x80000000000000014b7314978000000000000001531e21137ffffffffffffffecb181ee6 <|
  consChunk 288 0x8000000000000001226626187ffffffffffffffed8b5928b7ffffffffffffffecb58d3ba <|
  consChunk 288 0x7ffffffffffffffeec66610280000000000000005deef4597ffffffffffffffeed116ff5 <|
  consChunk 288 0x8000000000000000af9b4de57fffffffffffffff1c430f8b80000000000000010b7cea96 <|
  consChunk 288 0x7fffffffffffffff3e39db968000000000000000cec0c6ae8000000000000000d8378dc6 <|
  consChunk 288 0x7fffffffffffffff00d7707a80000000000000002008d5ee7fffffffffffffff3bea7120 <|
  consChunk 288 0x8000000000000000e86f1e4f8000000000000000bb0145bf800000000000000070212d6a <|
  consChunk 288 0x7fffffffffffffffb652e3d58000000000000000e38709577fffffffffffffffad6bf4e2 <|
  consChunk 288 0x80000000000f511dac0a9f0180000000000cb7b8d97c255e7fffffffffffffff2e5bee55 <|
  consChunk 288 0x80000000000bd76e58c8052a80000000000cea1241afd95b80000000000ef0a72acf30fa <|
  consChunk 288 0x800000000001323e254c04ac80000000000a4940149bbba180000000000b77f70a053273 <|
  consChunk 288 0x800000000007122507c8853c800000000009bebb5b05e29980000000000a586771b24805 <|
  consChunk 288 0x800000000005d87dc22deeac8000000000065fc0e29d24aa80000000000433da88864522 <|
  consChunk 288 0x80000000000023f871e7ce0580000000000540120722a24f8000000000051ee89dbea7c1 <|
  consChunk 288 0x800000000004c6322814d152800000000001b846da56ce07800000000008e36544ede6ba <|
  consChunk 288 0x8000000000071287a713742f800000000000ef12c09b234d800000000007610aefb2d3ea <|
  consChunk 288 0x800000000000000000726dde80000000000600fbd2f1bb6b800000000000bef4d625c80f <|
  0x800000000000080772ff7a3f8000000000000821631591af8000000000000000002b006c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `18` pass. -/
theorem node0018_first : firstCheck 18 node0018 = true := by
  cega

/-- The fields `13` to `24` of the node `18` pass. -/
theorem node0018_second : fieldsCheck 13 12 18 node0018 = true := by
  cega

/-- The stored value of the node `19`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0019 : ℕ :=
  consChunk 288 0x800000000000000170832bf08000000000000001792586e37ffffffffffffffea8680e7d <|
  consChunk 288 0x800000000000000142721f5c7ffffffffffffffeb7f371b27ffffffffffffffea8f4bbc5 <|
  consChunk 288 0x7ffffffffffffffece67dc4780000000000000006832a6057ffffffffffffffecee999d3 <|
  consChunk 288 0x8000000000000000c26208b77fffffffffffffff03ea6c5c8000000000000001285bff08 <|
  consChunk 288 0x7fffffffffffffff2a0466448000000000000000e562c82e8000000000000000eeffbea9 <|
  consChunk 288 0x7ffffffffffffffee63b6e3c800000000000000022dbbcbc7fffffffffffffff27295a14 <|
  consChunk 288 0x8000000000000001008673028000000000000000cdde5ce780000000000000007c0857e8 <|
  consChunk 288 0x7fffffffffffffffaf7812738000000000000000fa9498fb7fffffffffffffffa5973c6d <|
  consChunk 288 0x80000000001103915e0a1ac380000000000e2128e2055cd67fffffffffffffff19682c36 <|
  consChunk 288 0x80000000000d20ddd707b62780000000000e543b70243dda800000000010963c0450c733 <|
  consChunk 288 0x800000000001529253dc926180000000000b6168931f967c80000000000cb3ebef384f9d <|
  consChunk 288 0x800000000007c93d6ae4f8f380000000000abff8e0f22ff980000000000b6df589d7cfdb <|
  consChunk 288 0x8000000000067776f30513d48000000000070003293bcccd800000000004a0bd69cceeea <|
  consChunk 288 0x80000000000026865735b34f800000000005c5362782ca918000000000059cfff99bf168 <|
  consChunk 288 0x80000000000533d3ec89c8f7800000000001e420bf43ddf0800000000009be02d6848764 <|
  consChunk 288 0x800000000007b5e1c6508f50800000000001021cf9f601c180000000000813fd60cd48ec <|
  consChunk 288 0x8000000000000000007f53f7800000000006878da890f353800000000000cd9a8bd3c4db <|
  0x80000000000008524b6961ae800000000000086db6135ac48000000000000000002d6275

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `19` pass. -/
theorem node0019_first : firstCheck 19 node0019 = true := by
  cega

/-- The fields `13` to `24` of the node `19` pass. -/
theorem node0019_second : fieldsCheck 13 12 19 node0019 = true := by
  cega

/-- The stored value of the node `20`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0020 : ℕ :=
  consChunk 288 0x8000000000000001976fb8e48000000000000001a11bd1c37ffffffffffffffe83f1c244 <|
  consChunk 288 0x80000000000000016401a2627ffffffffffffffe959b34ae7ffffffffffffffe84dd9eb1 <|
  consChunk 288 0x7ffffffffffffffeaf170a19800000000000000072eca8e37ffffffffffffffeaf5fe15b <|
  consChunk 288 0x8000000000000000d5e88d087ffffffffffffffeea98d1638000000000000001467295b1 <|
  consChunk 288 0x7fffffffffffffff151de7af8000000000000000fd086fe58000000000000001069d5f4d <|
  consChunk 288 0x7ffffffffffffffecab760a2800000000000000025a996ca7fffffffffffffff11a1916b <|
  consChunk 288 0x80000000000000011966bff58000000000000000e13aa97a800000000000000088630440 <|
  consChunk 288 0x7fffffffffffffffa891c85d8000000000000001124352c37fffffffffffffff9dabb93d <|
  consChunk 288 0x800000000012d041e694343b80000000000fa0fe29be975e7fffffffffffffff03f325e4 <|
  consChunk 288 0x80000000000e7bd39e287b4080000000000fd2ae2b6ae7bf800000000012548fe59f78ba <|
  consChunk 288 0x800000000001745a86aa2cef80000000000c86808adfab5e80000000000dffabaf6703bf <|
  consChunk 288 0x800000000008863cff3f5f2780000000000bcabfc33e739480000000000c8f1d33104f76 <|
  consChunk 288 0x8000000000071c8629fc5688800000000007a442b21cc1f180000000000510fbd9ad5beb <|
  consChunk 288 0x80000000000029209920d60d8000000000064d75ff21401d8000000000061d9eee29a120 <|
  consChunk 288 0x800000000005a1bf3f2f29d280000000000211083c93e71b80000000000a9c5d7036985d <|
  consChunk 288 0x80000000000859861b36f9f380000000000114c5e4eee00c800000000008c9408396d980 <|
  consChunk 288 0x8000000000000000008ce3538000000000070d6931e42203800000000000dbce2d2795f3 <|
  0x80000000000008caac83a6d080000000000008e7169675408000000000000000002fc442

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `20` pass. -/
theorem node0020_first : firstCheck 20 node0020 = true := by
  cega

/-- The fields `13` to `24` of the node `20` pass. -/
theorem node0020_second : fieldsCheck 13 12 20 node0020 = true := by
  cega

/-- The stored value of the node `21`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0021 : ℕ :=
  consChunk 288 0x8000000000000001c03a309e8000000000000001cb03830b7ffffffffffffffe5db21ac7 <|
  consChunk 288 0x80000000000000018711299f7ffffffffffffffe71ae97bf7ffffffffffffffe5f13a657 <|
  consChunk 288 0x7ffffffffffffffe8e7b9f4b80000000000000007e1ae43c7ffffffffffffffe8e799d77 <|
  consChunk 288 0x8000000000000000ea265bd17ffffffffffffffed058c1fc800000000000000165b6cc6c <|
  consChunk 288 0x7ffffffffffffffeff939171800000000000000115a99ccb80000000000000011f038e9f <|
  consChunk 288 0x7ffffffffffffffeae5de0998000000000000000286d36647ffffffffffffffefb5f7a89 <|
  consChunk 288 0x800000000000000132fd5af88000000000000000f50427a380000000000000009529b542 <|
  consChunk 288 0x7fffffffffffffffa1ab13b980000000000000012a7d1c377fffffffffffffff95b4a586 <|
  consChunk 288 0x800000000014b649442508a080000000001136763cf44f7c7ffffffffffffffeee1347f2 <|
  consChunk 288 0x80000000000fe773b022fe93800000000011648d3cab9b118000000000142aaff7a034ce <|
  consChunk 288 0x80000000000197792c3c1cdc80000000000db7a5ea47ef4680000000000f5a4cfc9ea2a3 <|
  consChunk 288 0x800000000009484f5ac9214180000000000cde0b3949669380000000000dbae100140a74 <|
  consChunk 288 0x800000000007c74ea913b9468000000000084ba41e14cd44800000000005842173aa0afc <|
  consChunk 288 0x8000000000002bb0434b9844800000000006d83e14d96e8f800000000006a00567499f05 <|
  consChunk 288 0x8000000000060f234536fd238000000000023ece32ac00d380000000000b7d4c43ee03a7 <|
  consChunk 288 0x800000000008fc5afc13c9ca80000000000126d946f35f688000000000097fd99bb9950c <|
  consChunk 288 0x8000000000000000009b1a9a800000000007918fa5e9a939800000000000e96be06c0ba0 <|
  0x800000000000095b52d6350080000000000009791c01bf658000000000000000003225d0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `21` pass. -/
theorem node0021_first : firstCheck 21 node0021 = true := by
  cega

/-- The fields `13` to `24` of the node `21` pass. -/
theorem node0021_second : fieldsCheck 13 12 21 node0021 = true := by
  cega

/-- The stored value of the node `22`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0022 : ℕ :=
  consChunk 288 0x8000000000000001eae37dd88000000000000001f6dea8fc7ffffffffffffffe35a653a1 <|
  consChunk 288 0x8000000000000001ab9c68907ffffffffffffffe4c3007387ffffffffffffffe379798dc <|
  consChunk 288 0x7ffffffffffffffe6c9e3782800000000000000089baf1c27ffffffffffffffe6c3cf604 <|
  consChunk 288 0x8000000000000000ff125b9a7ffffffffffffffeb53599bb8000000000000001861dd2ee <|
  consChunk 288 0x7ffffffffffffffee973596280000000000000012f3dcb3e8000000000000001382491db <|
  consChunk 288 0x7ffffffffffffffe9142677380000000000000002b2127677ffffffffffffffee4701c2e <|
  consChunk 288 0x80000000000000014d36d82a8000000000000001092819008000000000000000a254925b <|
  consChunk 288 0x7fffffffffffffff9acf34028000000000000001432b0fcd7fffffffffffffff8dbd8c68 <|
  consChunk 288 0x800000000016b2f0653224c6800000000012df2500304d747ffffffffffffffed7dfb620 <|
  consChunk 288 0x80000000001161e4a534853480000000001307bf3c9b1bb18000000000161602774500a2 <|
  consChunk 288 0x800000000001bbbd3b3666e580000000000ef35812c55d79800000000010c211e79ae505 <|
  consChunk 288 0x80000000000a0e5cad2d659280000000000df86eb2d766d580000000000eefbcf2d237af <|
  consChunk 288 0x800000000008776f7392452f800000000008f518bc0cd56a800000000005f99e001a39a2 <|
  consChunk 288 0x8000000000002e0f7614338a80000000000764f1c358b9e9800000000007234b53e97a71 <|
  consChunk 288 0x8000000000067b19b0c35f0d8000000000026d40d63bad9280000000000c5f8de07364a0 <|
  consChunk 288 0x8000000000099d40cee16d998000000000013819a0141f6080000000000a36c6148e164c <|
  consChunk 288 0x800000000000000000a9f86780000000000813000488db11800000000000f64cc9e8df3f <|
  0x80000000000009d80d903bd780000000000009f73419a2a680000000000000000034871d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `22` pass. -/
theorem node0022_first : firstCheck 22 node0022 = true := by
  cega

/-- The fields `13` to `24` of the node `22` pass. -/
theorem node0022_second : fieldsCheck 13 12 22 node0022 = true := by
  cega

/-- The stored value of the node `23`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0023 : ℕ :=
  consChunk 288 0x8000000000000002176a5d49800000000000000224ad2a0d7ffffffffffffffe0bcdaaf1 <|
  consChunk 288 0x8000000000000001d19d25cc7ffffffffffffffe2523e3337ffffffffffffffe0e6c4289 <|
  consChunk 288 0x7ffffffffffffffe498935db800000000000000095c9c61d7ffffffffffffffe48b1ddc1 <|
  consChunk 288 0x800000000000000114a27e417ffffffffffffffe993c1fe88000000000000001a79b2c97 <|
  consChunk 288 0x7ffffffffffffffed2cc6050800000000000000149bc26cd800000000000000151f15bfb <|
  consChunk 288 0x7ffffffffffffffe73798be480000000000000002dbf6ae47ffffffffffffffecce13c3d <|
  consChunk 288 0x800000000000000167fefc2480000000000000011d92c6238000000000000000afdb7d03 <|
  consChunk 288 0x7fffffffffffffff9409b2a280000000000000015c3570fd7fffffffffffffff85d27624 <|
  consChunk 288 0x800000000018c3ca4213b2fd80000000001498e1f522192d7ffffffffffffffec1704fe9 <|
  consChunk 288 0x800000000012e97b4234e5df800000000014ba62784daba5800000000018143535512c7f <|
  consChunk 288 0x800000000001e0f9484e5680800000000010383200585dd880000000001235638275e665 <|
  consChunk 288 0x80000000000ad754850c2bb480000000000f188b094bbee38000000000102c425b8cbc64 <|
  consChunk 288 0x8000000000092c84edcb31b38000000000099f961d9349f680000000000670e23c574672 <|
  consChunk 288 0x800000000000301c505562fd800000000007f2f12e53b812800000000007a68bad7d5668 <|
  consChunk 288 0x800000000006e4befe5a79d68000000000029c2dae68d08280000000000d41de0e7e1ded <|
  consChunk 288 0x80000000000a3b19bc81b592800000000001484c7ce4925880000000000aed0169313089 <|
  consChunk 288 0x800000000000000000b97b4e80000000000890bd5d495c91800000000001024d088b2c52 <|
  0x8000000000000a3ef4ed2f858000000000000a5f770b87a480000000000000000036e829

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `23` pass. -/
theorem node0023_first : firstCheck 23 node0023 = true := by
  cega

/-- The fields `13` to `24` of the node `23` pass. -/
theorem node0023_second : fieldsCheck 13 12 23 node0023 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
