/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0150
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1296` to `1303` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1296` to `1303`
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

* `node1296` to `node1303`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1296_first`, `_second` to `node1303_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1296`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1296 : ℕ :=
  consChunk 288 0x8000000000000005f0cd397b8000000000000020b782073a7fffffffffffffe2dc41d985 <|
  consChunk 288 0x8000000000000004d6377fed7ffffffffffffff96482a8be7ffffffffffffff6e31b9f55 <|
  consChunk 288 0x7ffffffffffffffd34cb518580000000000000029dac66327ffffffffffffffc3482988d <|
  consChunk 288 0x800000000000000154d9ba617ffffffffffffffe9594e26e8000000000000002ac2a2188 <|
  consChunk 288 0x7ffffffffffffffeea5c62bb7ffffffffffffffef6a1945c80000000000000015100c3d5 <|
  consChunk 288 0x7fffffffffffffffadee4a148000000000000001380d734a7fffffffffffffffffb0e988 <|
  consChunk 288 0x7fffffffffffffffd7e2fa478000000000000000ba77e7d57fffffffffffffff5e37ee41 <|
  consChunk 288 0x7fffffffffffffff753cc3947fffffffffffffffd588627c7fffffffffffffff3a0c2580 <|
  consChunk 288 0x80000000000000004fc3431e8000000000000000455856267ffffffffffffffffb0216a2 <|
  consChunk 288 0x80000000000000003618a3fe80000000000000003e4cf64b80000000000000004c21c666 <|
  consChunk 288 0x800000000000000004ad9b2c800000000000000027403bcf800000000000000030d7bc8a <|
  consChunk 288 0x80000000000000001158217c800000000000000019fbe13b800000000000000020f659cf <|
  consChunk 288 0x80000000000000000005561680000000000000000c9f20ed8000000000000000069f11c2 <|
  consChunk 288 0x800000000000000002b5dde2800000000000000001e06b17800000000000000009390855 <|
  consChunk 288 0x8000000000000000046f2d6080000000000000000003ac9f8000000000000000052757c7 <|
  consChunk 288 0x8000000000000000018baad48000000000000000013acee7800000000000000001756c7a <|
  consChunk 288 0x800000000000000362ef149a800000000000000000ff09428000000000000000004e443d <|
  0x800000000000008ab87c19cc800000000000090c212d42d08000000000000001a7a77af9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1296` pass. -/
theorem node1296_first : firstCheck 1296 node1296 = true := by
  cega

/-- The fields `13` to `24` of the node `1296` pass. -/
theorem node1296_second : fieldsCheck 13 12 1296 node1296 = true := by
  cega

/-- The stored value of the node `1297`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1297 : ℕ :=
  consChunk 288 0x8000000000000005d96e28668000000000000020316381c57fffffffffffffe353a14965 <|
  consChunk 288 0x8000000000000004c32952a17ffffffffffffff97ed5db367ffffffffffffff707bad9e2 <|
  consChunk 288 0x7ffffffffffffffd3f8d21ed80000000000000029325e6117ffffffffffffffc435d2ac5 <|
  consChunk 288 0x80000000000000014fb368d07ffffffffffffffe9add3ed58000000000000002a1ce0dec <|
  consChunk 288 0x7ffffffffffffffeee6e33f57ffffffffffffffefaf0c10f80000000000000014c09a016 <|
  consChunk 288 0x7fffffffffffffffaef1bf548000000000000001333cac3e7fffffffffffffffff806cc9 <|
  consChunk 288 0x7fffffffffffffffd8b4bbec8000000000000000b7bcd3bc7fffffffffffffff60da02bf <|
  consChunk 288 0x7fffffffffffffff776941fa7fffffffffffffffd663d5bd7fffffffffffffff3d17c279 <|
  consChunk 288 0x80000000000000003e223ffa800000000000000037a278c17ffffffffffffffffaf2d36c <|
  consChunk 288 0x800000000000000025928da280000000000000002cc7fc7c800000000000000039722dea <|
  consChunk 288 0x800000000000000002e37d3f8000000000000000199c87fb8000000000000000208ecf3a <|
  consChunk 288 0x80000000000000000a4174b980000000000000000f764866800000000000000013e74dc0 <|
  consChunk 288 0x80000000000000000019ce3c800000000000000007555320800000000000000003c7c268 <|
  consChunk 288 0x800000000000000001e01b8f800000000000000000e0ff5f8000000000000000056ebfd5 <|
  consChunk 288 0x800000000000000002aef9ce80000000000000000022483d800000000000000002b76871 <|
  consChunk 288 0x800000000000000000c153d4800000000000000000fbcec6800000000000000000aa3b69 <|
  consChunk 288 0x800000000000000354ed6e0080000000000000000074319280000000000000000067886b <|
  0x800000000000008ae9de7efb80000000000008f8b03f1af88000000000000001a7a3936a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1297` pass. -/
theorem node1297_first : firstCheck 1297 node1297 = true := by
  cega

/-- The fields `13` to `24` of the node `1297` pass. -/
theorem node1297_second : fieldsCheck 13 12 1297 node1297 = true := by
  cega

/-- The stored value of the node `1298`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1298 : ℕ :=
  consChunk 288 0x8000000000000005c2fdfa84800000000000001fae2741487fffffffffffffe3c86c583f <|
  consChunk 288 0x8000000000000004b0dab9327ffffffffffffff998428ef97ffffffffffffff72b3c6006 <|
  consChunk 288 0x7ffffffffffffffd49c6ae1b800000000000000288f0553c7ffffffffffffffc5196805c <|
  consChunk 288 0x80000000000000014acaf63b7ffffffffffffffe9fceeeb7800000000000000297eeddc6 <|
  consChunk 288 0x7ffffffffffffffef23fc9037ffffffffffffffeff2ec8c68000000000000001475f0857 <|
  consChunk 288 0x7fffffffffffffffafcdfb8980000000000000012e9ace547fffffffffffffffff3c28ed <|
  consChunk 288 0x7fffffffffffffffd9951da18000000000000000b52d9ec57fffffffffffffff637225db <|
  consChunk 288 0x7fffffffffffffff7983ebad7fffffffffffffffd74dffe57fffffffffffffff400474c6 <|
  consChunk 288 0x800000000000000053efa77580000000000000004e0795397ffffffffffffffffad48032 <|
  consChunk 288 0x80000000000000002a5fa9a5800000000000000035ff50d680000000000000004a9ae540 <|
  consChunk 288 0x800000000000000002afa318800000000000000018dde2a0800000000000000021f0b334 <|
  consChunk 288 0x80000000000000000809fb7380000000000000000cb6db2a8000000000000000117bd6dc <|
  consChunk 288 0x80000000000000000046c893800000000000000005754cda800000000000000002c82879 <|
  consChunk 288 0x8000000000000000021f3eda800000000000000000383b7280000000000000000437617f <|
  consChunk 288 0x8000000000000000022735ba8000000000000000006274518000000000000000017840a1 <|
  consChunk 288 0x8000000000000000003949648000000000000000015fb5ad8000000000000000001e7498 <|
  consChunk 288 0x8000000000000003472a4706800000000000000000178804800000000000000000ce1a64 <|
  0x800000000000008cc2ca118080000000000008e56c34b5068000000000000001a7a09c65

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1298` pass. -/
theorem node1298_first : firstCheck 1298 node1298 = true := by
  cega

/-- The fields `13` to `24` of the node `1298` pass. -/
theorem node1298_second : fieldsCheck 13 12 1298 node1298 = true := by
  cega

/-- The stored value of the node `1299`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1299 : ℕ :=
  consChunk 288 0x8000000000000005ad17c787800000000000001f2d5da6757fffffffffffffe43b0bb5af <|
  consChunk 288 0x80000000000000049efbd57f7ffffffffffffff9b11dcf597ffffffffffffff74dfc0b1c <|
  consChunk 288 0x7ffffffffffffffd53ba5eac80000000000000027ef24a827ffffffffffffffc5f755188 <|
  consChunk 288 0x80000000000000014602cd2a7ffffffffffffffea49946aa80000000000000028e524a19 <|
  consChunk 288 0x7ffffffffffffffef5f398817fffffffffffffff035a5521800000000000000142d8ece8 <|
  consChunk 288 0x7fffffffffffffffb09cbce080000000000000012a14c8fe7ffffffffffffffffef3d2d4 <|
  consChunk 288 0x7fffffffffffffffda764f818000000000000000b2b2d5467fffffffffffffff65ff10d0 <|
  consChunk 288 0x7fffffffffffffff7b92ab4f7fffffffffffffffd83908247fffffffffffffff42df2602 <|
  consChunk 288 0x80000000000000007fbd88fc80000000000000007693f37b7ffffffffffffffffab29221 <|
  consChunk 288 0x800000000000000040e34129800000000000000052b94f34800000000000000071f5ac89 <|
  consChunk 288 0x8000000000000000043e9d37800000000000000025e129a080000000000000003421e4bb <|
  consChunk 288 0x80000000000000000c97ab93800000000000000014194fca80000000000000001bc9b69e <|
  consChunk 288 0x8000000000000000006785c780000000000000000897452c80000000000000000477d278 <|
  consChunk 288 0x800000000000000003433ff8800000000000000000713d4a8000000000000000069cbac5 <|
  consChunk 288 0x8000000000000000034d47fe8000000000000000008fd7d8800000000000000002736c2b <|
  consChunk 288 0x800000000000000000642f0c80000000000000000216783c800000000000000000451205 <|
  consChunk 288 0x800000000000000339a46cee8000000000000000003513f78000000000000000012f0035 <|
  0x800000000000008d61a79ec980000000000008d24d4e91738000000000000001a79ff1ee

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1299` pass. -/
theorem node1299_first : firstCheck 1299 node1299 = true := by
  cega

/-- The fields `13` to `24` of the node `1299` pass. -/
theorem node1299_second : fieldsCheck 13 12 1299 node1299 = true := by
  cega

/-- The stored value of the node `1300`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1300 : ℕ :=
  consChunk 288 0x8000000000000005975175a2800000000000001eae9139be7fffffffffffffe4abeca874 <|
  consChunk 288 0x80000000000000048d38a7f97ffffffffffffff9c9c1120d7ffffffffffffff7705ab000 <|
  consChunk 288 0x7ffffffffffffffd5daddf2980000000000000027510f2b67ffffffffffffffc6d441734 <|
  consChunk 288 0x8000000000000001413bfa6b7ffffffffffffffea96decfc800000000000000284bae5af <|
  consChunk 288 0x7ffffffffffffffef9add1e47fffffffffffffff0772041880000000000000013e4d0c57 <|
  consChunk 288 0x7fffffffffffffffb17911ae800000000000000125968f077ffffffffffffffffeb7c8f8 <|
  consChunk 288 0x7fffffffffffffffdb49e74d8000000000000000b033c4ba7fffffffffffffff687f7501 <|
  consChunk 288 0x7fffffffffffffff7d9bcb7a7fffffffffffffffd9166f087fffffffffffffff45b56fc0 <|
  consChunk 288 0x80000000000000009ddf324b800000000000000090439e0b7ffffffffffffffffa990aa0 <|
  consChunk 288 0x800000000000000056d2e43a80000000000000006b93fde280000000000000008f77ac9e <|
  consChunk 288 0x80000000000000000649a5a58000000000000000361c6cfa8000000000000000485b4b24 <|
  consChunk 288 0x80000000000000001438194b80000000000000001f9b909280000000000000002a68135b <|
  consChunk 288 0x80000000000000000061544580000000000000000e3065b280000000000000000777500b <|
  consChunk 288 0x8000000000000000045e9cd28000000000000000015d5a9f80000000000000000aac8614 <|
  consChunk 288 0x80000000000000000532eb23800000000000000000857a65800000000000000004dc5823 <|
  consChunk 288 0x8000000000000000011f3f038000000000000000028b4556800000000000000000fe5873 <|
  consChunk 288 0x80000000000000032c5ab386800000000000000000b464f48000000000000000013b7c3d <|
  0x800000000000008d0fb7cb9480000000000008bf4ec48e6b8000000000000001a7a26c89

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1300` pass. -/
theorem node1300_first : firstCheck 1300 node1300 = true := by
  cega

/-- The fields `13` to `24` of the node `1300` pass. -/
theorem node1300_second : fieldsCheck 13 12 1300 node1300 = true := by
  cega

/-- The stored value of the node `1301`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1301 : ℕ :=
  consChunk 288 0x8000000000000005815230c2800000000000001e315d99ad7fffffffffffffe51b6ba620 <|
  consChunk 288 0x80000000000000047b4ad6687ffffffffffffff9e27763e77ffffffffffffff792a9e303 <|
  consChunk 288 0x7ffffffffffffffd67db494380000000000000026b35aa257ffffffffffffffc7b413dd2 <|
  consChunk 288 0x80000000000000013c5cc1a47ffffffffffffffeae763d1a80000000000000027af52ee7 <|
  consChunk 288 0x7ffffffffffffffefd8ca2697fffffffffffffff0b74c81d80000000000000013997fb4b <|
  consChunk 288 0x7fffffffffffffffb27986c48000000000000001210f53d07ffffffffffffffffe958b56 <|
  consChunk 288 0x7fffffffffffffffdc03ffd48000000000000000ad9bc3297fffffffffffffff6af2502a <|
  consChunk 288 0x7fffffffffffffff7fa4a5167fffffffffffffffd9da32c27fffffffffffffff4892ba5d <|
  consChunk 288 0x80000000000000009582cac8800000000000000085eec4667ffffffffffffffffa91e042 <|
  consChunk 288 0x80000000000000005a219e5e80000000000000006c1930bd80000000000000008ad46b4f <|
  consChunk 288 0x80000000000000000721ee6480000000000000003c37078180000000000000004df917be <|
  consChunk 288 0x800000000000000018a5b6cd800000000000000025c675018000000000000000314fa594 <|
  consChunk 288 0x800000000000000000394bf4800000000000000011a67b5f8000000000000000094f88bc <|
  consChunk 288 0x800000000000000004881cf58000000000000000023a8cec80000000000000000d0f9856 <|
  consChunk 288 0x80000000000000000648b9fa8000000000000000004bdad7800000000000000006b7deed <|
  consChunk 288 0x800000000000000001d0dd6a8000000000000000025dde48800000000000000001b2075b <|
  consChunk 288 0x80000000000000031f4bf4ff8000000000000000012cc4ec800000000000000000e926e3 <|
  0x80000000000000a35b2e112880000000000008ac75d398108000000000000001a7a702d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1301` pass. -/
theorem node1301_first : firstCheck 1301 node1301 = true := by
  cega

/-- The fields `13` to `24` of the node `1301` pass. -/
theorem node1301_second : fieldsCheck 13 12 1301 node1301 = true := by
  cega

/-- The stored value of the node `1302`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1302 : ℕ :=
  consChunk 288 0x80000000000000056ae4e328800000000000001db5827e827fffffffffffffe589c2c3b8 <|
  consChunk 288 0x800000000000000469084b187ffffffffffffff9fb6dea477ffffffffffffff7b51b424b <|
  consChunk 288 0x7ffffffffffffffd7264fca7800000000000000261529e347ffffffffffffffc89922209 <|
  consChunk 288 0x80000000000000013755fdc97ffffffffffffffeb3ca95ea800000000000000270e25564 <|
  consChunk 288 0x7fffffffffffffff01a1dde57fffffffffffffff0f62346c800000000000000134a496cd <|
  consChunk 288 0x7fffffffffffffffb3ab60ce80000000000000011c7507f07ffffffffffffffffe94dcf4 <|
  consChunk 288 0x7fffffffffffffffdc9dc34a8000000000000000aade87707fffffffffffffff6d572eb5 <|
  consChunk 288 0x7fffffffffffffff81b085aa7fffffffffffffffda7d5ff47fffffffffffffff4b7dddd1 <|
  consChunk 288 0x80000000000000006d10d69680000000000000005fa617257ffffffffffffffffaa2e0b5 <|
  consChunk 288 0x800000000000000047d18f318000000000000000538b13168000000000000000676fe8db <|
  consChunk 288 0x800000000000000006127825800000000000000032fe8ff9800000000000000040246753 <|
  consChunk 288 0x8000000000000000162e4588800000000000000021739d3e80000000000000002abb9460 <|
  consChunk 288 0x8000000000000000001018a5800000000000000010176e0380000000000000000877fef0 <|
  consChunk 288 0x8000000000000000039a47c080000000000000000252ccd080000000000000000bc8287f <|
  consChunk 288 0x800000000000000005a62bf180000000000000000011ed058000000000000000067cc6ee <|
  consChunk 288 0x800000000000000001e6bc86800000000000000001b191a5800000000000000001cc64b5 <|
  consChunk 288 0x8000000000000003127711cf8000000000000000013b3bfa8000000000000000007a71e9 <|
  0x80000000000000a36fbf2a218000000000000899d1e262cf8000000000000001a7aaae3c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1302` pass. -/
theorem node1302_first : firstCheck 1302 node1302 = true := by
  cega

/-- The fields `13` to `24` of the node `1302` pass. -/
theorem node1302_second : fieldsCheck 13 12 1302 node1302 = true := by
  cega

/-- The stored value of the node `1303`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1303 : ℕ :=
  consChunk 288 0x80000000000000055402c227800000000000001d3aeec6d07fffffffffffffe5f6ffbac4 <|
  consChunk 288 0x8000000000000004566b90797ffffffffffffffa14ab04d37ffffffffffffff7d7b6d49a <|
  consChunk 288 0x7ffffffffffffffd7d4eb8cd800000000000000257657ae57ffffffffffffffc983b9bcb <|
  consChunk 288 0x8000000000000001322628fe7ffffffffffffffeb96d6c048000000000000002667e6923 <|
  consChunk 288 0x7fffffffffffffff05ef64457fffffffffffffff133aa55580000000000000012f704b8b <|
  consChunk 288 0x7fffffffffffffffb50fe4aa800000000000000117c657707ffffffffffffffffeb62ae9 <|
  consChunk 288 0x7fffffffffffffffdd16d6738000000000000000a7faa5fc7fffffffffffffff6fae4e2e <|
  consChunk 288 0x7fffffffffffffff83c0099e7fffffffffffffffdaff836c7fffffffffffffff4e77c589 <|
  consChunk 288 0x80000000000000004518353680000000000000003c3fb0bb7ffffffffffffffffacc7ecc <|
  consChunk 288 0x80000000000000002e811fdd8000000000000000359e039a800000000000000041c04b31 <|
  consChunk 288 0x800000000000000003f5d83e800000000000000021b95275800000000000000029df5fd3 <|
  consChunk 288 0x80000000000000000ebf959d8000000000000000160e2c2c80000000000000001bee01fc <|
  consChunk 288 0x800000000000000000074c7380000000000000000ab9e66e8000000000000000059a5452 <|
  consChunk 288 0x800000000000000002535b0c8000000000000000019173e0800000000000000007d65b77 <|
  consChunk 288 0x800000000000000003c9990d80000000000000000006c60b80000000000000000457184d <|
  consChunk 288 0x8000000000000000014df2228000000000000000011108e3800000000000000001376bae <|
  consChunk 288 0x800000000000000305daf081800000000000000000d3bc77800000000000000000489df8 <|
  0x800000000000008db8899e7c800000000000088779f827498000000000000001a7a8d2cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1303` pass. -/
theorem node1303_first : firstCheck 1303 node1303 = true := by
  cega

/-- The fields `13` to `24` of the node `1303` pass. -/
theorem node1303_second : fieldsCheck 13 12 1303 node1303 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
