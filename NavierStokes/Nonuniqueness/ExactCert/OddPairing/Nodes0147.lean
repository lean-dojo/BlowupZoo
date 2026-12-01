/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0135
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1176` to `1183` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1176` to `1183`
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

* `node1176` to `node1183`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1176_first`, `_second` to `node1183_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1176`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1176 : ℕ :=
  consChunk 288 0x8000000000000039c5f52c3280000000000001189affe2f97ffffffffffffef3d5d1c467 <|
  consChunk 288 0x8000000000000026da8e67027fffffffffffffc1879b15ec7fffffffffffffb3df6f428a <|
  consChunk 288 0x7fffffffffffffe9fd90a5618000000000000012b555a3f87fffffffffffffd9a05eef7a <|
  consChunk 288 0x800000000000000c718adabf7ffffffffffffff7af47a219800000000000001b39a8d6e6 <|
  consChunk 288 0x7ffffffffffffffb50d52aae7ffffffffffffff653c6f109800000000000000fc615050a <|
  consChunk 288 0x7ffffffffffffffa74b62813800000000000000d569f7ff67fffffffffffffff7b05580d <|
  consChunk 288 0x8000000000000000a7b4aa61800000000000000262a148957ffffffffffffff9b065aa40 <|
  consChunk 288 0x7ffffffffffffffdafee09467ffffffffffffffe30e7c1fb7ffffffffffffff64fd2d4f8 <|
  consChunk 288 0x8000000000001cdde352f739800000000000313b54d2fc1d80000000000000015df551b3 <|
  consChunk 288 0x8000000000000766827657f280000000000008857db5d9a38000000000000befb33d897d <|
  consChunk 288 0x800000000000093d834434cf8000000000000a8702d9158680000000000006d9ef956c62 <|
  consChunk 288 0x80000000000007b250a6090080000000000005c6fbfad2218000000000000350d90f8ec1 <|
  consChunk 288 0x800000000000001b80f0b19f80000000000008cd231609bc800000000000006d61d65228 <|
  consChunk 288 0x80000000000002e4e864e0038000000000000024050567618000000000000b895465a4f1 <|
  consChunk 288 0x80000000000008abf81feff7800000000000004db35d06e1800000000000045cc7b7e1ce <|
  consChunk 288 0x80000000000000154483597e800000000000044463b0f04080000000000001e357089035 <|
  consChunk 288 0x800000000000001de3a3194f80000000000001c5b706a085800000000000035c9447a96b <|
  0x80000000000002b545f58b0e8000000000001c3bb8c52ecf80000000000000002fded912

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1176` pass. -/
theorem node1176_first : firstCheck 1176 node1176 = true := by
  cega

/-- The fields `13` to `24` of the node `1176` pass. -/
theorem node1176_second : fieldsCheck 13 12 1176 node1176 = true := by
  cega

/-- The stored value of the node `1177`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1177 : ℕ :=
  consChunk 288 0x800000000000003868c7013f800000000000011331a348e37ffffffffffffef9baf85ecc <|
  consChunk 288 0x800000000000002635d6c1d27fffffffffffffc2f20f794f7fffffffffffffb54189a094 <|
  consChunk 288 0x7fffffffffffffea54cd63ee80000000000000127589c9f67fffffffffffffda9141aa4a <|
  consChunk 288 0x800000000000000c2753ead47ffffffffffffff7b2149223800000000000001a8c3a0731 <|
  consChunk 288 0x7ffffffffffffffb3f2f36737ffffffffffffff68b5c9ffa800000000000000f53642cdb <|
  consChunk 288 0x7ffffffffffffffaa57044a5800000000000000cfb9670647fffffffffffffff8284c16d <|
  consChunk 288 0x800000000000000095851b8b800000000000000276a24d847ffffffffffffff9d6644624 <|
  consChunk 288 0x7ffffffffffffffda870bf4d7ffffffffffffffe3dd8b0fd7ffffffffffffff69883f561 <|
  consChunk 288 0x8000000000001ab03ab7e5c98000000000002d58973eb61680000000000000014c16a127 <|
  consChunk 288 0x80000000000006d82c03a38c80000000000007e6ff9cd5178000000000000b05f7f64244 <|
  consChunk 288 0x800000000000089f2a0805b380000000000009c57186e42c800000000000065cb879d874 <|
  consChunk 288 0x80000000000007247d23f8c7800000000000055aeb7afa7d8000000000000313c82eed69 <|
  consChunk 288 0x8000000000000019689a0f6b80000000000008334dd2c491800000000000005fd56da69c <|
  consChunk 288 0x80000000000002b1d247e7f58000000000000020174eaa558000000000000ac247484bf2 <|
  consChunk 288 0x800000000000081a735a023e8000000000000048c7d9d62e800000000000041136376dbc <|
  consChunk 288 0x800000000000001336e1f03780000000000003fc680a2a8980000000000001c45147f0aa <|
  consChunk 288 0x800000000000001d472afca080000000000001a8037e3f0e80000000000003246947acd0 <|
  0x800000000000029c8465cb838000000000001bdbc657cc0480000000000000002f54c97f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1177` pass. -/
theorem node1177_first : firstCheck 1177 node1177 = true := by
  cega

/-- The fields `13` to `24` of the node `1177` pass. -/
theorem node1177_second : fieldsCheck 13 12 1177 node1177 = true := by
  cega

/-- The stored value of the node `1178`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1178 : ℕ :=
  consChunk 288 0x800000000000003715669b85800000000000010de765efef7ffffffffffffeff7a29be26 <|
  consChunk 288 0x800000000000002594ddde6c7fffffffffffffc452cadd3b7fffffffffffffb69b93b80e <|
  consChunk 288 0x7fffffffffffffeaaa0a647f8000000000000012373517d87fffffffffffffdb7b6775fd <|
  consChunk 288 0x800000000000000bdf58881e7ffffffffffffff7b522d0c78000000000000019e3cd88a6 <|
  consChunk 288 0x7ffffffffffffffb2e2a83047ffffffffffffff6c19b8fbc800000000000000ee407feb3 <|
  consChunk 288 0x7ffffffffffffffad4a9712e800000000000000ca30d63647fffffffffffffff89aae4ee <|
  consChunk 288 0x800000000000000083e3109e80000000000000028a177ed57ffffffffffffff9fb8a2d2b <|
  consChunk 288 0x7ffffffffffffffda14248da7ffffffffffffffe4a9e8ff27ffffffffffffff6df3bccd1 <|
  consChunk 288 0x80000000000018a267cab5fc80000000000029b04812e6f180000000000000013a918191 <|
  consChunk 288 0x8000000000000651647dd83c80000000000007514dd301c38000000000000a2913660d3b <|
  consChunk 288 0x8000000000000807e003dca9800000000000090d5b98df2d80000000000005e64682315d <|
  consChunk 288 0x800000000000069e25f8601180000000000004f44966c7ff80000000000002da2a6c4ad8 <|
  consChunk 288 0x80000000000000176e61ebf780000000000007a0862e8af380000000000000539a0d1399 <|
  consChunk 288 0x80000000000002810b4167fd800000000000001c7b15cd3c8000000000000a046452ce7c <|
  consChunk 288 0x800000000000078f575940b18000000000000044107c907c80000000000003c92785d333 <|
  consChunk 288 0x800000000000001152b9b6d080000000000003b78ccfd4b880000000000001a673037c2f <|
  consChunk 288 0x800000000000001cae502a77800000000000018bb7fa0e3580000000000002eeaf8ac5c9 <|
  0x800000000000028497e781938000000000001b7d77795e4380000000000000002eccb8f0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1178` pass. -/
theorem node1178_first : firstCheck 1178 node1178 = true := by
  cega

/-- The fields `13` to `24` of the node `1178` pass. -/
theorem node1178_second : fieldsCheck 13 12 1178 node1178 = true := by
  cega

/-- The stored value of the node `1179`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1179 : ℕ :=
  consChunk 288 0x8000000000000035cabf409a8000000000000108ba8939e87fffffffffffff05151fc42e <|
  consChunk 288 0x8000000000000024f6d44bab7fffffffffffffc5aabef03a7fffffffffffffb7ee90f2b6 <|
  consChunk 288 0x7fffffffffffffeafdedf85b8000000000000011fa0fb8617fffffffffffffdc5f8de3c8 <|
  consChunk 288 0x800000000000000b994f39e77ffffffffffffff7b8e590d680000000000000193fcb80a0 <|
  consChunk 288 0x7ffffffffffffffb1e19c8567ffffffffffffff6f686be86800000000000000e779986c4 <|
  consChunk 288 0x7ffffffffffffffb02a1f676800000000000000c4cd07f4e7fffffffffffffff90994593 <|
  consChunk 288 0x800000000000000072b0d28380000000000000029cca412e7ffffffffffffffa1fd87141 <|
  consChunk 288 0x7ffffffffffffffd9a70a0727ffffffffffffffe5718a2c97ffffffffffffff7241f6e9e <|
  consChunk 288 0x80000000000016b18c0eb22c800000000000264202d79f9c8000000000000001297df81a <|
  consChunk 288 0x80000000000005d28c5e86d680000000000006c34cc4a33980000000000009597a9ba955 <|
  consChunk 288 0x80000000000007774fb2f4b4800000000000085f1e1212f68000000000000575cc3db751 <|
  consChunk 288 0x800000000000061eba5e25f78000000000000493592b436180000000000002a38ba77538 <|
  consChunk 288 0x8000000000000015910d69718000000000000714ec5fb7a28000000000000048a7372529 <|
  consChunk 288 0x80000000000002529efe740c8000000000000019307763f6800000000000094f2d7eaa32 <|
  consChunk 288 0x800000000000070a53747940800000000000003f8b66e7f480000000000003849fc23b05 <|
  consChunk 288 0x800000000000000f9434f4698000000000000375d033e3fd8000000000000189c56fdd7e <|
  consChunk 288 0x800000000000001c18fa89af8000000000000170bee4904f80000000000002bb50801653 <|
  0x800000000000026c48f324a08000000000001b1fb9b4fff380000000000000002e469e38

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1179` pass. -/
theorem node1179_first : firstCheck 1179 node1179 = true := by
  cega

/-- The fields `13` to `24` of the node `1179` pass. -/
theorem node1179_second : fieldsCheck 13 12 1179 node1179 = true := by
  cega

/-- The stored value of the node `1180`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1180 : ℕ :=
  consChunk 288 0x800000000000003487ce22898000000000000103a95ea4467fffffffffffff0a8d7bd7d9 <|
  consChunk 288 0x80000000000000245af62dba7fffffffffffffc6facf002b7fffffffffffffb93b785ed5 <|
  consChunk 288 0x7fffffffffffffeb5113e0dc8000000000000011bdd3ce697fffffffffffffdd3e66f25b <|
  consChunk 288 0x800000000000000b54f388c67ffffffffffffff7bdc8ffaf80000000000000189fa4db01 <|
  consChunk 288 0x7ffffffffffffffb0f4b924f7ffffffffffffff72a2129a9800000000000000e0db8537b <|
  consChunk 288 0x7ffffffffffffffb2f955389800000000000000bf8af8de07fffffffffffffff976e893b <|
  consChunk 288 0x800000000000000061d3a6ad8000000000000002ae85fdb87ffffffffffffffa434ff78c <|
  consChunk 288 0x7ffffffffffffffd9409cce37ffffffffffffffe632866cc7ffffffffffffff76750fff1 <|
  consChunk 288 0x80000000000014db6ea382a5800000000000230cd82f2ae3800000000000000118f2db14 <|
  consChunk 288 0x800000000000055bcac30956800000000000063c1f3b746580000000000008975379d932 <|
  consChunk 288 0x80000000000006ed353ddbbc80000000000007badff31c72800000000000050aa2992a64 <|
  consChunk 288 0x80000000000005a5c0aceadf800000000000043839e2b7c4800000000000026f891a73a1 <|
  consChunk 288 0x8000000000000013cf5cdcb280000000000006908a3431f8800000000000003eee8d4fb7 <|
  consChunk 288 0x800000000000022691e8c4a8800000000000001635c74e1580000000000008a23a30a5c7 <|
  consChunk 288 0x800000000000068b24f3d3b9800000000000003b3702079980000000000003439c08bbe8 <|
  consChunk 288 0x800000000000000df76c711580000000000003372c3a68b2800000000000016e4f7c8816 <|
  consChunk 288 0x800000000000001b8712b4fc80000000000001570566840f800000000000028a39af07be <|
  0x8000000000000254932668368000000000001ac3955d02d180000000000000002dc2705b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1180` pass. -/
theorem node1180_first : firstCheck 1180 node1180 = true := by
  cega

/-- The fields `13` to `24` of the node `1180` pass. -/
theorem node1180_second : fieldsCheck 13 12 1180 node1180 = true := by
  cega

/-- The stored value of the node `1181`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1181 : ℕ :=
  consChunk 288 0x80000000000000334bcf3bf580000000000000feb275b6e97fffffffffffff0fe49c8ab4 <|
  consChunk 288 0x8000000000000023c0aebb307fffffffffffffc843aa51e97fffffffffffffba830c45b3 <|
  consChunk 288 0x7fffffffffffffeba3efa6e680000000000000118248c4267fffffffffffffde18798b26 <|
  consChunk 288 0x800000000000000b1212dd6e7ffffffffffffff7c41cd67c800000000000001802ed42b2 <|
  consChunk 288 0x7ffffffffffffffb01fabdd97ffffffffffffff75c6e9bba800000000000000da61c7709 <|
  consChunk 288 0x7ffffffffffffffb5baea075800000000000000ba6867b307fffffffffffffff9e3f7eb8 <|
  consChunk 288 0x8000000000000000513a12418000000000000002bf2298e67ffffffffffffffa65f229e1 <|
  consChunk 288 0x7ffffffffffffffd8e1962c47ffffffffffffffe6eb7d55c7ffffffffffffff7a8e9d29a <|
  consChunk 288 0x800000000000131eb831be60800000000000200f2a8f0d4280000000000000010900c065 <|
  consChunk 288 0x80000000000004ed061e067880000000000005bb4a6db94d80000000000007e26ac1d2f3 <|
  consChunk 288 0x80000000000006696410783b800000000000072086c319aa80000000000004a4653e2b02 <|
  consChunk 288 0x8000000000000532e5b6bf3b80000000000003e2de536104800000000000023de39b3922 <|
  consChunk 288 0x800000000000001228315cb380000000000006134b0d27cd80000000000000365bcbd1a7 <|
  consChunk 288 0x80000000000001fcdf2c91f680000000000000138764e32e80000000000007fd43187fed <|
  consChunk 288 0x80000000000006119dfc01028000000000000037121fa7c480000000000003060eb8dab4 <|
  consChunk 288 0x800000000000000c78f0132080000000000002fb9543ff8a80000000000001541453c289 <|
  consChunk 288 0x800000000000001af881f525800000000000013e7d03d21c800000000000025b5db1c864 <|
  0x800000000000023d6f430e498000000000001a68d9df66eb80000000000000002d40268d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1181` pass. -/
theorem node1181_first : firstCheck 1181 node1181 = true := by
  cega

/-- The fields `13` to `24` of the node `1181` pass. -/
theorem node1181_second : fieldsCheck 13 12 1181 node1181 = true := by
  cega

/-- The stored value of the node `1182`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1182 : ℕ :=
  consChunk 288 0x8000000000000032165c76d880000000000000f9d4bd6fe07fffffffffffff151b80d289 <|
  consChunk 288 0x800000000000002327b15b6a7fffffffffffffc985b1c44d7fffffffffffffbbc5bd39ec <|
  consChunk 288 0x7fffffffffffffebf6b7d56e8000000000000011474b926f7fffffffffffffdeee0b6042 <|
  consChunk 288 0x800000000000000ad09559c17ffffffffffffff7cc053de48000000000000017696d7ae6 <|
  consChunk 288 0x7ffffffffffffffaf64369307ffffffffffffff78d7441b1800000000000000d40a3387d <|
  consChunk 288 0x7ffffffffffffffb87007da9800000000000000b564332637fffffffffffffffa5125e84 <|
  consChunk 288 0x800000000000000040e018f98000000000000002ce8c07f37ffffffffffffffa87c1791e <|
  consChunk 288 0x7ffffffffffffffd88a69c087ffffffffffffffe79bdbeda7ffffffffffffff7e8f65e66 <|
  consChunk 288 0x800000000000117aef07e9638000000000001d46ab13b8068000000000000000f9ae5e67 <|
  consChunk 288 0x8000000000000485e9f323398000000000000540bdb6681b800000000000073a37492c5e <|
  consChunk 288 0x80000000000005ebc71ad155800000000000068fbb1a2db68000000000000442fda7d5d0 <|
  consChunk 288 0x80000000000004c6034e306d800000000000039310b2cb97800000000000020e89cdc1f7 <|
  consChunk 288 0x80000000000000109a9107c6800000000000059cfc3d18fd800000000000002ed6b6b3ea <|
  consChunk 288 0x80000000000001d578bb4eaa800000000000001120571bda80000000000007602632a5e9 <|
  consChunk 288 0x800000000000059da79d901180000000000000331be7ff9b80000000000002cbdf1f9b4f <|
  consChunk 288 0x800000000000000b166f01be80000000000002c2f9c85045800000000000013b13089b02 <|
  consChunk 288 0x800000000000001a6d323b6780000000000001271c687803800000000000022eb3d7fc8c <|
  0x8000000000000226c68bc7568000000000001a0f0ac67dce80000000000000002cbfb833

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1182` pass. -/
theorem node1182_first : firstCheck 1182 node1182 = true := by
  cega

/-- The fields `13` to `24` of the node `1182` pass. -/
theorem node1182_second : fieldsCheck 13 12 1182 node1182 = true := by
  cega

/-- The stored value of the node `1183`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1183 : ℕ :=
  consChunk 288 0x8000000000000030e778946080000000000000f50f922c8b7fffffffffffff1a32bef148 <|
  consChunk 288 0x800000000000002290032b537fffffffffffffcac0ee48d87fffffffffffffbd039ea87d <|
  consChunk 288 0x7fffffffffffffec495e67ff80000000000000110cd2467b7fffffffffffffdfbf18d3de <|
  consChunk 288 0x800000000000000a9080cf727ffffffffffffff7d57523c78000000000000016d32a3ad5 <|
  consChunk 288 0x7ffffffffffffffaec1ea1467ffffffffffffff7bd38e93f800000000000000cdd53c7b7 <|
  consChunk 288 0x7ffffffffffffffbb182407b800000000000000b07e79b2d7fffffffffffffffabdd44fc <|
  consChunk 288 0x800000000000000030d093708000000000000002dcc571387ffffffffffffffaa8c1957c <|
  consChunk 288 0x7ffffffffffffffd83b36b387ffffffffffffffe843f56ef7ffffffffffffff82774f1e7 <|
  consChunk 288 0x8000000000000ff036dd61f58000000000001ab07122007b8000000000000000eaf721ec <|
  consChunk 288 0x8000000000000425f1e02edd80000000000004ccba05547f800000000000069de3c4b0ff <|
  consChunk 288 0x80000000000005745b687b068000000000000607f5cd235580000000000003e696ad8d44 <|
  consChunk 288 0x800000000000045f1aab24d480000000000003487c4e02e380000000000001e1942007c3 <|
  consChunk 288 0x800000000000000f2597f7aa800000000000052d52e09c618000000000000028453d6b28 <|
  consChunk 288 0x80000000000001b048d559a5800000000000000efb0ffc2980000000000006cae13ac893 <|
  consChunk 288 0x800000000000052f3e42244f800000000000002f53adf1798000000000000294eb4e7b79 <|
  consChunk 288 0x8000000000000009cf020bfa800000000000028d43249c1380000000000001234710ef40 <|
  consChunk 288 0x8000000000000019e50e1c048000000000000110df096fd1800000000000020436b1c9f9 <|
  0x8000000000000211bfd4f1fd80000000000019b7289b71a480000000000000002c411ce1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1183` pass. -/
theorem node1183_first : firstCheck 1183 node1183 = true := by
  cega

/-- The fields `13` to `24` of the node `1183` pass. -/
theorem node1183_second : fieldsCheck 13 12 1183 node1183 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
