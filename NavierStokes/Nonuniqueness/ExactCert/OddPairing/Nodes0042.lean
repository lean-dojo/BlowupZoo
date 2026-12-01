/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0030
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `336` to `343` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `336` to `343`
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

* `node0336` to `node0343`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0336_first`, `_second` to `node0343_first`, `_second`: the two tests of a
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

/-- The stored value of the node `336`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0336 : ℕ :=
  consChunk 288 0x8000000000000002ca6440c48000000000000016d0063e877fffffffffffffdeeb4db04c <|
  consChunk 288 0x7ffffffffffffffb611356738000000000000009455e7fab8000000000000007ab04243f <|
  consChunk 288 0x7ffffffffffffffae46f1cae800000000000000139eb971c7ffffffffffffffeb61a63f9 <|
  consChunk 288 0x7fffffffffffffff569474c07ffffffffffffffe7edb20758000000000000004552fb1eb <|
  consChunk 288 0x800000000000000348f61abb7fffffffffffffff5de5927a7ffffffffffffffe5c3b539b <|
  consChunk 288 0x8000000000000000e665ca067ffffffffffffffcc089e4f77fffffffffffffff5621f504 <|
  consChunk 288 0x7fffffffffffffffeaa8cee580000000000000001e7b433880000000000000017b655e4f <|
  consChunk 288 0x7ffffffffffffffceb9f6ddd80000000000000000740a6f97ffffffffffffffd2fa9d70f <|
  consChunk 288 0x8000000001c55e2f6af6a13a80000000044c014323f09e7c800000000000000004c36fc5 <|
  consChunk 288 0x80000000008ebf95bb8315e980000000009a36412d5ad3ab80000000000e641e90e9a738 <|
  consChunk 288 0x80000000000464f84a66553680000000001cb68060a08102800000000013ed7d0fe3ca02 <|
  consChunk 288 0x800000000003fe4061c6dc7680000000001caa20e373b986800000000049e6e089817f93 <|
  consChunk 288 0x800000000014f54357d318b1800000000020dc63f4f1e8e980000000000473b031a76d66 <|
  consChunk 288 0x8000000000092ef277d5eb1e800000000019e837e1093819800000000011403e1e2b8d46 <|
  consChunk 288 0x800000000003d1afddafb3c180000000000befe011a616128000000000020f339e285d74 <|
  consChunk 288 0x80000000000eb45d5816296780000000000a90027d9a0cd980000000001aef34b5e20004 <|
  consChunk 288 0x800000000000000027f5ada1800000000002ecb028f281dd80000000000b85633498c6c7 <|
  0x8000000000006ff3b1bde6a68000000000006fe724332059800000000000000002fa0db0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `336` pass. -/
theorem node0336_first : firstCheck 336 node0336 = true := by
  cega

/-- The fields `13` to `24` of the node `336` pass. -/
theorem node0336_second : fieldsCheck 13 12 336 node0336 = true := by
  cega

/-- The stored value of the node `337`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0337 : ℕ :=
  consChunk 288 0x8000000000000002a7a7903c800000000000001643744efe7fffffffffffffdfa9e025aa <|
  consChunk 288 0x7ffffffffffffffb91a8fce98000000000000009024fad6a8000000000000007818f9518 <|
  consChunk 288 0x7ffffffffffffffb0399aecd800000000000000138cf9e2e7ffffffffffffffeaf0e641f <|
  consChunk 288 0x7fffffffffffffff4fd333537ffffffffffffffe9620a99080000000000000042d11f171 <|
  consChunk 288 0x8000000000000003377bff4e7fffffffffffffff7662dfc07ffffffffffffffe626d2eda <|
  consChunk 288 0x8000000000000000d57a9ebb7ffffffffffffffcd7c89a137fffffffffffffff4447c16b <|
  consChunk 288 0x7fffffffffffffffd92f89ba800000000000000030dd7b738000000000000001644b39ca <|
  consChunk 288 0x7ffffffffffffffd064b57b37ffffffffffffffff8c212b17ffffffffffffffd2d9f6a46 <|
  consChunk 288 0x8000000001c242456bc51f9980000000044d2314b459fd8980000000000000000b57e406 <|
  consChunk 288 0x80000000008d94d60035c16f80000000009c3a8eb9d672d380000000000e97b0e015e090 <|
  consChunk 288 0x8000000000048f259fe43c8d80000000001e14623b11ec14800000000012c5720573c5de <|
  consChunk 288 0x8000000000043e87f1363fcb80000000001b517e6e99475c80000000004a0cb5bd489283 <|
  consChunk 288 0x800000000014dce4216d93a08000000000219a6eb1549e39800000000004cdfd950207bb <|
  consChunk 288 0x800000000008e80f84348ead80000000001932d6c952d3ae800000000010ff703329ae3d <|
  consChunk 288 0x80000000000453c79dfb068c80000000000bf559f79bd9648000000000020aadffa3839c <|
  consChunk 288 0x80000000000e296092eed89580000000000ae6a40d8f98ad80000000001b33320ad249bf <|
  consChunk 288 0x80000000000000002829c93e800000000002c150d2a7687180000000000b0a9949699369 <|
  0x8000000000007030597ffcb48000000000007020e10038f9800000000000000002fc38e9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `337` pass. -/
theorem node0337_first : firstCheck 337 node0337 = true := by
  cega

/-- The fields `13` to `24` of the node `337` pass. -/
theorem node0337_second : fieldsCheck 13 12 337 node0337 = true := by
  cega

/-- The stored value of the node `338`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0338 : ℕ :=
  consChunk 288 0x8000000000000002858592328000000000000015b541b3f07fffffffffffffe06bb6c280 <|
  consChunk 288 0x7ffffffffffffffbc03ea1fe8000000000000008bf89d27c80000000000000075729b260 <|
  consChunk 288 0x7ffffffffffffffb2497c98b800000000000000136c4f4417ffffffffffffffeaaa29fca <|
  consChunk 288 0x7fffffffffffffff4a235cc17ffffffffffffffeac3e43fb800000000000000404f4dfd7 <|
  consChunk 288 0x8000000000000003259a31bf7fffffffffffffff8f023ec07ffffffffffffffe69d77c60 <|
  consChunk 288 0x8000000000000000c5f530ae7ffffffffffffffceede86ef7fffffffffffffff330136d2 <|
  consChunk 288 0x7fffffffffffffffc71ab0e8800000000000000041395c4c80000000000000014cf90c99 <|
  consChunk 288 0x7ffffffffffffffd2166b4257fffffffffffffffea53cef47ffffffffffffffd2d4d72ca <|
  consChunk 288 0x8000000001bf21ea961bb2ef80000000044e3c697e7ee82980000000000000001115100f <|
  consChunk 288 0x80000000008c610c3b60857580000000009e3c5acd42145f80000000000ed838b1b654c3 <|
  consChunk 288 0x800000000004b921a2c539fc80000000001f779df012d15b800000000011a9498795cb8a <|
  consChunk 288 0x8000000000048c2ef7918030800000000019fae6788bb2e080000000004a20bcea1b3611 <|
  consChunk 288 0x800000000014c3f76c659f1d8000000000224e2dc8c31e8d8000000000052c08bb59f328 <|
  consChunk 288 0x800000000008a0cc9fc5207c8000000000187c95319b6812800000000010b64a090f493c <|
  consChunk 288 0x800000000004de8372af5e7180000000000bfb8a23f1f3a6800000000002149479f69a1e <|
  consChunk 288 0x80000000000d98d497a5d31280000000000b36529a9e4d7d80000000001b6c7d23e19adf <|
  consChunk 288 0x8000000000000000285f57048000000000029f4291ee68c080000000000a8c33ace45128 <|
  0x800000000000706c8b536ef6800000000000705a20800539800000000000000002fe5c85

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `338` pass. -/
theorem node0338_first : firstCheck 338 node0338 = true := by
  cega

/-- The fields `13` to `24` of the node `338` pass. -/
theorem node0338_second : fieldsCheck 13 12 338 node0338 = true := by
  cega

/-- The stored value of the node `339`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0339 : ℕ :=
  consChunk 288 0x8000000000000002644b6332800000000000001525bd1ba67fffffffffffffe1308b4407 <|
  consChunk 288 0x7ffffffffffffffbecf7ec3d80000000000000087ce1e68380000000000000072b9729ee <|
  consChunk 288 0x7ffffffffffffffb4737803e800000000000000133dad5017ffffffffffffffea8b0d669 <|
  consChunk 288 0x7fffffffffffffff459465b37ffffffffffffffec11247bb8000000000000003dd0ada77 <|
  consChunk 288 0x8000000000000003135478367fffffffffffffffa7bcc36b7ffffffffffffffe72832ae4 <|
  consChunk 288 0x8000000000000000b7daa8767ffffffffffffffd05c912147fffffffffffffff2256a0ed <|
  consChunk 288 0x7fffffffffffffffb479bd1080000000000000004f98ea398000000000000001356faba0 <|
  consChunk 288 0x7ffffffffffffffd3cd075ab7fffffffffffffffdc0ef42b7ffffffffffffffd2e9a26f5 <|
  consChunk 288 0x8000000001bc007aff0edb3c80000000044f527aaaf4b034800000000000000015e80adc <|
  consChunk 288 0x80000000008b228527479c708000000000a0390cce61649d80000000000f24f130409261 <|
  consChunk 288 0x800000000004e2f439990f46800000000020e089d64edfe080000000001098e275841526 <|
  consChunk 288 0x800000000004e6e702c6f7b0800000000018a7c8719548b680000000004a241cf8820e2f <|
  consChunk 288 0x800000000014aa7a6cce223d800000000022f67b8cabcca18000000000058d608da1f343 <|
  consChunk 288 0x800000000008596c66d4ce09800000000017c5bfcff4852080000000001064fb7baf42e8 <|
  consChunk 288 0x80000000000570f0e57d280580000000000c02677ee1e02d8000000000022d112b56b7d4 <|
  consChunk 288 0x80000000000d039d3ca06fa780000000000b7eba423ab43780000000001b9aef060ee872 <|
  consChunk 288 0x8000000000000000289660d680000000000286fd230a4cfa80000000000a0b1647f95f76 <|
  0x80000000000070a8b76806d7800000000000709352d90d1180000000000000000300786c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `339` pass. -/
theorem node0339_first : firstCheck 339 node0339 = true := by
  cega

/-- The fields `13` to `24` of the node `339` pass. -/
theorem node0339_second : fieldsCheck 13 12 339 node0339 = true := by
  cega

/-- The stored value of the node `340`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0340 : ℕ :=
  consChunk 288 0x80000000000000024477bc9180000000000000149569be707fffffffffffffe1f7e4fb0f <|
  consChunk 288 0x7ffffffffffffffc1819ee8480000000000000083a07cfaa8000000000000006fe727c8b <|
  consChunk 288 0x7ffffffffffffffb6b2db32b8000000000000001302a56ee7ffffffffffffffea8f6740b <|
  consChunk 288 0x7fffffffffffffff423f01417ffffffffffffffed46b8a4d8000000000000003b59afa6f <|
  consChunk 288 0x800000000000000300a33e5b7fffffffffffffffc088da4d7ffffffffffffffe7c85aab4 <|
  consChunk 288 0x8000000000000000ab2849127ffffffffffffffd1c8e3f8c7fffffffffffffff124d8e0e <|
  consChunk 288 0x7fffffffffffffffa15ea3a680000000000000005c0fc57d80000000000000011dace039 <|
  consChunk 288 0x7ffffffffffffffd5862eedd7fffffffffffffffce0f001e7ffffffffffffffd3164190a <|
  consChunk 288 0x8000000001b8e11c8d8157db8000000004506a5155776e70800000000000000019bcd90e <|
  consChunk 288 0x800000000089d79da9f4b4588000000000a22e0019288a8f80000000000f7ce8afa9f3c0 <|
  consChunk 288 0x8000000000050ca6132827d58000000000224f8be8a8643d80000000000f9433a1bf489f <|
  consChunk 288 0x8000000000054e4836ba1f3e800000000017597fe703598480000000004a1800e74e5863 <|
  consChunk 288 0x800000000014906b1462fc2c8000000000239237be6dcbff800000000005f18eee135233 <|
  consChunk 288 0x8000000000081233917290828000000000170ea4d416cd338000000000100bc522b0dda2 <|
  consChunk 288 0x8000000000060a19e11d545780000000000c09e87c6176098000000000025444c00ae4fa <|
  consChunk 288 0x80000000000c6aa4a51b8dff80000000000bbf9843367e1d80000000001bbe6b6562fac4 <|
  consChunk 288 0x800000000000000028cef0c580000000000278e5de3c354a800000000009882585219f2f <|
  0x80000000000070e546734dc080000000000070cce0b78edc800000000000000003028c84

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `340` pass. -/
theorem node0340_first : firstCheck 340 node0340 = true := by
  cega

/-- The fields `13` to `24` of the node `340` pass. -/
theorem node0340_second : fieldsCheck 13 12 340 node0340 = true := by
  cega

/-- The stored value of the node `341`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0341 : ℕ :=
  consChunk 288 0x800000000000000226a113e2800000000000001404e40e607fffffffffffffe2c1330631 <|
  consChunk 288 0x7ffffffffffffffc41f9a6948000000000000007f699e2808000000000000006cf421a9f <|
  consChunk 288 0x7ffffffffffffffb90232dce80000000000000012bd14bd47ffffffffffffffeab23498b <|
  consChunk 288 0x7fffffffffffffff403fe3807ffffffffffffffee611f84c80000000000000038ef60397 <|
  consChunk 288 0x8000000000000002ed79c88b7fffffffffffffffd95b8dae7ffffffffffffffe87f9d3e5 <|
  consChunk 288 0x80000000000000009fd73e7a7ffffffffffffffd333854997fffffffffffffff02ea4fd2 <|
  consChunk 288 0x7fffffffffffffff8ddcbf61800000000000000066b6d5dc800000000000000105acec54 <|
  consChunk 288 0x7ffffffffffffffd73f66c407fffffffffffffffc0707d1f7ffffffffffffffd3585bedb <|
  consChunk 288 0x8000000001b5c6121901c06880000000045187aabd0580b680000000000000001c7f8a32 <|
  consChunk 288 0x8000000000887f2b0d6996f88000000000a4190bd2c6a84180000000000fdf34b7793fdc <|
  consChunk 288 0x800000000005363a43fb3fd5800000000023c4e47910033380000000000e9b5c08e1c577 <|
  consChunk 288 0x800000000005c1dbfbadbb4a80000000001611361169f721800000000049fd5379e0edb9 <|
  consChunk 288 0x80000000001475c8416b5db98000000000242066c97f2528800000000006581f2db0d43d <|
  consChunk 288 0x800000000007cb6a669adf44800000000016579cac4fbe9980000000000fab05705564ec <|
  consChunk 288 0x800000000006a8ff4ff3283f80000000000c120344e3577f8000000000028a44e223665e <|
  consChunk 288 0x80000000000bced571b6fab280000000000bf8b6398f846b80000000001bd6d9eb980f89 <|
  consChunk 288 0x800000000000000029091112800000000002754e585477bf800000000009044298c916fa <|
  0x800000000000712283661e008000000000007107150308b38000000000000000030498b4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `341` pass. -/
theorem node0341_first : firstCheck 341 node0341 = true := by
  cega

/-- The fields `13` to `24` of the node `341` pass. -/
theorem node0341_second : fieldsCheck 13 12 341 node0341 = true := by
  cega

/-- The stored value of the node `342`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0342 : ℕ :=
  consChunk 288 0x80000000000000020b568099800000000000001374c0dc557fffffffffffffe38bebdd66 <|
  consChunk 288 0x7ffffffffffffffc6ae700be8000000000000007b23c474980000000000000069d92f358 <|
  consChunk 288 0x7ffffffffffffffbb5c456df800000000000000126ec20257ffffffffffffffeaeeb2cad <|
  consChunk 288 0x7fffffffffffffff3fb1826b7ffffffffffffffef5d0d832800000000000000369692d5d <|
  consChunk 288 0x8000000000000002d9cd9b8e7ffffffffffffffff22a16537ffffffffffffffe94f76e12 <|
  consChunk 288 0x800000000000000095e123a57ffffffffffffffd49d09a807ffffffffffffffef431bc97 <|
  consChunk 288 0x7fffffffffffffff7a078f8d80000000000000006fa71f078000000000000000ed6c6772 <|
  consChunk 288 0x7ffffffffffffffd8f6454167fffffffffffffffb34f745f7ffffffffffffffd3ad9ae18 <|
  consChunk 288 0x8000000001b2b043484e5809800000000452ac2705fd5d0f80000000000000001e1d80b9 <|
  consChunk 288 0x80000000008718c7f8a3f6bb8000000000a5f8f0a41094128000000000104b276281520a <|
  consChunk 288 0x8000000000055fa91b0f21d8800000000025407fc311189780000000000daea75a824d7b <|
  consChunk 288 0x800000000006412a6f4ceae0800000000014cfd062626fbd800000000049d48c009199e3 <|
  consChunk 288 0x8000000000145a91d41e425f800000000024a04b68139db7800000000006c0a45108322f <|
  consChunk 288 0x800000000007855cb3c73b93800000000015a11016fc495080000000000f4340da4e533b <|
  consChunk 288 0x8000000000074c9372e67d9a80000000000c1aaddc160ae0800000000002cf18544d6401 <|
  consChunk 288 0x80000000000b3116e51a297980000000000c29e61ee2147480000000001be42132f1969e <|
  consChunk 288 0x80000000000000002944cc288000000000027c7430c27afe8000000000088048aa6319e8 <|
  0x80000000000071608f851ef8800000000000714210f6ae2e800000000000000003069ce2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `342` pass. -/
theorem node0342_first : firstCheck 342 node0342 = true := by
  cega

/-- The fields `13` to `24` of the node `342` pass. -/
theorem node0342_second : fieldsCheck 13 12 342 node0342 = true := by
  cega

/-- The stored value of the node `343`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0343 : ℕ :=
  consChunk 288 0x8000000000000001f30222068000000000000012e56e0e5b7fffffffffffffe457ab5b9b <|
  consChunk 288 0x7ffffffffffffffc9318e94b80000000000000076caf367880000000000000066911b86b <|
  consChunk 288 0x7ffffffffffffffbdbd01017800000000000000121900bc07ffffffffffffffeb416b1ed <|
  consChunk 288 0x7fffffffffffffff40a62d847fffffffffffffff038080ec800000000000000345319dcc <|
  consChunk 288 0x8000000000000002c59d7dfd80000000000000000aeb608b7ffffffffffffffea38b2db2 <|
  consChunk 288 0x80000000000000008d4444e07ffffffffffffffd605a64067ffffffffffffffee62ad09d <|
  consChunk 288 0x7fffffffffffffff65f190bc800000000000000076f4db4f8000000000000000d4ea0c2f <|
  consChunk 288 0x7ffffffffffffffdaa8a23187fffffffffffffffa6c5fc947ffffffffffffffd413ea59b <|
  consChunk 288 0x8000000001af9f130d9344d8800000000453d6f082336bbf80000000000000001e86a224 <|
  consChunk 288 0x800000000085a4f59c192e178000000000a7cd93dca86bed800000000010c0797330777b <|
  consChunk 288 0x80000000000588dd63cdfe2d800000000026c1d94acfbdd780000000000cce86b793ef91 <|
  consChunk 288 0x800000000006cbc7002e30be80000000001395ef181e4ffb8000000000499d977584d81d <|
  consChunk 288 0x8000000000143ec8a5f6900c8000000000251174da1b23bc8000000000072abd8a3c1940 <|
  consChunk 288 0x80000000000740584bf31779800000000014eb7a2d3cbc8580000000000ed52327e848ae <|
  consChunk 288 0x800000000007f3b5e6fb207380000000000c23de3f6cc74580000000000322b1e22586eb <|
  consChunk 288 0x80000000000a924b815f14dd80000000000c530012447b7e80000000001be624b1c0d8aa <|
  consChunk 288 0x800000000000000029822c9c8000000000028e81ce891658800000000007fd0b1e303f77 <|
  0x800000000000719f5048cd8a800000000000717dba016cf68000000000000000030898f5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `343` pass. -/
theorem node0343_first : firstCheck 343 node0343 = true := by
  cega

/-- The fields `13` to `24` of the node `343` pass. -/
theorem node0343_second : fieldsCheck 13 12 343 node0343 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
