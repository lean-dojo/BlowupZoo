/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0486
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3984` to `3991` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3984` to `3991`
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

* `node3984` to `node3991`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3984_first`, `_second` to `node3991_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3984`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3984 : ℕ :=
  consChunk 288 0x7fffffffffffffa553091b107fffffffffffff9e72673046800000000000005ead609a4c <|
  consChunk 288 0x7fffffffffffffc77084eecf8000000000000040df5382b3800000000000004b9774908f <|
  consChunk 288 0x800000000000002763c3b3ec7ffffffffffffff0425ee2c1800000000000002dfa5ba555 <|
  consChunk 288 0x7ffffffffffffff1df0feb878000000000000017d45c40027fffffffffffffe028c29f83 <|
  consChunk 288 0x80000000000000104daa2842800000000000000537fd5d637fffffffffffffed4b59b751 <|
  consChunk 288 0x80000000000000084557a5ee7ffffffffffffff38f7a2d2f8000000000000001d1c094b8 <|
  consChunk 288 0x7fffffffffffffffd8b012e67ffffffffffffff5c7bf089080000000000000068d68bb3d <|
  consChunk 288 0x80000000000000070fbd2bf17fffffffffffffff835037fd80000000000000096cb646bb <|
  consChunk 288 0x800000006c284edbc980f46a8000000065dbae62fb34816a80000000000000002cb31b24 <|
  consChunk 288 0x800000002fd3865442a80ebc8000000040ec1ae5683cbf79800000005d6127d5957e0514 <|
  consChunk 288 0x8000000002d1c1769be8b73280000000180b04cba9678c1780000000245dfcfc24953991 <|
  consChunk 288 0x800000000679521f8c884d42800000000b8c69e3cba1afdc8000000011a84a6ed146046f <|
  consChunk 288 0x80000000004f1d86622d0c1b8000000003ff0a82e1f0e3f68000000002474cd2d9274bf8 <|
  consChunk 288 0x8000000001c34e38d99637ea80000000000aed6208771ac5800000000309779749a2f3d2 <|
  consChunk 288 0x80000000013369205e3f4e1780000000007caebc37ef89a18000000000caad872ae95030 <|
  consChunk 288 0x8000000000029e85901bab59800000000103e394ebcf3d7d8000000000018f5fab29233f <|
  consChunk 288 0x800000000000000001611d55800000000001bb895bde6fa6800000000092062802246787 <|
  0x800000000001a604286cf63e8000000000015bab04a62d458000000000000000004c4578

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3984` pass. -/
theorem node3984_first : firstCheck 3984 node3984 = true := by
  cega

/-- The fields `13` to `24` of the node `3984` pass. -/
theorem node3984_second : fieldsCheck 13 12 3984 node3984 = true := by
  cega

/-- The stored value of the node `3985`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3985 : ℕ :=
  consChunk 288 0x7fffffffffffffaa8fd23f5d7fffffffffffffa418e6fd3880000000000000592fa1434d <|
  consChunk 288 0x7fffffffffffffcaaa012996800000000000003d27da408180000000000000473deb2bde <|
  consChunk 288 0x80000000000000252bfb512e7ffffffffffffff1263a6849800000000000002b5f2cb644 <|
  consChunk 288 0x7ffffffffffffff2a6bd9cca8000000000000016816b9fb37fffffffffffffe1f06e7879 <|
  consChunk 288 0x800000000000000f6740985c8000000000000004e63822d67fffffffffffffee533adc66 <|
  consChunk 288 0x8000000000000007d56bf1667ffffffffffffff4438ee1cc8000000000000001bf20a400 <|
  consChunk 288 0x7fffffffffffffffd3cc19cd7ffffffffffffff6571e49288000000000000006289d9e71 <|
  consChunk 288 0x8000000000000006a7717c827fffffffffffffff841120d88000000000000008e3bf58d4 <|
  consChunk 288 0x80000000660c81b93eb294f980000000601719eb9ea288ea80000000000000002ece874e <|
  consChunk 288 0x800000002d2e88bdcc408ebb800000003d4d50ab9ac27482800000005822568f03a27e1d <|
  consChunk 288 0x8000000002aad77ac0057eb88000000016bd9e60939b222e80000000226015721ad4a713 <|
  consChunk 288 0x800000000622d40ee326812e800000000af067ad37231e8f8000000010b6864e207594ce <|
  consChunk 288 0x80000000004a233c8d03a1498000000003ca640f5629932880000000022934186528cba7 <|
  consChunk 288 0x8000000001aae811d9f8813a80000000000a865b030032788000000002e14407341e1a06 <|
  consChunk 288 0x800000000123900b3a15f0af8000000000751d776c65b85f8000000000c0dbd27df3289f <|
  consChunk 288 0x8000000000025aa67a3bf6b48000000000f5a37f9224399280000000000159ce62b53ebc <|
  consChunk 288 0x8000000000000000014c128e8000000000017e5b53d84be3800000000089bc6592577ffd <|
  0x8000000000019f592c60b8af80000000000150c4b0f6493680000000000000000049e6e6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3985` pass. -/
theorem node3985_first : firstCheck 3985 node3985 = true := by
  cega

/-- The fields `13` to `24` of the node `3985` pass. -/
theorem node3985_second : fieldsCheck 13 12 3985 node3985 = true := by
  cega

/-- The stored value of the node `3986`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3986 : ℕ :=
  consChunk 288 0x7fffffffffffffafac22ede27fffffffffffffa99be17bc48000000000000053d4a248f0 <|
  consChunk 288 0x7fffffffffffffcdd0ce63b28000000000000039867b43168000000000000042fed69b0a <|
  consChunk 288 0x800000000000002300330c0b7ffffffffffffff205275c658000000000000028d2a0c284 <|
  consChunk 288 0x7ffffffffffffff36aac01eb8000000000000015351a96717fffffffffffffe3aeddd4db <|
  consChunk 288 0x800000000000000e852dcc16800000000000000496fa3ffd7fffffffffffffef56359bdc <|
  consChunk 288 0x80000000000000076702e58a7ffffffffffffff4f3b86a908000000000000001abfcded8 <|
  consChunk 288 0x7fffffffffffffffcfd7362b7ffffffffffffff6e3e79cb28000000000000005c6b6b562 <|
  consChunk 288 0x800000000000000641a82e677fffffffffffffff8586e28380000000000000085dd3ef8d <|
  consChunk 288 0x8000000060128fc80b443e6e800000005a72f3059db7a8c680000000000000003057f339 <|
  consChunk 288 0x800000002a9682bf5c69f13f8000000039c131fd333e41278000000052ffbad0583868ac <|
  consChunk 288 0x8000000002848f3279a5473b800000001575cef98b89bfce80000000206b616acd8d7d4c <|
  consChunk 288 0x8000000005cd6d00088b104e800000000a568ccde2cfc1eb800000000fc8764353f1ab48 <|
  consChunk 288 0x800000000045543c479527b6800000000396540a0fb54ae980000000020b72d422263654 <|
  consChunk 288 0x800000000192eb61423ba85780000000000a1e70c19c802b8000000002b98a53affcc576 <|
  consChunk 288 0x800000000113e8e5cfb7551c80000000006dc58d795e6c258000000000b718188bc71c6c <|
  consChunk 288 0x8000000000021edb9f8e43db8000000000e7a82e634f27dd8000000000012bdcecab009f <|
  consChunk 288 0x800000000000000001379e8c80000000000148edc39b6039800000000081a2e1834d9e01 <|
  0x800000000001989542cacc5b80000000000145e3099039b4800000000000000000478809

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3986` pass. -/
theorem node3986_first : firstCheck 3986 node3986 = true := by
  cega

/-- The fields `13` to `24` of the node `3986` pass. -/
theorem node3986_second : fieldsCheck 13 12 3986 node3986 = true := by
  cega

/-- The stored value of the node `3987`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3987 : ℕ :=
  consChunk 288 0x7fffffffffffffb4a71c47e27fffffffffffffaefa70cb3f800000000000004e9d3e1c14 <|
  consChunk 288 0x7fffffffffffffd0e44810fe8000000000000035fbe8859a800000000000003edafad150 <|
  consChunk 288 0x8000000000000020e0ed0d2e7ffffffffffffff2def3c7f9800000000000002655462ac6 <|
  consChunk 288 0x7ffffffffffffff42aa460008000000000000013efc111547fffffffffffffe563a0a1d0 <|
  consChunk 288 0x800000000000000da7aff36b80000000000000044a4668667ffffffffffffff05400eaca <|
  consChunk 288 0x8000000000000006fa45c1977ffffffffffffff59fd08f3d8000000000000001986afd18 <|
  consChunk 288 0x7fffffffffffffffccc36d9a7ffffffffffffff76df2ce81800000000000000567bc5403 <|
  consChunk 288 0x8000000000000005de730f6d7fffffffffffffff87a499c98000000000000007db0fc31d <|
  consChunk 288 0x800000005a3bc551f697866f8000000054f06a8eb829cfdc80000000000000003157d9fe <|
  consChunk 288 0x80000000280c23c8eaa59a608000000036489e4fa029ace9800000004dfa829ca84fdad9 <|
  consChunk 288 0x80000000025ef49d83db2264800000001433fa84cc46c360800000001e806ee82aa45877 <|
  consChunk 288 0x8000000005793be0e832a0ba8000000009bf0ed88df7d4c9800000000ede682e6773f7e1 <|
  consChunk 288 0x800000000040b06477a96628800000000362edecca520a298000000001ee14387438fea3 <|
  consChunk 288 0x80000000017b5f08f8e93e59800000000009b56c56ff648480000000029258b4f14cec35 <|
  consChunk 288 0x800000000104789cce44aa99800000000066a78be49ac5478000000000ad66073a003c6f <|
  consChunk 288 0x800000000001ea43a177f7ae8000000000d9f4fc8c367c3780000000000104b09c23db67 <|
  consChunk 288 0x80000000000000000123c2ff8000000000011a86d57c0ca1800000000079bb0a71fe4ccc <|
  0x80000000000191b966d0fffa8000000000013b09927a41798000000000000000004528e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3987` pass. -/
theorem node3987_first : firstCheck 3987 node3987 = true := by
  cega

/-- The fields `13` to `24` of the node `3987` pass. -/
theorem node3987_second : fieldsCheck 13 12 3987 node3987 = true := by
  cega

/-- The stored value of the node `3988`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3988 : ℕ :=
  consChunk 288 0x7fffffffffffffb97fe850967fffffffffffffb433b8561680000000000000498a4637e4 <|
  consChunk 288 0x7fffffffffffffd3e3cfaf11800000000000003288cd44bd800000000000003ad3142224 <|
  consChunk 288 0x800000000000001ecea716a17ffffffffffffff3b36f71528000000000000023e7a6475e <|
  consChunk 288 0x7ffffffffffffff4e6719ab48000000000000012b1b448087fffffffffffffe70e4a6894 <|
  consChunk 288 0x800000000000000ccf03732e8000000000000004001ede957ffffffffffffff14c55dd6c <|
  consChunk 288 0x80000000000000068f5cd4907ffffffffffffff647b263858000000000000001848066ed <|
  consChunk 288 0x7fffffffffffffffca82cdd17ffffffffffffff7f518c43780000000000000050bb62c37 <|
  consChunk 288 0x80000000000000057de319167fffffffffffffff8a5d72bd80000000000000075b8d87ce <|
  consChunk 288 0x8000000054896682e81b4924800000004f90a9cd2decba91800000000000000031d6af24 <|
  consChunk 288 0x80000000259017141b9afc4d8000000032e46fa6725502c3800000004913d488b503531c <|
  consChunk 288 0x80000000023a13794599dec28000000012f882bb71eba2e9800000001c9fc89f03af6f10 <|
  consChunk 288 0x8000000005265f24ed72d0dd80000000092a22684fe247f1800000000df8a859ce7f94c2 <|
  consChunk 288 0x80000000003c37906db82f3d80000000033044f889d34dda8000000001d12351a76e0074 <|
  consChunk 288 0x80000000016449d1e35f70898000000000094b1fd4f5eb1c80000000026bbd41745bfa7c <|
  consChunk 288 0x8000000000f5441d10b707da80000000005fc3f7e993886f8000000000a3c956aa294655 <|
  consChunk 288 0x800000000001bc08a00100888000000000cc8d3936140059800000000000e379bdf7e305 <|
  consChunk 288 0x800000000000000001108194800000000000f27470e19f2a8000000000720645e26ea62b <|
  0x8000000000018ac57859490b800000000001303a06ecaff780000000000000000042c973

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3988` pass. -/
theorem node3988_first : firstCheck 3988 node3988 = true := by
  cega

/-- The fields `13` to `24` of the node `3988` pass. -/
theorem node3988_second : fieldsCheck 13 12 3988 node3988 = true := by
  cega

/-- The stored value of the node `3989`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3989 : ℕ :=
  consChunk 288 0x7fffffffffffffbe35b934af7fffffffffffffb946e404fb80000000000000449c83ee4d <|
  consChunk 288 0x7fffffffffffffd6cecc677c800000000000002f2dce73c38000000000000036e7d7d2c2 <|
  consChunk 288 0x800000000000001cc9dab7d37ffffffffffffff4826bc5f980000000000000218a45ad2a <|
  consChunk 288 0x7ffffffffffffff59de0268980000000000000117b46d50a7fffffffffffffe8ae7229d6 <|
  consChunk 288 0x800000000000000bfb62f7028000000000000003b88583207ffffffffffffff23eef9648 <|
  consChunk 288 0x8000000000000006266f81e27ffffffffffffff6eb3a305d800000000000000170522b99 <|
  consChunk 288 0x7fffffffffffffffc907750e7ffffffffffffff879336c5d8000000000000004b2ab65bc <|
  consChunk 288 0x80000000000000052008917c7fffffffffffffff8da4aca78000000000000006df670b65 <|
  consChunk 288 0x800000004efcaf0963fabaf2800000004a54d2173f384a6d800000000000000031dcdea7 <|
  consChunk 288 0x8000000023230395ada75c07800000002f957a70509d4aea80000000444ccf77a376bd75 <|
  consChunk 288 0x800000000215f741bae6cbd38000000011c3c72735d4f623800000001ac9f5f4d98cc2e1 <|
  consChunk 288 0x8000000004d4f4cc5e76db06800000000897fb2b24b769fe800000000d1781845114de16 <|
  consChunk 288 0x800000000037e9974f6c6feb8000000002fe6c3b8411c1598000000001b4ab09dfd0615a <|
  consChunk 288 0x80000000014db26a9ec870c5800000000008df69480ca8c1800000000245c5f15533f445 <|
  consChunk 288 0x8000000000e650567de1fab88000000000591b4df7b7864d80000000009a45cdf3c6f045 <|
  consChunk 288 0x80000000000193615ff3d8af8000000000bf7428ce572a2f800000000000c774faef4d60 <|
  consChunk 288 0x800000000000000000fddbf0800000000000d00cdb00ffd780000000006a85f1db52f55b <|
  0x80000000000183b7d72785df8000000000012573e697d82b8000000000000000004069bb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3989` pass. -/
theorem node3989_first : firstCheck 3989 node3989 = true := by
  cega

/-- The fields `13` to `24` of the node `3989` pass. -/
theorem node3989_second : fieldsCheck 13 12 3989 node3989 = true := by
  cega

/-- The stored value of the node `3990`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3990 : ℕ :=
  consChunk 288 0x7fffffffffffffc2c7c778707fffffffffffffbe33264fef800000000000003fd4ba4b57 <|
  consChunk 288 0x7fffffffffffffd9a4a9e403800000000000002beb8c10d0800000000000003319f5a1f8 <|
  consChunk 288 0x800000000000001ad2fe24aa7ffffffffffffff54bbb85d4800000000000001f3da524a3 <|
  consChunk 288 0x7ffffffffffffff650bdb63980000000000000104cc93d017fffffffffffffea43b1ac5e <|
  consChunk 288 0x800000000000000b2d07d3aa8000000000000003737bebdc7ffffffffffffff32b8ad7c0 <|
  consChunk 288 0x8000000000000005bfa47c407ffffffffffffff78a452acf80000000000000015bf5144e <|
  consChunk 288 0x7fffffffffffffffc84384877ffffffffffffff8fa1d76e380000000000000045ca2be5f <|
  consChunk 288 0x8000000000000004c4f341197fffffffffffffff916d86d3800000000000000666b575fb <|
  consChunk 288 0x800000004996d275d13f6b6280000000453dfd2d2e527f5b80000000000000003172df3d <|
  consChunk 288 0x8000000020c58c610d4163be800000002c5c8def4ddbac71800000003fa68b0d80f87189 <|
  consChunk 288 0x8000000001f2ab3ac0ac14cd800000001096256d15e4a3058000000018ff7b5d0f1e9437 <|
  consChunk 288 0x8000000004851a8167e5f83b800000000808cc1255b825b5800000000c3b3d219a990d21 <|
  consChunk 288 0x800000000033c64b395c9d628000000002cd76a46807e5f3800000000198b634dba2bac7 <|
  consChunk 288 0x8000000001379f6a6da8df2380000000000872352807064480000000022080ab01c771c9 <|
  consChunk 288 0x8000000000d7a241e8449828800000000052ae00776c90a6800000000090df49e6f5ce14 <|
  consChunk 288 0x8000000000016f90d3d9a5e88000000000b2ad0806425c85800000000000afeb2879883a <|
  consChunk 288 0x800000000000000000ebd3b4800000000000b2ae1377482b8000000000633b66bee8a8ea <|
  0x8000000000017c8d4510da5d8000000000011ab47f22d5318000000000000000003e09be

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3990` pass. -/
theorem node3990_first : firstCheck 3990 node3990 = true := by
  cega

/-- The fields `13` to `24` of the node `3990` pass. -/
theorem node3990_second : fieldsCheck 13 12 3990 node3990 = true := by
  cega

/-- The stored value of the node `3991`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3991 : ℕ :=
  consChunk 288 0x7fffffffffffffc7354fa3127fffffffffffffc2f7b5cbb3800000000000003b33a87590 <|
  consChunk 288 0x7fffffffffffffdc64d6ba888000000000000028c2a2e733800000000000002f6a19c5b6 <|
  consChunk 288 0x8000000000000018ea8563417ffffffffffffff60f324d46800000000000001d0242fd53 <|
  consChunk 288 0x7ffffffffffffff6fed8c246800000000000000f268ab3027fffffffffffffebcda47f89 <|
  consChunk 288 0x800000000000000a642a94c3800000000000000331037daa7ffffffffffffff411e561e9 <|
  consChunk 288 0x80000000000000055b221ebe7ffffffffffffff824b111818000000000000001477dc8ea <|
  consChunk 288 0x7fffffffffffffffc82904ee7ffffffffffffff977b1f1c4800000000000000409a2aa9c <|
  consChunk 288 0x80000000000000046cb2adfb7fffffffffffffff95ab1f788000000000000005f1919977 <|
  consChunk 288 0x800000004458fd5a0a110e7d80000000404d3e4766513344800000000000000030a14f0e <|
  consChunk 288 0x800000001e78516e87465a4280000000293a752044b15abe800000003b2218cff2de68ea <|
  consChunk 288 0x8000000001d03a7fe547d81e800000000f6ff9ce331ab59c800000001740db04bd75896c <|
  consChunk 288 0x800000000436edc4c90b4b0880000000077cc79e7c7aad6a800000000b6423c41a677c39 <|
  consChunk 288 0x80000000002fcd78a5feb3ff80000000029d771f39eaaf8b80000000017d4fa10a33971b <|
  consChunk 288 0x80000000012217584aed2c3e800000000008037ff66acefc8000000001fbfb570f6e2f15 <|
  consChunk 288 0x8000000000c93ee95c55c55b80000000004c7c769422224480000000008799c4da0c5d19 <|
  consChunk 288 0x8000000000014fe4bed195268000000000a63b1084b4983d8000000000009c3015af61d8 <|
  consChunk 288 0x800000000000000000da6a7a80000000000099bc93b1547c80000000005c27f988613bf8 <|
  0x8000000000017540df4fc5498000000000010ff71f07863f8000000000000000003ba97b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3991` pass. -/
theorem node3991_first : firstCheck 3991 node3991 = true := by
  cega

/-- The fields `13` to `24` of the node `3991` pass. -/
theorem node3991_second : fieldsCheck 13 12 3991 node3991 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
