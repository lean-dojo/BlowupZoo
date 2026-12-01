/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0498
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4080` to `4087` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4080` to `4087`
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

* `node4080` to `node4087`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4080_first`, `_second` to `node4087_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4080`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4080 : ℕ :=
  consChunk 288 0x7ffffffffffffeb613b4fc717ffffffffffffe9c263250ae8000000000000159dcf6463a <|
  consChunk 288 0x7fffffffffffff352941dbcd80000000000000ea099c0cbf800000000000011201166bc8 <|
  consChunk 288 0x800000000000008acf4c2d517fffffffffffffc8281e926580000000000000a39fd70ce9 <|
  consChunk 288 0x7fffffffffffffcfe1b77ef480000000000000521848f2f47fffffffffffff9116879571 <|
  consChunk 288 0x8000000000000036ffb3c05780000000000000142e3a80347fffffffffffffc09b34d1f6 <|
  consChunk 288 0x800000000000001a1b7032867fffffffffffffd513749def80000000000000040af21fff <|
  consChunk 288 0x80000000000000019a8d31107fffffffffffffde950e4fe780000000000000181d83e48e <|
  consChunk 288 0x8000000000000017cbd33b36800000000000000048756c56800000000000001fc2d7da1a <|
  consChunk 288 0x800000019d86cb67e92241ad80000001865b251a7a97255a7fffffffffffffff2c0b2d4a <|
  consChunk 288 0x80000000b3c13f2b7c67c8fe80000000f5ce6408bacb50c88000000163a2b9dd8360689a <|
  consChunk 288 0x800000000a54a7d0305ee25880000000587f714e62f080818000000087702e527d286671 <|
  consChunk 288 0x8000000016c0d5fb009bb724800000002933039d8ac3120780000000400d75c1898dc33a <|
  consChunk 288 0x8000000001522e019c3b7213800000000dc3b5a957dd6f308000000007e24ebcdaa3597e <|
  consChunk 288 0x80000000063dacbb78570f86800000000022e33f4d5054a6800000000a6a9895ed5e686c <|
  consChunk 288 0x80000000040a81fde1ade10c8000000001e5474ca5aaa4a280000000028fde8467463d64 <|
  consChunk 288 0x80000000001b4efac64a31f18000000003893d5a591d11e9800000000015fc29d3ec6c1f <|
  consChunk 288 0x8000000000000000051050de800000000017515dbe4161aa80000000020437b0e1c6fa71 <|
  0x800000000002bed9778f295f800000000002be8817e7f314800000000000000000a02aa8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4080` pass. -/
theorem node4080_first : firstCheck 4080 node4080 = true := by
  cega

/-- The fields `13` to `24` of the node `4080` pass. -/
theorem node4080_second : fieldsCheck 13 12 4080 node4080 = true := by
  cega

/-- The stored value of the node `4081`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4081 : ℕ :=
  consChunk 288 0x7ffffffffffffead7acc5fde7ffffffffffffe92cde3be768000000000000162fb74be1b <|
  consChunk 288 0x7fffffffffffff301680e19880000000000000effcebb30d800000000000011910d5f334 <|
  consChunk 288 0x800000000000008e1fd081697fffffffffffffc6cce4426180000000000000a7a22653a3 <|
  consChunk 288 0x7fffffffffffffced499d3078000000000000053f199a18c7fffffffffffff8e84ba7a46 <|
  consChunk 288 0x80000000000000382ea2c0418000000000000014c9c3fde07fffffffffffffbf3cd4453c <|
  consChunk 288 0x800000000000001a8dea92f67fffffffffffffd4131c08b08000000000000003fb73a813 <|
  consChunk 288 0x8000000000000001c953e4fc7fffffffffffffdde99d3a1e8000000000000018ca3ee102 <|
  consChunk 288 0x8000000000000018594fd55680000000000000006c61efc380000000000000207aea51e2 <|
  consChunk 288 0x80000001a8b64dd4f892006d8000000190fbdb1364d0c1557fffffffffffffff0d1f3a85 <|
  consChunk 288 0x80000000b85e8a5b0ef2d8ba80000000fc417ead72e3ae03800000016d22d1b0366b9f9c <|
  consChunk 288 0x800000000a93bf782a79a6f4800000005aa369ecdfe6718e800000008ad2fe59baa558fc <|
  consChunk 288 0x80000000173c772a2914bf5a800000002a1c9ee83ce9725080000000418a2d342f0dc79a <|
  consChunk 288 0x80000000015dd33584c08bcb800000000e0a24c5e149905a80000000080b3dcf80973bce <|
  consChunk 288 0x800000000662074a485cdd3280000000002352e140529a02800000000a9fee4303307263 <|
  consChunk 288 0x80000000041e03898f9f05148000000001f41b99a6ca54c5800000000299f218500e6e75 <|
  consChunk 288 0x80000000001ca28c6266bbb680000000039d96fa1eb2c0cb8000000000175d631e812875 <|
  consChunk 288 0x80000000000000000534ecaa8000000000187b7c3a079864800000000210964e4c3ceada <|
  0x800000000002c97e757a1d92800000000002c92c1a67af5f800000000000000000a2d113

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4081` pass. -/
theorem node4081_first : firstCheck 4081 node4081 = true := by
  cega

/-- The fields `13` to `24` of the node `4081` pass. -/
theorem node4081_second : fieldsCheck 13 12 4081 node4081 = true := by
  cega

/-- The stored value of the node `4082`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4082 : ℕ :=
  consChunk 288 0x7ffffffffffffea4d9d4c8677ffffffffffffe896b8d3a54800000000000016c2460aa81 <|
  consChunk 288 0x7fffffffffffff2b02a8b76480000000000000f5f33b05fc800000000000012025d398c6 <|
  consChunk 288 0x80000000000000916e565a0b7fffffffffffffc572130b5980000000000000aba3dda914 <|
  consChunk 288 0x7fffffffffffffcdc9c76fb78000000000000055c7e6ff737fffffffffffff8bf5d81b1e <|
  consChunk 288 0x80000000000000395ac46ccc8000000000000015672c218b7fffffffffffffbde1b1c9cc <|
  consChunk 288 0x800000000000001afd45f5457fffffffffffffd3139e2d758000000000000003e952e158 <|
  consChunk 288 0x8000000000000001fa4fe08a7fffffffffffffdd4085b2ae8000000000000019784c1dd1 <|
  consChunk 288 0x8000000000000018e65c934f8000000000000000924c96028000000000000021321885fa <|
  consChunk 288 0x80000001b3f8ea95eb9d3760800000019bafd91d3c5811a37ffffffffffffffeecbe0fd7 <|
  consChunk 288 0x80000000bcffb9c4ddc194838000000102bc601dec574a138000000176b12efa7ab3d948 <|
  consChunk 288 0x800000000ad2bf68f83ca00a800000005cc71314eee4183e800000008e372d1bd277d706 <|
  consChunk 288 0x8000000017b6f6f202fc3981800000002b04bfb8cb75fa31800000004305a9d278ea2a8c <|
  consChunk 288 0x800000000169b4651c43f856800000000e4fa5de1f9f7b7c800000000833acc2799fbc69 <|
  consChunk 288 0x8000000006863bd320defeb6800000000023c28755620323800000000ad4928570ded038 <|
  consChunk 288 0x8000000004312d422fb387f7800000000203231ee028ff7e8000000002a3af78f90c3f32 <|
  consChunk 288 0x80000000001dff25b5a6d4b48000000003b1d512ef1b0db2800000000018cdf9f58fb380 <|
  consChunk 288 0x80000000000000000559e316800000000019ab66c1bd530a80000000021cee0fbc18f8ea <|
  0x800000000002d41da15c57f6800000000002d3ca4d96488a800000000000000000a57873

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4082` pass. -/
theorem node4082_first : firstCheck 4082 node4082 = true := by
  cega

/-- The fields `13` to `24` of the node `4082` pass. -/
theorem node4082_second : fieldsCheck 13 12 4082 node4082 = true := by
  cega

/-- The stored value of the node `4083`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4083 : ℕ :=
  consChunk 288 0x7ffffffffffffe9c3198a3bc7ffffffffffffe800000cdb7800000000000017556f279a3 <|
  consChunk 288 0x7fffffffffffff25ee4b7aa180000000000000fbebea893b80000000000001273f5e787a <|
  consChunk 288 0x8000000000000094ba6e13d87fffffffffffffc417d663ae80000000000000afa4804779 <|
  consChunk 288 0x7fffffffffffffccc16ab6d480000000000000579aeab95e7fffffffffffff896a3db06f <|
  consChunk 288 0x800000000000003a83ec3fca8000000000000016066be8147fffffffffffffbc8a03cf19 <|
  consChunk 288 0x800000000000001b696c3ae47fffffffffffffd21518a5828000000000000003d486b3cc <|
  consChunk 288 0x80000000000000022d7f900f7fffffffffffffdc99de4e26800000000000001a279d35c5 <|
  consChunk 288 0x800000000000001972ebe2e78000000000000000ba31b0b08000000000000021e84f5f48 <|
  consChunk 288 0x80000001bf4d5ee1958cc1b680000001a675fa64ec0d7a7c7ffffffffffffffecaed382c <|
  consChunk 288 0x80000000c1a41a892e228fb180000001093e287401aae34880000001804ca87f4961a5f9 <|
  consChunk 288 0x800000000b119af0eb39c9ca800000005eea03a05834474180000000919c275eb43bc0b3 <|
  consChunk 288 0x80000000183033c7082eb61f800000002beb2c7681b0986c80000000447f98ad8c4b403f <|
  consChunk 288 0x800000000175d1af1c46c202800000000e9423578ea9736280000000085b8f67963e3c6b <|
  consChunk 288 0x8000000006aa426f9953aa7980000000002432104c0aaba9800000000b087548bc7e914a <|
  consChunk 288 0x800000000443f833151656ed8000000002125d06be59fe248000000002ad118d8b720146 <|
  consChunk 288 0x80000000001f6469dd1c62698000000003c5f2cb582f3ccc80000000001a4dec10a122fe <|
  consChunk 288 0x8000000000000000057f326180000000001ae0ba3e57a70a8000000002293c2085d42f18 <|
  0x800000000002deb47e72af1a800000000002de6034b182b0800000000000000000a820c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4083` pass. -/
theorem node4083_first : firstCheck 4083 node4083 = true := by
  cega

/-- The fields `13` to `24` of the node `4083` pass. -/
theorem node4083_second : fieldsCheck 13 12 4083 node4083 = true := by
  cega

/-- The stored value of the node `4084`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4084 : ℕ :=
  consChunk 288 0x7ffffffffffffe9382d2c7e47ffffffffffffe768c006daf800000000000017e9271ecfb <|
  consChunk 288 0x7fffffffffffff20d9ef797a8000000000000101e66756ed800000000000012e5cd36d37 <|
  consChunk 288 0x800000000000009803b1f4467fffffffffffffc2be560b9f80000000000000b3a39bdeb6 <|
  consChunk 288 0x7fffffffffffffcbbba94acc80000000000000596a65d8fb7fffffffffffff86e23f85f3 <|
  consChunk 288 0x800000000000003ba9f396678000000000000016a77c30ab7fffffffffffffbb35fa295a <|
  consChunk 288 0x800000000000001bd24bee897fffffffffffffd117a5882a8000000000000003bd08a561 <|
  consChunk 288 0x800000000000000262ded86f7fffffffffffffdbf5b90d66800000000000001ad823cbf3 <|
  consChunk 288 0x8000000000000019fef20bdb8000000000000000e40ae0b380000000000000229d7eae72 <|
  consChunk 288 0x80000001cab262b2881b6fba80000001b14d153d5b4c67927ffffffffffffffea7b47e13 <|
  consChunk 288 0x80000000c64af7a8e9ac5c87800000010fc5f4c10ccd4e8c8000000189f41087969f9912 <|
  consChunk 288 0x800000000b50454667ea0e6480000000610bd1924ce9ff59800000009501586d577c9c6d <|
  consChunk 288 0x8000000018a80c17af4a79c8800000002ccfab5c1acf48318000000045f7a65f827072dc <|
  consChunk 288 0x8000000001822b198ee09f2c800000000ed787a692081dce800000000882d996b4beab9a <|
  consChunk 288 0x8000000006ce132aef11a02f800000000024a159992c622a800000000b3b8688373577bb <|
  consChunk 288 0x8000000004565d7bae595c16800000000221c85e5763d6f38000000002b613550cc4ffee <|
  consChunk 288 0x800000000020d203079ea3e18000000003d9eb4160a49db680000000001bdd362a8690a3 <|
  consChunk 288 0x800000000000000005a4d8c780000000001c1b1db7f590888000000002357d9f0a1a57e3 <|
  0x800000000002e940c7ccc4b6800000000002e8eb8ac9d972800000000000000000aac9fe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4084` pass. -/
theorem node4084_first : firstCheck 4084 node4084 = true := by
  cega

/-- The fields `13` to `24` of the node `4084` pass. -/
theorem node4084_second : fieldsCheck 13 12 4084 node4084 = true := by
  cega

/-- The stored value of the node `4085`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4085 : ℕ :=
  consChunk 288 0x7ffffffffffffe8ace3780b37ffffffffffffe6d104780bb8000000000000187d62ce5a2 <|
  consChunk 288 0x7fffffffffffff1bc61558cb8000000000000107e22448b980000000000001357d955392 <|
  consChunk 288 0x800000000000009b49c18cd77fffffffffffffc165b7da3580000000000000b7a0c3679a <|
  consChunk 288 0x7fffffffffffffcab8a5e855800000000000005b361dbf4e7fffffffffffff845e2cde1f <|
  consChunk 288 0x800000000000003cccb77ec380000000000000174a554f3f7fffffffffffffb9e5c09397 <|
  consChunk 288 0x800000000000001c37d6e5487fffffffffffffd01b5cf3d78000000000000003a2d44ad9 <|
  consChunk 288 0x80000000000000029a677edd7fffffffffffffdb5424e5a7800000000000001b89d10931 <|
  consChunk 288 0x800000000000001a8a64508b80000000000000010fcf91b580000000000000235197f56e <|
  consChunk 288 0x80000001d626c31f3ce6e5c380000001bc3413346e84a47e7ffffffffffffffe831d85b6 <|
  consChunk 288 0x80000000caf3a815eaaac1e7800000011652f0cad6dba9ca8000000193a64cc4c7421938 <|
  consChunk 288 0x800000000b8eb28f3e10787c80000000632c1a83784c5de280000000986635b3d33b849e <|
  consChunk 288 0x80000000191e6164bfcd66b5800000002db2077cce9cfdf080000000476d85eaf6c144f0 <|
  consChunk 288 0x80000000018ec09dc7c24b17800000000f19bf7a382c87488000000008a9805beda20c28 <|
  consChunk 288 0x8000000006f1a6c1d9372f03800000000025106449475c09800000000b6db7f642ae603a <|
  consChunk 288 0x8000000004685719ae978c998000000002316425d6bed10e8000000002beb096a4e19684 <|
  consChunk 288 0x80000000002247b2e71b97218000000003edba01a26f596a80000000001d7be36fdf0602 <|
  consChunk 288 0x800000000000000005cad48580000000001d5a49eab91afa800000000241afd83734f15c <|
  0x800000000002f3c0b0da4156800000000002f36a834fe1f3800000000000000000ad741f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4085` pass. -/
theorem node4085_first : firstCheck 4085 node4085 = true := by
  cega

/-- The fields `13` to `24` of the node `4085` pass. -/
theorem node4085_second : fieldsCheck 13 12 4085 node4085 = true := by
  cega

/-- The stored value of the node `4086`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4086 : ℕ :=
  consChunk 288 0x7ffffffffffffe82147f293c7ffffffffffffe638d95f8f18000000000000191216cb34d <|
  consChunk 288 0x7fffffffffffff16b33f6cf1800000000000010dde91daac800000000000013ca103eb32 <|
  consChunk 288 0x800000000000009e8c3c213b7fffffffffffffc00e21e9d780000000000000bb9b88e864 <|
  consChunk 288 0x7fffffffffffffc9b882b1f4800000000000005cfdd86baf7fffffffffffff81de54b4e9 <|
  consChunk 288 0x800000000000003dec16016c8000000000000017eeeea6cf7fffffffffffffb89981cbf4 <|
  consChunk 288 0x800000000000001c9a007a0c7fffffffffffffcf2056dff9800000000000000385e67bb6 <|
  consChunk 288 0x8000000000000002d411c7c07fffffffffffffdab52fa56d800000000000001c3c951d56 <|
  consChunk 288 0x800000000000001b1537f1ec80000000000000013d75adb28000000000000024048cfc93 <|
  consChunk 288 0x80000001e1a9798e5c39a89480000001c72a064c7fe0c2af7ffffffffffffffe5d333824 <|
  consChunk 288 0x80000000cf9d9affff695754800000011ce46699068f3793800000019d626b4f595567a0 <|
  consChunk 288 0x800000000bccd8c5da115fa880000000654a8af74d31956a800000009bca48e117fe54c9 <|
  consChunk 288 0x8000000019931aed50e7fdc6800000002e92151d327be6ad8000000048e0f6b35fa5cbd9 <|
  consChunk 288 0x80000000019b92361bd0af60800000000f5abb9915241b388000000008cf7afb5c95c591 <|
  consChunk 288 0x800000000714f74a7fe7ae948000000000257f7394d2d7e9800000000b9efe66911ea072 <|
  consChunk 288 0x800000000479e0924a392dfb8000000002412f6269c66ab88000000002c6e6735f96d044 <|
  consChunk 288 0x800000000023c55c8a08d7678000000004015b6eff00eb1580000000001f2a1814712f44 <|
  consChunk 288 0x800000000000000005f123da80000000001e9e0be780624280000000024dd07c83767d32 <|
  0x800000000002fe336f0c0d99800000000002fddc53b5a190800000000000000000b01f21

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4086` pass. -/
theorem node4086_first : firstCheck 4086 node4086 = true := by
  cega

/-- The fields `13` to `24` of the node `4086` pass. -/
theorem node4086_second : fieldsCheck 13 12 4086 node4086 = true := by
  cega

/-- The stored value of the node `4087`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4087 : ℕ :=
  consChunk 288 0x7ffffffffffffe79566fed957ffffffffffffe5a04ba81f4800000000000019a736c4e95 <|
  consChunk 288 0x7fffffffffffff11a1f89d018000000000000113db169c7e8000000000000143c673651e <|
  consChunk 288 0x80000000000000a1cabb547e7fffffffffffffbeb7bca6c580000000000000bf937792e4 <|
  consChunk 288 0x7fffffffffffffc8bb636850800000000000005ec158e73f7fffffffffffff7f630a4df8 <|
  consChunk 288 0x800000000000003f07eb83d68000000000000018953e628d7fffffffffffffb7516a95dd <|
  consChunk 288 0x800000000000001cf8bbc99e7fffffffffffffce26acce758000000000000003663c776f <|
  consChunk 288 0x80000000000000030fd5297e7fffffffffffffda18e7c92c800000000000001cf05ee118 <|
  consChunk 288 0x800000000000001b9f614f4280000000000000016cf2610b8000000000000024b64e84b8 <|
  consChunk 288 0x80000001ed39ba4d1fdc845980000001d22e3657cb61cfd77ffffffffffffffe36012070 <|
  consChunk 288 0x80000000d4485f76b73a2990800000012379c826b9ae6cb880000001a727afccc32d6ec6 <|
  consChunk 288 0x800000000c0ab046259f01d3800000006766e2def30b9953800000009f2d36297767d2cc <|
  consChunk 288 0x800000001a06274cb81c38c7800000002f6fb458da28d53a800000004a51c824fe04df75 <|
  consChunk 288 0x8000000001a89fea1e2cbdde800000000f9a71fe6fb8b9668000000008f4c38d0f061f55 <|
  consChunk 288 0x800000000738009d36b70494800000000025ef1db8097baa800000000bcf52a5d798465e <|
  consChunk 288 0x80000000048af752cccd57ee800000000251292d7df46ab98000000002ceb3b6d225651b <|
  consChunk 288 0x8000000000254b05431f3fea800000000414cd02dee0a22d800000000020e8146f4214b7 <|
  consChunk 288 0x80000000000000000617c50880000000001fe6422f0602f5800000000259ddc23fd77442 <|
  0x80000000000308994b6f0abe8000000000030841450954c3800000000000000000b2cafe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4087` pass. -/
theorem node4087_first : firstCheck 4087 node4087 = true := by
  cega

/-- The fields `13` to `24` of the node `4087` pass. -/
theorem node4087_second : fieldsCheck 13 12 4087 node4087 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
