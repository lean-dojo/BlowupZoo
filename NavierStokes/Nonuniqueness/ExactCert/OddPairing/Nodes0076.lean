/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0064
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `608` to `615` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `608` to `615`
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

* `node0608` to `node0615`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0608_first`, `_second` to `node0615_first`, `_second`: the two tests of a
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

/-- The stored value of the node `608`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0608 : ℕ :=
  consChunk 288 0x800000000000016b924db22680000000000000db1e12abd18000000000000220766bf27e <|
  consChunk 288 0x80000000000000b0584e6af78000000000000094b9e70b5380000000000000a338724973 <|
  consChunk 288 0x800000000000009443144e638000000000000005a19a9f2c7fffffffffffff851133b551 <|
  consChunk 288 0x8000000000000063d15bc25b7fffffffffffff93447e2af37fffffffffffffe4e1cc78d4 <|
  consChunk 288 0x800000000000004c2c3aea157ffffffffffffff881fecf497ffffffffffffff307479081 <|
  consChunk 288 0x7fffffffffffffda687497ff7fffffffffffffdfdb3f9a888000000000000049b37afbfd <|
  consChunk 288 0x8000000000000009569cd2a7800000000000005900c9a3f98000000000000012d06d6ea1 <|
  consChunk 288 0x80000000000000405d5aae6f7fffffffffffffc3ff16036c7ffffffffffffff73046691e <|
  consChunk 288 0x8000000000201c0f30f347e38000000003e4146baa00095f800000000000001a30ed9cb3 <|
  consChunk 288 0x80000000004c0c3766c501d68000000000634fa7d6be2253800000000123002d3d0c0d7f <|
  consChunk 288 0x800000000002b965b409b10980000000001fec1198271ac28000000000448a2bbcbd128d <|
  consChunk 288 0x80000000001c4623e2df81988000000000072425ffdefb818000000000425a55168fb490 <|
  consChunk 288 0x800000000002091272b0f3f08000000000086253a411f711800000000019f0b5ca525bda <|
  consChunk 288 0x800000000005153d04a27430800000000018bc2923f324d4800000000011b90388058223 <|
  consChunk 288 0x8000000000142336def0bb64800000000005d37af49a7e0b80000000000dcad89a26a477 <|
  consChunk 288 0x800000000012c68245a774fe800000000000671a2a38c3fb800000000002452cbe915a83 <|
  consChunk 288 0x800000000000000bb7d379da8000000000043dd2f7fb39b580000000000b643325782ff2 <|
  0x8000000000009b0f41b49daf8000000000008fda042a4e5680000000000000001a15cabf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `608` pass. -/
theorem node0608_first : firstCheck 608 node0608 = true := by
  cega

/-- The fields `13` to `24` of the node `608` pass. -/
theorem node0608_second : fieldsCheck 13 12 608 node0608 = true := by
  cega

/-- The stored value of the node `609`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0609 : ℕ :=
  consChunk 288 0x800000000000016e0365685880000000000000e0494a95538000000000000224521816f9 <|
  consChunk 288 0x80000000000000b46e8c6a488000000000000093a4cc7b9380000000000000a6e3e64c70 <|
  consChunk 288 0x800000000000009700a775f580000000000000045ff9fe937fffffffffffff869bb15aed <|
  consChunk 288 0x8000000000000063a71925e67fffffffffffff9137c994977fffffffffffffe863fc1ded <|
  consChunk 288 0x800000000000004d57a36e197ffffffffffffff80c69fd317fffffffffffffef57aa4e19 <|
  consChunk 288 0x7fffffffffffffd6be83f2187fffffffffffffe162b8c0e780000000000000494bc857e5 <|
  consChunk 288 0x80000000000000074a14755d800000000000005995f323738000000000000012be773a16 <|
  consChunk 288 0x800000000000003ffbcdcd187fffffffffffffc2255673717ffffffffffffffa096a06fa <|
  consChunk 288 0x80000000002114f66b1c03da8000000003e30a3a8a2aa959800000000000001889e8a764 <|
  consChunk 288 0x80000000004a2efa575b720c80000000006595cf488af895800000000120f5d96df7f7d9 <|
  consChunk 288 0x800000000002ca4c42181d1880000000001e6f8185ea079b8000000000463eb46c7ad0bf <|
  consChunk 288 0x80000000001cb9dff0fb1f4f8000000000069c29fe80d396800000000043617f9f63d3af <|
  consChunk 288 0x8000000000020385ac5fca6b800000000008e2c789704b688000000000194eaae8486aac <|
  consChunk 288 0x800000000004dad977a4f909800000000018220ea9f67858800000000011fa18f49a0e27 <|
  consChunk 288 0x8000000000140989825a99c5800000000005d67b944c2e5080000000000e77af862c2095 <|
  consChunk 288 0x8000000000130f183c93c13f8000000000005f02bcf3a4918000000000021eecd24c58f5 <|
  consChunk 288 0x800000000000000bf2c7f8f9800000000003f3fa83df00ef80000000000b15a39a0e56c5 <|
  0x8000000000009b257d95abff8000000000008fd8a3581fe980000000000000001a6b00d6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `609` pass. -/
theorem node0609_first : firstCheck 609 node0609 = true := by
  cega

/-- The fields `13` to `24` of the node `609` pass. -/
theorem node0609_second : fieldsCheck 13 12 609 node0609 = true := by
  cega

/-- The stored value of the node `610`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0610 : ℕ :=
  consChunk 288 0x800000000000017075a423b080000000000000e58ce5c3c080000000000002282f9ddda3 <|
  consChunk 288 0x80000000000000b88aee323980000000000000927d35bd9280000000000000aa968e0c48 <|
  consChunk 288 0x8000000000000099b318b1d78000000000000003184fa9e47fffffffffffff8839484d26 <|
  consChunk 288 0x80000000000000636aad03bc7fffffffffffff8f3ae175b47fffffffffffffebff6c3ea1 <|
  consChunk 288 0x800000000000004e68d752ff7ffffffffffffff796fe751a7fffffffffffffeb97dc6bc5 <|
  consChunk 288 0x7fffffffffffffd30be120c07fffffffffffffe2fa43cdf08000000000000048d17f260c <|
  consChunk 288 0x80000000000000052aa67430800000000000005a063d65588000000000000012aa33f233 <|
  consChunk 288 0x800000000000003f78b1bb287fffffffffffffc05d905cae7ffffffffffffffce903c493 <|
  consChunk 288 0x800000000022117150eca2da8000000003e202d34f2dd8458000000000000016c6c69650 <|
  consChunk 288 0x800000000048529b513d1b10800000000067df0073ffcb5580000000011ee642b5644264 <|
  consChunk 288 0x800000000002dd8e24ce839780000000001cf851f8408308800000000047efe67615c41f <|
  consChunk 288 0x80000000001d22ab35c6da9a800000000006244dcf5027248000000000445bae8bd04e4f <|
  consChunk 288 0x800000000001fe3c2b15f555800000000009722914ce3276800000000018a77dea9b85b4 <|
  consChunk 288 0x800000000004a428eccdc1d480000000001784578998167480000000001230fd94d6da25 <|
  consChunk 288 0x800000000013e125997f85f2800000000005d941f89d3c1a80000000000f2df9d2f33fee <|
  consChunk 288 0x8000000000134f1de9b6910280000000000061faec272ee8800000000001ffc48153b31e <|
  consChunk 288 0x800000000000000c2efc191d800000000003ae90692f973680000000000abf9949adfe2c <|
  0x8000000000009b3ba4d1d2448000000000008fd721ef336a80000000000000001ac112ef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `610` pass. -/
theorem node0610_first : firstCheck 610 node0610 = true := by
  cega

/-- The fields `13` to `24` of the node `610` pass. -/
theorem node0610_second : fieldsCheck 13 12 610 node0610 = true := by
  cega

/-- The stored value of the node `611`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0611 : ℕ :=
  consChunk 288 0x8000000000000172e9ac0e0e80000000000000eae9fb6baf800000000000022c0e41e047 <|
  consChunk 288 0x80000000000000bcadbcbeed80000000000000914249998d80000000000000ae4fc45235 <|
  consChunk 288 0x800000000000009c59569d968000000000000001cad38edc7fffffffffffff89e9a89f68 <|
  consChunk 288 0x80000000000000631c1530b97fffffffffffff8d4e41feab7fffffffffffffefb456d88e <|
  consChunk 288 0x800000000000004f5eab0f5a7ffffffffffffff721d6fee67fffffffffffffe7c8d31a95 <|
  consChunk 288 0x7fffffffffffffcf5190ca5d7fffffffffffffe4a1a0b95b8000000000000048445b50cb <|
  consChunk 288 0x8000000000000002f8e7c8b8800000000000005a50ece8e580000000000000129393323a <|
  consChunk 288 0x800000000000003ed3d120ee7fffffffffffffbea9313ffc7fffffffffffffffcd96f194 <|
  consChunk 288 0x80000000002311faeffcf2c38000000003e0fb624898bd5a8000000000000014e7ca8b46 <|
  consChunk 288 0x80000000004676c56ac8a00380000000006a2a37e07f17fe80000000011cd31723be0f9e <|
  consChunk 288 0x800000000002f329190ce57780000000001b875e2b1286598000000000499de4fb42dad0 <|
  consChunk 288 0x80000000001d8068cba71377800000000005bcd25d6423fd80000000004547f1a8c37adc <|
  consChunk 288 0x800000000001f9324b8173c580000000000a10258cc1e32a800000000017fbbb2d9e3787 <|
  consChunk 288 0x800000000004716a9127d47e800000000016e362ab327e7a8000000000125d6e2434c43c <|
  consChunk 288 0x800000000013aa8e03ea3884800000000005dbd05845fbf280000000000fecfaad49c08d <|
  consChunk 288 0x80000000001385ff65ce095e8000000000006fa41b344dfb800000000001e7ef00bda231 <|
  consChunk 288 0x800000000000000c6c776b1e8000000000036e3665b0a12280000000000a62c3821e0c39 <|
  0x8000000000009b51741c53d68000000000008fd53df986a380000000000000001b18026b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `611` pass. -/
theorem node0611_first : firstCheck 611 node0611 = true := by
  cega

/-- The fields `13` to `24` of the node `611` pass. -/
theorem node0611_second : fieldsCheck 13 12 611 node0611 = true := by
  cega

/-- The stored value of the node `612`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0612 : ℕ :=
  consChunk 288 0x80000000000001755fc51b4080000000000000f06145de82800000000000022fed9dbf8e <|
  consChunk 288 0x80000000000000c0d6fba79a800000000000008ff376c1f780000000000000b20f343062 <|
  consChunk 288 0x800000000000009ef28461f9800000000000000077aa549e7fffffffffffff8bacbbee98 <|
  consChunk 288 0x8000000000000062bb3be3297fffffffffffff8b728caaeb7ffffffffffffff382c1089e <|
  consChunk 288 0x8000000000000050381220ff7ffffffffffffff6ad0f95677fffffffffffffe3eb6b60dc <|
  consChunk 288 0x7fffffffffffffcb90b3e5d47fffffffffffffe6587752e08000000000000047a428dc28 <|
  consChunk 288 0x8000000000000000b56f6853800000000000005a753fb10180000000000000127a860686 <|
  consChunk 288 0x800000000000003e0d1020757fffffffffffffbd099a905f8000000000000002b5a942a4 <|
  consChunk 288 0x800000000024170fdf767c148000000003dff1539e292da28000000000000012ed50e769 <|
  consChunk 288 0x8000000000449b368103f43880000000006c7677fc153e5480000000011abde2853f6a64 <|
  consChunk 288 0x8000000000030b19418d7d5880000000001a1d7129e2a3d080000000004b48d0509c5429 <|
  consChunk 288 0x80000000001dd3035016c5c680000000000565f767718f9680000000004625653cd9871c <|
  consChunk 288 0x800000000001f4640b92558f80000000000abc57de1338f48000000000174becfcd4adbf <|
  consChunk 288 0x80000000000442db25f4290f8000000000163f936d5125918000000000127f37ad432a8f <|
  consChunk 288 0x800000000013665c272ae09a800000000005de288f2f1fda800000000010b3e82553a455 <|
  consChunk 288 0x800000000013b3368d1202e3800000000000878caa53ab7d800000000001d79c080a794c <|
  consChunk 288 0x800000000000000cab41b34a8000000000033387836f7a65800000000009ffdd70dfa0a8 <|
  0x8000000000009b66b1b372f08000000000008fd2bee8eaf580000000000000001b6fd0a6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `612` pass. -/
theorem node0612_first : firstCheck 612 node0612 = true := by
  cega

/-- The fields `13` to `24` of the node `612` pass. -/
theorem node0612_second : fieldsCheck 13 12 612 node0612 = true := by
  cega

/-- The stored value of the node `613`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0613 : ℕ :=
  consChunk 288 0x8000000000000177d7cb806580000000000000f5f3120dbe8000000000000233cdb182ce <|
  consChunk 288 0x80000000000000c5065afa51800000000000008e9082a7f880000000000000b5d4e86d0f <|
  consChunk 288 0x80000000000000a17e05e1d47fffffffffffffff1ee0dc127fffffffffffff8d82b20174 <|
  consChunk 288 0x800000000000006247f1ff777fffffffffffff89a890b5fe7ffffffffffffff76a7038b1 <|
  consChunk 288 0x8000000000000050f425c2947ffffffffffffff638c4dcf67fffffffffffffe00062a078 <|
  consChunk 288 0x7fffffffffffffc7ca8c72267fffffffffffffe81e53e5d28000000000000046f0c75bfc <|
  consChunk 288 0x7ffffffffffffffe60d34cdd800000000000005a7269977b80000000000000125efe6601 <|
  consChunk 288 0x800000000000003d246d9be47fffffffffffffbb801e178580000000000000059fc5802b <|
  consChunk 288 0x8000000000252110c16c592a8000000003dee2e522f752db8000000000000010d7d1ab57 <|
  consChunk 288 0x800000000042bfdf347349b580000000006ec2f6378bb4f5800000000118a7bd5e05fa24 <|
  consChunk 288 0x800000000003255949ee6141800000000018bb35e6c86d3b80000000004cf0a546efc261 <|
  consChunk 288 0x80000000001e1a60c6ce29838000000000051ffdbd277bd5800000000046f34c050edd14 <|
  consChunk 288 0x800000000001efcd203873cc80000000000b764bc22bca1f800000000016989585179916 <|
  consChunk 288 0x80000000000418b553d4fa4c800000000015995343d1451b800000000012963ef29c8bc2 <|
  consChunk 288 0x800000000013153a078a59a9800000000005e04c1f48e5b280000000001181e984ee4e5b <|
  consChunk 288 0x800000000013d64ddd1619fd800000000000a9319fefc573800000000001ceef9d52bc85 <|
  consChunk 288 0x800000000000000ceb62eae6800000000002ff16f968d06c80000000000997ad6a04a2e3 <|
  0x8000000000009b7b3ef648f48000000000008fcf874d1bcf80000000000000001bc87ef3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `613` pass. -/
theorem node0613_first : firstCheck 613 node0613 = true := by
  cega

/-- The fields `13` to `24` of the node `613` pass. -/
theorem node0613_second : fieldsCheck 13 12 613 node0613 = true := by
  cega

/-- The stored value of the node `614`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0614 : ℕ :=
  consChunk 288 0x800000000000017a5134ec0680000000000000fb9f46b9b38000000000000237aedf1e6b <|
  consChunk 288 0x80000000000000c93b3a777e800000000000008d1985d61480000000000000b9a146835e <|
  consChunk 288 0x80000000000000a3fb7de5757ffffffffffffffdc06d039e7fffffffffffff8f6bfe2f45 <|
  consChunk 288 0x8000000000000061c1ef96987fffffffffffff87f149e3917ffffffffffffffb6aebb335 <|
  consChunk 288 0x8000000000000051922480577ffffffffffffff5c5137d7d7fffffffffffffdc0857855a <|
  consChunk 288 0x7fffffffffffffc4007cf3267fffffffffffffe9f2a8007180000000000000462a2a7cb8 <|
  consChunk 288 0x7ffffffffffffffbfba7f962800000000000005a479594b1800000000000001240ee75da <|
  consChunk 288 0x800000000000003c1a02bbfe7fffffffffffffba0dfceffa80000000000000088a7b617a <|
  consChunk 288 0x800000000026302a628b647b8000000003ddcf890663ebea800000000000000ea7e0b123 <|
  consChunk 288 0x800000000040e4f6aad37dfc8000000000710f3d6f9a2ed98000000001169116541011aa <|
  consChunk 288 0x80000000000341e2caed6e31800000000017612edbe04e8580000000004e95241e56d4d3 <|
  consChunk 288 0x80000000001e5659b7a05896800000000004eb261970010c800000000047b1225d56c9dc <|
  consChunk 288 0x800000000001eb691b89913680000000000c3d819a0f68f5800000000015e22b48ab79d1 <|
  consChunk 288 0x800000000003f3310a0f5e1f800000000014f1124076cf20800000000012a285db681311 <|
  consChunk 288 0x800000000012b7dde98058d8800000000005e23c4c4ff47d8000000000125615ceccda59 <|
  consChunk 288 0x800000000013eee2b4173962800000000000d400dbb5fed8800000000001ce024cdd008e <|
  consChunk 288 0x800000000000000d2ce341bc800000000002d16eb259bdf88000000000092b03aeb8da9a <|
  0x8000000000009b8f1bf6869b8000000000008fcb9881516e80000000000000001c220ea2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `614` pass. -/
theorem node0614_first : firstCheck 614 node0614 = true := by
  cega

/-- The fields `13` to `24` of the node `614` pass. -/
theorem node0614_second : fieldsCheck 13 12 614 node0614 = true := by
  cega

/-- The stored value of the node `615`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0615 : ℕ :=
  consChunk 288 0x800000000000017ccb2b82a280000000000001016581e621800000000000023b91d0f319 <|
  consChunk 288 0x80000000000000cd74bd9b4d800000000000008b8ed6792680000000000000bd74f629a7 <|
  consChunk 288 0x80000000000000a66abe8fcc7ffffffffffffffc5c338fe27fffffffffffff916945fb5d <|
  consChunk 288 0x800000000000006128da8fc57fffffffffffff864dd5bf1e7fffffffffffffff838a5d61 <|
  consChunk 288 0x8000000000000052116ac8ce7ffffffffffffff55217848d7fffffffffffffd803d33a3b <|
  consChunk 288 0x7fffffffffffffc03402b04c7fffffffffffffebd4cf3b8f800000000000004550578086 <|
  consChunk 288 0x7ffffffffffffff986829a478000000000000059f3ebe12f80000000000000122047c33c <|
  consChunk 288 0x800000000000003aee00e2187fffffffffffffb8b4692d18800000000000000b745cb883 <|
  consChunk 288 0x80000000002744493f7891858000000003dcb8043e136064800000000000000c5e2bb16f <|
  consChunk 288 0x80000000003f0afe3b48dce68000000000735b3de4f5607b80000000011479a1dd122cf0 <|
  consChunk 288 0x80000000000360aeccc656e38000000000160fb6b0ac1c9680000000005035c50d1f7cd4 <|
  consChunk 288 0x80000000001e86b5a68279a0800000000004c7ad3e296ffe8000000000485ea6480e1df6 <|
  consChunk 288 0x800000000001e7339b9faa3180000000000d1171f3c20e068000000000152918b9f75d9d <|
  consChunk 288 0x800000000003d2820ee4b49b8000000000144746571dfa16800000000012a42da6ee87cb <|
  consChunk 288 0x8000000000124f0838045ba3800000000005e3fa4d1b868d8000000000132f73266834ca <|
  consChunk 288 0x800000000013fca69c1246c8800000000001075b8589adb1800000000001d4e1a1018096 <|
  consChunk 288 0x800000000000000d6fcb1fb9800000000002ab0d90a4f0a6800000000008bab89bc03778 <|
  0x8000000000009ba26a27f0748000000000008fc75b22816780000000000000001c7c80f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `615` pass. -/
theorem node0615_first : firstCheck 615 node0615 = true := by
  cega

/-- The fields `13` to `24` of the node `615` pass. -/
theorem node0615_second : fieldsCheck 13 12 615 node0615 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
