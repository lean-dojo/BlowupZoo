/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0493
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4040` to `4047` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4040` to `4047`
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

* `node4040` to `node4047`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4040_first`, `_second` to `node4047_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4040`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4040 : ℕ :=
  consChunk 288 0x7fffffffffffffca858349697fffffffffffffc69872e03c8000000000000037a726bcee <|
  consChunk 288 0x7fffffffffffffde4b51518b800000000000002682971e12800000000000002cb7c29555 <|
  consChunk 288 0x8000000000000017b230af317ffffffffffffff68f6d04f0800000000000001b8552182f <|
  consChunk 288 0x7ffffffffffffff760e9d254800000000000000e79e3b3567fffffffffffffecbe3a81f8 <|
  consChunk 288 0x8000000000000009f1eeb67e8000000000000002ee2eb33b7ffffffffffffff491bef656 <|
  consChunk 288 0x800000000000000535125b3f7ffffffffffffff88e1b8105800000000000000157b526ab <|
  consChunk 288 0x7fffffffffffffffa99aa60f7ffffffffffffff9bc3654508000000000000003b74df3ed <|
  consChunk 288 0x8000000000000004240133bd7fffffffffffffff7ba5f1a880000000000000059c435a17 <|
  consChunk 288 0x80000000418eaa8c519f4309800000003d9c80c10a872d9e800000000000000047d936ad <|
  consChunk 288 0x800000001d7cd83f3592ad8e8000000027c2827322dc078d8000000038da02a91f17009c <|
  consChunk 288 0x8000000001c5cce89492ff28800000000f0fecb5bec7ad8f8000000016971b091bbd43f5 <|
  consChunk 288 0x80000000042b984cfcee58b7800000000760c406dc41844b800000000b2b1665e0671455 <|
  consChunk 288 0x80000000002bb4fd86a1b9aa80000000029a0a025721699680000000017ad1fda97cbe18 <|
  consChunk 288 0x80000000011a7e2cf01dd9528000000000095af6ee15ce888000000001f84b18a28b8a6d <|
  consChunk 288 0x8000000000c8928ccf7aa46080000000004643f8835f9e6a80000000008aaf71c8f8e9d2 <|
  consChunk 288 0x800000000001a9dda37d47838000000000a0b29a49d5279b800000000000cadec231568e <|
  consChunk 288 0x800000000000000000c9a1d5800000000000ab402d598f848000000000579f0044eebc5a <|
  0x8000000000016f06c502e4c580000000000106f83c63ff5680000000000000000039f063

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4040` pass. -/
theorem node4040_first : firstCheck 4040 node4040 = true := by
  cega

/-- The fields `13` to `24` of the node `4040` pass. -/
theorem node4040_second : fieldsCheck 13 12 4040 node4040 = true := by
  cega

/-- The stored value of the node `4041`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4041 : ℕ :=
  consChunk 288 0x7fffffffffffffc6145a72ff7fffffffffffffc1d2efc938800000000000003c47d6a6e3 <|
  consChunk 288 0x7fffffffffffffdb8133de858000000000000029b3a994de80000000000000306daea3f2 <|
  consChunk 288 0x8000000000000019a645af247ffffffffffffff5c7ec7087800000000000001dcb5e8c64 <|
  consChunk 288 0x7ffffffffffffff6ac39482b800000000000000fa9fa88a97fffffffffffffeb28d19a99 <|
  consChunk 288 0x800000000000000ac21a43af80000000000000032da2339c7ffffffffffffff3a26034d5 <|
  consChunk 288 0x8000000000000005a0b18cc57ffffffffffffff7f15b53f88000000000000001720fe929 <|
  consChunk 288 0x7fffffffffffffffa43f02c87ffffffffffffff939a9758e800000000000000406e3715c <|
  consChunk 288 0x80000000000000047b3b7bbf7fffffffffffffff72448fbb8000000000000006121f4fe1 <|
  consChunk 288 0x800000004705df477ad8c5618000000042c069a5670b0e5480000000000000004cc2128e <|
  consChunk 288 0x800000001feed71296ab1b53800000002b106f39edcf0a60800000003d95d08fcc044ca9 <|
  consChunk 288 0x8000000001eb2adf0e00243880000000104dd59e5fc77ea08000000018756d16c43bc4c2 <|
  consChunk 288 0x8000000004829534d0c290b48000000007fb3c6dd5c3461c800000000c15e9264478a8ab <|
  consChunk 288 0x80000000002f79f8f42f0fb48000000002d00a7a68c808ce800000000199910c46a4f8df <|
  consChunk 288 0x800000000131a1c70c5ee11a80000000000a0d7f4a00cd0f8000000002212ba51bcecf93 <|
  consChunk 288 0x8000000000d8c4b14c22771580000000004c32453ae9a3bf800000000095b9a0b9d13157 <|
  consChunk 288 0x800000000001d2d3f9b8c4b38000000000add9bf28f398c9800000000000df7e1d8c00e4 <|
  consChunk 288 0x800000000000000000da6a7a800000000000c2927ac9c3a880000000005ed92a0b96b57a <|
  0x80000000000176be319f9c1a8000000000011224d021ed548000000000000000003c6595

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4041` pass. -/
theorem node4041_first : firstCheck 4041 node4041 = true := by
  cega

/-- The fields `13` to `24` of the node `4041` pass. -/
theorem node4041_second : fieldsCheck 13 12 4041 node4041 = true := by
  cega

/-- The stored value of the node `4042`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4042 : ℕ :=
  consChunk 288 0x7fffffffffffffc179891d707fffffffffffffbce0848b7080000000000000411428bca4 <|
  consChunk 288 0x7fffffffffffffd89d66ccb1800000000000002d0256852f8000000000000034463ace79 <|
  consChunk 288 0x800000000000001babfb8a9c7ffffffffffffff4f9560f168000000000000020262a6a4f <|
  consChunk 288 0x7ffffffffffffff5f1659b028000000000000010e4868f507fffffffffffffe9854cdd8c <|
  consChunk 288 0x800000000000000b994ac91080000000000000036f9e361c7ffffffffffffff2aae9f31b <|
  consChunk 288 0x80000000000000060fae13fd7ffffffffffffff74f26263980000000000000018cf97edb <|
  consChunk 288 0x7fffffffffffffff9f0b28377ffffffffffffff8b2d41bc7800000000000000459805e81 <|
  consChunk 288 0x8000000000000004d57f02bb7fffffffffffffff68de120980000000000000068c076b72 <|
  consChunk 288 0x800000004cb15fa8a61e8078800000004815a9d4e95b55668000000000000000519e80ed <|
  consChunk 288 0x800000002277a6611303e40c800000002e7d832720b3a1d080000000427ea266c31e18e0 <|
  consChunk 288 0x800000000211d9ccc0a194b58000000011970319d08dae79800000001a64f68c8c55d5b2 <|
  consChunk 288 0x8000000004dc7a78525e318b80000000089af798c2bad730800000000d08e703557cc0e9 <|
  consChunk 288 0x80000000003368e4954d98b1800000000307cd95b537e01d8000000001b951fb0bdf9523 <|
  consChunk 288 0x8000000001499128dcee316a80000000000ac3a71b24b5be80000000024b610f1c6a8a05 <|
  consChunk 288 0x8000000000e97ba3514c8ee58000000000525d03a1be3b3b8000000000a1177f40d803dc <|
  consChunk 288 0x800000000001ff14e47d66478000000000bb749a607f7bfc800000000000f6400a79b242 <|
  consChunk 288 0x800000000000000000ebd3b4800000000000dd00a02ea26e80000000006655796edf0608 <|
  0x8000000000017e50dbb483db8000000000011d56087f0aa28000000000000000003edc03

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4042` pass. -/
theorem node4042_first : firstCheck 4042 node4042 = true := by
  cega

/-- The fields `13` to `24` of the node `4042` pass. -/
theorem node4042_second : fieldsCheck 13 12 4042 node4042 = true := by
  cega

/-- The stored value of the node `4043`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4043 : ℕ :=
  consChunk 288 0x7fffffffffffffbcb5a072f37fffffffffffffb7c1c7eca280000000000000460b8d7bae <|
  consChunk 288 0x7fffffffffffffd5a054ea6d80000000000000306e2acbc6800000000000003840e817f2 <|
  consChunk 288 0x800000000000001dc2fb9fd57ffffffffffffff423cab6258000000000000022955871bf <|
  consChunk 288 0x7ffffffffffffff53095c0208000000000000012294a72947fffffffffffffe7d3f88a84 <|
  consChunk 288 0x800000000000000c77519c718000000000000003b42187227ffffffffffffff1ab9128cb <|
  consChunk 288 0x800000000000000681e6cea87ffffffffffffff6a7995eed8000000000000001a860e1ea <|
  consChunk 288 0x7fffffffffffffff9a0c13e37ffffffffffffff827d7d0358000000000000004af1eb83c <|
  consChunk 288 0x800000000000000532bb15217fffffffffffffff5f7f6c2c800000000000000709e387ba <|
  consChunk 288 0x800000005290768139b99a19800000004d9b9cd5b36c42aa800000000000000056650102 <|
  consChunk 288 0x800000002516dfe43719384c8000000032093fcbc5becce9800000004793d14014f9e93c <|
  consChunk 288 0x800000000239d1ec70c6710e8000000012eb35a0fbb43dca800000001c65616554d0617a <|
  consChunk 288 0x8000000005393041d02a2c5680000000093fced627215c7a800000000e03db6e228e1e1c <|
  consChunk 288 0x800000000037821105cbb5da80000000034142cfedbce9568000000001da0ba1e420c5d4 <|
  consChunk 288 0x80000000016246cc6be3410b80000000000b7cd709720338800000000276dec9207b729f <|
  consChunk 288 0x8000000000fab1e8a04bbeb1800000000058c408b8cd59b58000000000acc450386d7087 <|
  consChunk 288 0x8000000000022eb8f28ac9ed8000000000c97ff7453586ef8000000000010f3bdffab0f7 <|
  consChunk 288 0x800000000000000000fddbf0800000000000fabdb3ffc43e80000000006e128590fc00c6 <|
  0x80000000000185bd2149d26f8000000000012886260fe9528000000000000000004153b3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4043` pass. -/
theorem node4043_first : firstCheck 4043 node4043 = true := by
  cega

/-- The fields `13` to `24` of the node `4043` pass. -/
theorem node4043_second : fieldsCheck 13 12 4043 node4043 = true := by
  cega

/-- The stored value of the node `4044`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4044 : ℕ :=
  consChunk 288 0x7fffffffffffffb7c93189677fffffffffffffb277509d44800000000000004b2d757f11 <|
  consChunk 288 0x7fffffffffffffd28a690fd18000000000000033f6b347f3800000000000003c5d378ef4 <|
  consChunk 288 0x800000000000001feaef29ca7ffffffffffffff3476b45158000000000000025188b4ced <|
  consChunk 288 0x7ffffffffffffff469f0ccaa80000000000000137808af777fffffffffffffe615210e0d <|
  consChunk 288 0x800000000000000d5bffde5d8000000000000003fb2ae49a7ffffffffffffff0a48b007a <|
  consChunk 288 0x8000000000000006f73a78137ffffffffffffff5fad2966a8000000000000001c4350456 <|
  consChunk 288 0x7fffffffffffffff954ec08f7ffffffffffffff798d650c6800000000000000507b85cee <|
  consChunk 288 0x800000000000000592dec40b7fffffffffffffff5635930280000000000000078b9b4325 <|
  consChunk 288 0x8000000058a262ce47cd10ab800000005351936bc42068a880000000000000005b0c12c0 <|
  consChunk 288 0x8000000027cc16d7993cef378000000035b31ea107ef1276800000004cd4ab62d30809b7 <|
  consChunk 288 0x8000000002630afaad2d8c5b80000000144a29ab8d3b0536800000001e76522cab9e6ee7 <|
  consChunk 288 0x8000000005989d2e052cbdd98000000009e998fb0e02e357800000000f068e83ba193dc0 <|
  consChunk 288 0x80000000003bc5c8f1a6f76580000000037c5886bd6318fe8000000001fbb44069463879 <|
  consChunk 288 0x80000000017bbcc37a72d88680000000000c3864cd9da07b8000000002a39767a6c04ddd <|
  consChunk 288 0x80000000010c619649d77ce980000000005f671edd7d96c28000000000b8baf7c98bb9cd <|
  consChunk 288 0x80000000000261ca251fde9b8000000000d7f85d3bc265e78000000000012a7d38782b6a <|
  consChunk 288 0x8000000000000000011081948000000000011bf2f5945ae88000000000760ec2a09cac86 <|
  0x8000000000018d021538d57d80000000000133b0622350f880000000000000000043ccaa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4044` pass. -/
theorem node4044_first : firstCheck 4044 node4044 = true := by
  cega

/-- The fields `13` to `24` of the node `4044` pass. -/
theorem node4044_second : fieldsCheck 13 12 4044 node4044 = true := by
  cega

/-- The stored value of the node `4045`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4045 : ℕ :=
  consChunk 288 0x7fffffffffffffb2b4ce85cb7fffffffffffffad01b66f1c800000000000005079504c7a <|
  consChunk 288 0x7fffffffffffffcf5c0ed46780000000000000379b7c0ac480000000000000409aa95b15 <|
  consChunk 288 0x8000000000000022237ec22b7ffffffffffffff26458d7ba8000000000000027af64fd03 <|
  consChunk 288 0x7ffffffffffffff39d9e21e18000000000000014d08349297fffffffffffffe4491366e0 <|
  consChunk 288 0x800000000000000e4726457d800000000000000444b8e34d7fffffffffffffef960d1311 <|
  consChunk 288 0x80000000000000076f87925d7ffffffffffffff548efc3d68000000000000001e064cf95 <|
  consChunk 288 0x7fffffffffffffff90e020477ffffffffffffff705f1b2a180000000000000056346f00d <|
  consChunk 288 0x8000000000000005f5d8c6df7fffffffffffffff4d0d7a0b80000000000000081115daca <|
  consChunk 288 0x800000005ee65fb8264cac1a800000005936dadeacacfa1480000000000000005f8a391a <|
  consChunk 288 0x800000002a96dc5b499333dd80000000397a9681136143ae8000000052407b96d04c11ba <|
  consChunk 288 0x80000000028d7c8aa8196aa28000000015b39a62968190f18000000020976ba8e9ed3c02 <|
  consChunk 288 0x8000000005faa75a32dada89800000000a982c0f81e33838800000001010c74b2eb4764d <|
  consChunk 288 0x800000000040345342186c898000000003b8fcbe0f2fe07580000000021e41e70dba7547 <|
  consChunk 288 0x800000000195ecf72722387d80000000000cf5a503054ba38000000002d17d3857aba71a <|
  consChunk 288 0x80000000011e849f63fc4a8080000000006646094605a9cc8000000000c4f6442a01f5a0 <|
  consChunk 288 0x80000000000298527a2f140b8000000000e6da38e6d413ef8000000000014810678f6bac <|
  consChunk 288 0x80000000000000000123c2ff80000000000140c9a02077c880000000007e4895803a98f2 <|
  0x800000000001941fd4840f968000000000013ed19117c9588000000000000000004646e9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4045` pass. -/
theorem node4045_first : firstCheck 4045 node4045 = true := by
  cega

/-- The fields `13` to `24` of the node `4045` pass. -/
theorem node4045_second : fieldsCheck 13 12 4045 node4045 = true := by
  cega

/-- The stored value of the node `4046`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4046 : ℕ :=
  consChunk 288 0x7fffffffffffffad790d15257fffffffffffffa76194ec2f8000000000000055ee89d1a0 <|
  consChunk 288 0x7fffffffffffffcc15b441eb800000000000003b5c0e75368000000000000044f8ba9e3a <|
  consChunk 288 0x80000000000000246c5118a57ffffffffffffff17ab5464e800000000000002a59856aa4 <|
  consChunk 288 0x7ffffffffffffff2cbc5f22a8000000000000016327af0f27fffffffffffffe2701e3be0 <|
  consChunk 288 0x800000000000000f389482c5800000000000000490c9d5e17fffffffffffffee804e1af6 <|
  consChunk 288 0x8000000000000007eaac03537ffffffffffffff4920fa6e18000000000000001fcdef948 <|
  consChunk 288 0x7fffffffffffffff8ccd3c707ffffffffffffff66f4ccd688000000000000005c1c3ba56 <|
  consChunk 288 0x80000000000000065b9740f97fffffffffffffff4414380780000000000000089a39d846 <|
  consChunk 288 0x80000000655bad4d1cb305e3800000005f4ac4ecd010a263800000000000000063d5db8d <|
  consChunk 288 0x800000002d76c42f1eb1d7c6800000003d5f219441fef8d08000000057d691140c1402f9 <|
  consChunk 288 0x8000000002b91e6182d3fc778000000017274486f5cdd0208000000022c852cd1461f5e8 <|
  consChunk 288 0x80000000065f358850c2989c800000000b4b5f1c4605438e8000000011224e1ef53cb634 <|
  consChunk 288 0x800000000044cdf7a7c098728000000003f71df5c92de582800000000241aae8cefb581a <|
  consChunk 288 0x8000000001b0d16fe5467b1380000000000db3ff52cf5c4980000000030082e7a29c3083 <|
  consChunk 288 0x800000000131152cc3cdeb3280000000006d608a1d5161eb8000000000d1713d76511fc2 <|
  consChunk 288 0x800000000002d26cf0eb530b8000000000f6220bc024b1eb8000000000016811346bc372 <|
  consChunk 288 0x800000000000000001379e8c80000000000169767e3266cb800000000086be6b5a11b691 <|
  0x8000000000019b17e4dd9b5e80000000000149e8dfc47bd380000000000000000048c275

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4046` pass. -/
theorem node4046_first : firstCheck 4046 node4046 = true := by
  cega

/-- The fields `13` to `24` of the node `4046` pass. -/
theorem node4046_second : fieldsCheck 13 12 4046 node4046 = true := by
  cega

/-- The stored value of the node `4047`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4047 : ℕ :=
  consChunk 288 0x7fffffffffffffa81689aad47fffffffffffffa1978eb6f1800000000000005b8c8724b7 <|
  consChunk 288 0x7fffffffffffffc8b7cc21c8800000000000003f37eeb28e800000000000004976e2a4e2 <|
  consChunk 288 0x8000000000000026c50929947ffffffffffffff08aa3d5c5800000000000002d16886d6a <|
  consChunk 288 0x7ffffffffffffff1f492008e80000000000000179dadd2957fffffffffffffe08a9363ce <|
  consChunk 288 0x8000000000000010301862338000000000000004df5bbb207fffffffffffffed6386f5fb <|
  consChunk 288 0x800000000000000868847c017ffffffffffffff3d652551480000000000000021991b6e8 <|
  consChunk 288 0x7fffffffffffffff892374457ffffffffffffff5d50bd606800000000000000623278e1a <|
  consChunk 288 0x8000000000000006c407796a7fffffffffffffff3b574a26800000000000000926eca5bc <|
  consChunk 288 0x800000006c01972182a74a6680000000658cadd6b1764c5b800000000000000067e50e18 <|
  consChunk 288 0x80000000306b683a69ec48ea80000000416041c33b4fa045800000005d964580244d6140 <|
  consChunk 288 0x8000000002e5e8ba1f11cd718000000018a4e89827ba6521800000002508b1a78dd38ab2 <|
  consChunk 288 0x8000000006c62ffa65cff739800000000c030b832530838980000000123aee77889470e5 <|
  consChunk 288 0x80000000004993040a002bb1800000000436abcc0d58d13b800000000265e6309b2e12f3 <|
  consChunk 288 0x8000000001cc648f4075bbd180000000000e72fe3aa6843f8000000003309bffeee87c22 <|
  consChunk 288 0x8000000001440de246c25ab0800000000074b669464299a38000000000de276312333595 <|
  consChunk 288 0x80000000000310534179f893800000000105cc93a944ac348000000000018ab6ca788366 <|
  consChunk 288 0x8000000000000000014c128e80000000000196433fa8aaad80000000008f6ece0a6cf0cb <|
  0x800000000001a1ed0b6b8e8f80000000000154f7c00c07d58000000000000000004b3f4e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4047` pass. -/
theorem node4047_first : firstCheck 4047 node4047 = true := by
  cega

/-- The fields `13` to `24` of the node `4047` pass. -/
theorem node4047_second : fieldsCheck 13 12 4047 node4047 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
