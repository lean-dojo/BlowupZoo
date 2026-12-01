/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0330
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2736` to `2743` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2736` to `2743`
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

* `node2736` to `node2743`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2736_first`, `_second` to `node2743_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2736`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2736 : ℕ :=
  consChunk 288 0x7fffffffffffff78bad983087ffffffffffffef79ef2c4aa8000000000000055bc043dd6 <|
  consChunk 288 0x7fffffffffffffb20b296a69800000000000004d843e66ea80000000000000784b0fd1ca <|
  consChunk 288 0x800000000000002e3df3939d7fffffffffffffe2b631a3e4800000000000002bb42aa345 <|
  consChunk 288 0x7ffffffffffffff2c90ca315800000000000001bf6ff5f9d7fffffffffffffe33f625e72 <|
  consChunk 288 0x8000000000000014200a9c43800000000000000d174505bc7ffffffffffffff1d4f533b4 <|
  consChunk 288 0x800000000000000393fdeb727ffffffffffffff3043015097ffffffffffffffe76b83f10 <|
  consChunk 288 0x80000000000000032b9483187ffffffffffffff3bafb81cd8000000000000009216ca9c5 <|
  consChunk 288 0x8000000000000008ad1c1aec800000000000000174af207d8000000000000008aa3f6882 <|
  consChunk 288 0x8000000001b51b7391c953168000000001a798c08ba49f598000000000000000530edc4b <|
  consChunk 288 0x800000000029ad00f10b1a4380000000005496f3f02365158000000000774abbe4874dc8 <|
  consChunk 288 0x80000000000494013e9d9ed480000000000e25cadd9d44f1800000000022789f0ca6a92e <|
  consChunk 288 0x8000000000046f68dc1ab534800000000005d4298bcd10a980000000000c5dda0b9da0c7 <|
  consChunk 288 0x8000000000010eef449477b2800000000001cdefda86d3b3800000000000eae2d30a0632 <|
  consChunk 288 0x800000000001280f43fe322e80000000000009b66fbe3d63800000000002154739705a74 <|
  consChunk 288 0x800000000000bdb4e337dea18000000000008dd6e231a7628000000000003324a49e19e7 <|
  consChunk 288 0x80000000000003884d06e46480000000000095bda30f924b8000000000000c7cd54a6bed <|
  consChunk 288 0x8000000000000004687b27b980000000000001ee66d3e4b2800000000000655e55289532 <|
  0x800000000000d8eb8c22cafb8000000000005591ec3ee42280000000000000003364b727

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2736` pass. -/
theorem node2736_first : firstCheck 2736 node2736 = true := by
  cega

/-- The fields `13` to `24` of the node `2736` pass. -/
theorem node2736_second : fieldsCheck 13 12 2736 node2736 = true := by
  cega

/-- The stored value of the node `2737`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2737 : ℕ :=
  consChunk 288 0x7fffffffffffff770f74ab887ffffffffffffef422ba8eeb8000000000000056cbf378d1 <|
  consChunk 288 0x7fffffffffffffb1047113c4800000000000004e779b1ceb8000000000000079df7a7a75 <|
  consChunk 288 0x800000000000002ed7b9d9477fffffffffffffe24a1f9eae800000000000002c3857d3bf <|
  consChunk 288 0x7ffffffffffffff2985f4200800000000000001c53d5ef237fffffffffffffe2e5dcd3e3 <|
  consChunk 288 0x80000000000000146677eda2800000000000000d42c034777ffffffffffffff1ae5f719b <|
  consChunk 288 0x80000000000000039a59410f7ffffffffffffff2db28a9a97ffffffffffffffe73c9264f <|
  consChunk 288 0x800000000000000337521eea7ffffffffffffff38eb9598580000000000000093e7d2d3f <|
  consChunk 288 0x8000000000000008cbad2d4680000000000000017a72ee4e8000000000000008c3cb0001 <|
  consChunk 288 0x8000000001ba8f526d7003388000000001aae9add6f6f607800000000000000055f279fa <|
  consChunk 288 0x80000000002a2fb057d87f0c800000000055a1dfd3f1507b800000000078bfcf6e4f533a <|
  consChunk 288 0x800000000004a336044c728b80000000000e51fd680f5f22800000000022e4ff43b2a68c <|
  consChunk 288 0x8000000000047d37fb5c98e7800000000005e63c0792eb3280000000000c846a5ba48a42 <|
  consChunk 288 0x8000000000011249f4f5d4f2800000000001d3b2be26d013800000000000edee802b7204 <|
  consChunk 288 0x8000000000012bab98cdd6e280000000000009e2e7066d668000000000021bdedd08faf1 <|
  consChunk 288 0x800000000000c0197ad6303d8000000000008f95d56dfe7d80000000000033dbef532658 <|
  consChunk 288 0x80000000000003978dcb51d280000000000097991605e2f38000000000000caa108e6b39 <|
  consChunk 288 0x80000000000000047b76548980000000000001feca16083380000000000066a2becb1e19 <|
  0x800000000000d97192f94ab480000000000055fa69add93580000000000000003398f990

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2737` pass. -/
theorem node2737_first : firstCheck 2737 node2737 = true := by
  cega

/-- The fields `13` to `24` of the node `2737` pass. -/
theorem node2737_second : fieldsCheck 13 12 2737 node2737 = true := by
  cega

/-- The stored value of the node `2738`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2738 : ℕ :=
  consChunk 288 0x7fffffffffffff755f60344b7ffffffffffffef09b07f8008000000000000057dea9eb96 <|
  consChunk 288 0x7fffffffffffffaffa78e54d800000000000004f6d8356d1800000000000007b78f73f03 <|
  consChunk 288 0x800000000000002f734bcbb77fffffffffffffe1dc7a298c800000000000002cbdb47586 <|
  consChunk 288 0x7ffffffffffffff26705818a800000000000001cb1b9dcf97fffffffffffffe28b7fdecb <|
  consChunk 288 0x8000000000000014adcaa08c800000000000000d6ecd0da07ffffffffffffff1879e75f9 <|
  consChunk 288 0x8000000000000003a0926bc57ffffffffffffff2b1b4e6647ffffffffffffffe70d49767 <|
  consChunk 288 0x80000000000000034346bb377ffffffffffffff361dfcd7680000000000000095be7deef <|
  consChunk 288 0x8000000000000008eaab419a8000000000000001805be1128000000000000008dd8c384c <|
  consChunk 288 0x8000000001c013a707bf77788000000001ae41cccec1a3de800000000000000058e49430 <|
  consChunk 288 0x80000000002ab3b1a56830b2800000000056afa0c8358bcf80000000007a38dd1c0c0d84 <|
  consChunk 288 0x800000000004b29856ff24d680000000000e7e97723ea1ac8000000000235273067a02d3 <|
  consChunk 288 0x8000000000048b2467c15d91800000000005f87392b3b11180000000000cab52a36db0a2 <|
  consChunk 288 0x80000000000115af64b9e4d1800000000001d981edeb23a8800000000000f1015145cbd2 <|
  consChunk 288 0x8000000000012f50746394a48000000000000a10b72e3d988000000000022284cca005db <|
  consChunk 288 0x800000000000c28356681d4d800000000000915a5f98fe998000000000003494dc80bc3a <|
  consChunk 288 0x80000000000003a7568bbee4800000000000997951da48b88000000000000cd855375079 <|
  consChunk 288 0x80000000000000048ecaad77800000000000020fca85ad4980000000000067eabbb6b334 <|
  0x800000000000d9f81636b62380000000000056638983cc5f800000000000000033cd93ae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2738` pass. -/
theorem node2738_first : firstCheck 2738 node2738 = true := by
  cega

/-- The fields `13` to `24` of the node `2738` pass. -/
theorem node2738_second : fieldsCheck 13 12 2738 node2738 = true := by
  cega

/-- The stored value of the node `2739`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2739 : ℕ :=
  consChunk 288 0x7fffffffffffff73aa19fb3d7ffffffffffffeed0738882c8000000000000058f49cd676 <|
  consChunk 288 0x7fffffffffffffaeecd649d6800000000000005066603d43800000000000007d180421f5 <|
  consChunk 288 0x800000000000003010fedf277fffffffffffffe16d1d320e800000000000002d4495de14 <|
  consChunk 288 0x7ffffffffffffff234d99a77800000000000001d10e7a8d57fffffffffffffe23004bbe1 <|
  consChunk 288 0x8000000000000014f62fdedc800000000000000d9b6b5d4b7ffffffffffffff16083630c <|
  consChunk 288 0x8000000000000003a6c6e5d47ffffffffffffff287bd97ff7ffffffffffffffe6ded992d <|
  consChunk 288 0x80000000000000034f62adfa7ffffffffffffff3344fe003800000000000000979ac08c7 <|
  consChunk 288 0x80000000000000090a1f6cc280000000000000018659e5138000000000000008f79224c2 <|
  consChunk 288 0x8000000001c5aa465c94a5b98000000001b1a1dfc7f2538080000000000000005bf3b705 <|
  consChunk 288 0x80000000002b39736aaac299800000000057c0e2711a88c980000000007bb6c91aa04b90 <|
  consChunk 288 0x800000000004c2324cda05a080000000000eabced1f2cd1c800000000023c158b416f57e <|
  consChunk 288 0x8000000000049941f0bb41098000000000060aec52cc7acd80000000000cd2c182c2077e <|
  consChunk 288 0x800000000001191f6443cc64800000000001df6850165542800000000000f4208b50c414 <|
  consChunk 288 0x8000000000013301e8c40cd38000000000000a3f5f9b2efa8000000000022942bd5b27fe <|
  consChunk 288 0x800000000000c4f6590df81c800000000000932462a44dab8000000000003551abf109f1 <|
  consChunk 288 0x80000000000003b75c2d2df48000000000009b605189295e8000000000000d071ea951cb <|
  consChunk 288 0x8000000000000004a27a032a8000000000000221615e30bf8000000000006937175317af <|
  0x800000000000da7f1a0c32f180000000000056cd556bb553800000000000000034028173

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2739` pass. -/
theorem node2739_first : firstCheck 2739 node2739 = true := by
  cega

/-- The fields `13` to `24` of the node `2739` pass. -/
theorem node2739_second : fieldsCheck 13 12 2739 node2739 = true := by
  cega

/-- The stored value of the node `2740`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2740 : ℕ :=
  consChunk 288 0x7fffffffffffff71ef2502957ffffffffffffee966ae462a800000000000005a0e3c3030 <|
  consChunk 288 0x7fffffffffffffaddb2285d980000000000000516296ed8d800000000000007ebd1ad819 <|
  consChunk 288 0x8000000000000030b1255eea7fffffffffffffe0fbe5bdb3800000000000002dcd4e11a1 <|
  consChunk 288 0x7ffffffffffffff201b740a3800000000000001d7199b1b67fffffffffffffe1d32762d4 <|
  consChunk 288 0x80000000000000153fd3367f800000000000000dc89aebcb7ffffffffffffff138e132dc <|
  consChunk 288 0x8000000000000003ad12fb1d7ffffffffffffff25d2c661a7ffffffffffffffe6b267eeb <|
  consChunk 288 0x80000000000000035b96ddd37ffffffffffffff305ebbbc7800000000000000997c8e473 <|
  consChunk 288 0x80000000000000092a124bf880000000000000018c5d8c04800000000000000911eb4f48 <|
  consChunk 288 0x8000000001cb54f98433d4678000000001b50aa7c24e69e580000000000000005f2df85f <|
  consChunk 288 0x80000000002bc160f7e476dd800000000058d64b66ecdaf580000000007d3a7106881a32 <|
  consChunk 288 0x800000000004d20db00cfdab80000000000ed9d7bc2bd09b800000000024320bbfa2eb62 <|
  consChunk 288 0x800000000004a7a3c6e430588000000000061dc189a55b0580000000000cfae41f303cad <|
  consChunk 288 0x8000000000011c99c6bfcc98800000000001e5707373373c800000000000f751431a77c2 <|
  consChunk 288 0x80000000000136c3e8ac09848000000000000a6e635b312d80000000000230221360e366 <|
  consChunk 288 0x800000000000c77643c5932380000000000094f3c269a1dd80000000000036148a6f765c <|
  consChunk 288 0x80000000000003c75597ec2a8000000000009d5001dc580c8000000000000d35ec3de57f <|
  consChunk 288 0x8000000000000004b68630bf800000000000023387adc0098000000000006a88958742f0 <|
  0x800000000000db069c84660c8000000000005737cca3268c80000000000000003437c521

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2740` pass. -/
theorem node2740_first : firstCheck 2740 node2740 = true := by
  cega

/-- The fields `13` to `24` of the node `2740` pass. -/
theorem node2740_second : fieldsCheck 13 12 2740 node2740 = true := by
  cega

/-- The stored value of the node `2741`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2741 : ℕ :=
  consChunk 288 0x7fffffffffffff702e21e7bd7ffffffffffffee5b8e95211800000000000005b2bdb993c <|
  consChunk 288 0x7fffffffffffffacc50e739b80000000000000526273ed1c8000000000000080689a4b91 <|
  consChunk 288 0x800000000000003153fdf1fd7fffffffffffffe088b7f8f4800000000000002e581a7001 <|
  consChunk 288 0x7ffffffffffffff1cd82c97b800000000000001dd3fc58797fffffffffffffe174b4d25d <|
  consChunk 288 0x80000000000000158ad5f735800000000000000df65bf28f7ffffffffffffff11096a1d4 <|
  consChunk 288 0x8000000000000003b38b5eba7ffffffffffffff231f06b697ffffffffffffffe688d0b83 <|
  consChunk 288 0x800000000000000367d82fc37ffffffffffffff2d69c96fc8000000000000009b63dfb94 <|
  consChunk 288 0x80000000000000094a8a873b8000000000000001925b8ad880000000000000092ca29bcb <|
  consChunk 288 0x8000000001d1152733d208618000000001b87cbee639b02b8000000000000000629e1128 <|
  consChunk 288 0x80000000002c4bcc257526b0800000000059f05b324ffc7d80000000007ec47eea14b4ae <|
  consChunk 288 0x800000000004e232065f11fe80000000000f08d9cd7034e1800000000024a4d1ac25c9e3 <|
  consChunk 288 0x800000000004b6586b9e8ec08000000000063107cd7664f480000000000d23dc9fd480fd <|
  consChunk 288 0x800000000001201e73611809800000000001eba254983363800000000000fa974b360d39 <|
  consChunk 288 0x8000000000013a997344e4ba8000000000000a9d664661218000000000023729e4d81781 <|
  consChunk 288 0x800000000000ca05e9ff1fae80000000000096c86ea6a83680000000000036df1cf1708b <|
  consChunk 288 0x80000000000003d70c7274758000000000009f49daed19128000000000000d645e363e01 <|
  consChunk 288 0x8000000000000004caf11c148000000000000246394008628000000000006bdfcab8acd6 <|
  0x800000000000db8eadefedd880000000000057a2fe6632258000000000000000346d5760

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2741` pass. -/
theorem node2741_first : firstCheck 2741 node2741 = true := by
  cega

/-- The fields `13` to `24` of the node `2741` pass. -/
theorem node2741_second : fieldsCheck 13 12 2741 node2741 = true := by
  cega

/-- The stored value of the node `2742`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2742 : ℕ :=
  consChunk 288 0x7fffffffffffff6e66e130f57ffffffffffffee1fd9b2bbd800000000000005c4da13393 <|
  consChunk 288 0x7fffffffffffffabaa7153f38000000000000053661bb8a480000000000000821ab5b82e <|
  consChunk 288 0x8000000000000031f9a734e77fffffffffffffe01383c2fe800000000000002ee516a886 <|
  consChunk 288 0x7ffffffffffffff1982e82b9800000000000001e382508ca7fffffffffffffe11495d2f9 <|
  consChunk 288 0x8000000000000015d748b1dd800000000000000e24af7b7a7ffffffffffffff0e795ab3a <|
  consChunk 288 0x8000000000000003ba3851bb7ffffffffffffff20601abbf7ffffffffffffffe66278871 <|
  consChunk 288 0x80000000000000037422215d7ffffffffffffff2a6571ee08000000000000009d50b7866 <|
  consChunk 288 0x80000000000000096b8bbd6c8000000000000001984f5d01800000000000000947bcecfa <|
  consChunk 288 0x8000000001d6eb91daf5612f8000000001bbf87b2c18bbf28000000000000000664929d0 <|
  consChunk 288 0x80000000002cd8dc73ffa88580000000005b0f507450d9be80000000008055470cb3b310 <|
  consChunk 288 0x800000000004f2a31294ccf680000000000f38e7b6ea181580000000002519cb9feaf920 <|
  consChunk 288 0x800000000004c5669bd3f9c280000000000644c8a7fb949580000000000d4dbaf6a4ef1e <|
  consChunk 288 0x80000000000123ad72a5a734800000000001f201adcd4a7e800000000000fdf46607e9e6 <|
  consChunk 288 0x8000000000013e83f30df1a18000000000000acc439219f58000000000023e5d7890df12 <|
  consChunk 288 0x800000000000cca6981dd8e680000000000098a26aa000ef80000000000037b228a8d105 <|
  consChunk 288 0x80000000000003e66a259a55800000000000a14e9245bdb98000000000000d924bff2c91 <|
  consChunk 288 0x8000000000000004dfbcb61280000000000002597722344e8000000000006d3cfdcd0c90 <|
  0x800000000000dc1756b5764d800000000000580ef280e30c800000000000000034a33564

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2742` pass. -/
theorem node2742_first : firstCheck 2742 node2742 = true := by
  cega

/-- The fields `13` to `24` of the node `2742` pass. -/
theorem node2742_second : fieldsCheck 13 12 2742 node2742 = true := by
  cega

/-- The stored value of the node `2743`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2743 : ℕ :=
  consChunk 288 0x7fffffffffffff6c996b61377ffffffffffffede34af5b72800000000000005d737e2e0a <|
  consChunk 288 0x7fffffffffffffaa8b4f688280000000000000546d83dc6d8000000000000083d36d225e <|
  consChunk 288 0x8000000000000032a21a2a817fffffffffffffdf9c46b351800000000000002f7436da26 <|
  consChunk 288 0x7ffffffffffffff161bd09b3800000000000001e9e0e26a27fffffffffffffe0b2d3cce4 <|
  consChunk 288 0x800000000000001625284ba2800000000000000e539795af7ffffffffffffff0bde6ee63 <|
  consChunk 288 0x8000000000000003c1136e707ffffffffffffff1d962a37d7ffffffffffffffe63f37611 <|
  consChunk 288 0x80000000000000038077fbb17ffffffffffffff2751d6f578000000000000009f43254ec <|
  consChunk 288 0x80000000000000098d1617ef80000000000000019e3c7725800000000000000963380fcc <|
  consChunk 288 0x8000000001dcd838fc0873f78000000001bf7ddfafc6932280000000000000006a2dd767 <|
  consChunk 288 0x80000000002d68873d8fa96d80000000005c331cf226263e800000000081ecb825df5503 <|
  consChunk 288 0x800000000005036023fe7be480000000000f69fb6475290580000000002590efbd88948e <|
  consChunk 288 0x800000000004d4cbe25a78158000000000065900913647cc80000000000d78798c7cedb6 <|
  consChunk 288 0x8000000000012746f4b73283800000000001f88d2f8117568000000000010167e8893f33 <|
  consChunk 288 0x8000000000014282f37283ee8000000000000afb186763e980000000000245bb94734855 <|
  consChunk 288 0x800000000000cf57cd4e60458000000000009a81d0c795bf800000000000388d6a91aaa3 <|
  consChunk 288 0x80000000000003f57df1431b800000000000a35df6db8dfd8000000000000dbfce81b043 <|
  consChunk 288 0x8000000000000004f4eafaff800000000000026d48f8a82f8000000000006ea01aeb626b <|
  0x800000000000dca08dd067db800000000000587ba2cc2e9d800000000000000034d964b5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2743` pass. -/
theorem node2743_first : firstCheck 2743 node2743 = true := by
  cega

/-- The fields `13` to `24` of the node `2743` pass. -/
theorem node2743_second : fieldsCheck 13 12 2743 node2743 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
