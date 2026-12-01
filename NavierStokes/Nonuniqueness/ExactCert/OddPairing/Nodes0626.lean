/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0614
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5008` to `5015` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5008` to `5015`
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

* `node5008` to `node5015`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5008_first`, `_second` to `node5015_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5008`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5008 : ℕ :=
  consChunk 288 0x80000000000028e0cadcc599800000000000ce57550473ec7fffffffffff2f5fe0cd1123 <|
  consChunk 288 0x8000000000000fab85fe10497fffffffffffca48bd8aa8647fffffffffffd6894780a30c <|
  consChunk 288 0x7ffffffffffff65e3f492299800000000000083f706dab3b7fffffffffffdc9dc0f740f1 <|
  consChunk 288 0x8000000000000120ca4b4b3b7ffffffffffff9c29386172580000000000015f007212cc3 <|
  consChunk 288 0x7ffffffffffffabaccc809c97ffffffffffffaede8768df68000000000000dda90836a3a <|
  consChunk 288 0x7ffffffffffffbf7420e5c6880000000000005972d805e8480000000000003a98e64f65b <|
  consChunk 288 0x7ffffffffffffc56218437cd80000000000005f300f7859e7ffffffffffffcb31979e122 <|
  consChunk 288 0x7ffffffffffffa2f16334ffd80000000000000a97cebf31c7ffffffffffffd9d98e4542a <|
  consChunk 288 0x800000059d46273a5124cd3080000002fbe1fcb39f927ae67fffffffffffff2182868d74 <|
  consChunk 288 0x80000000ebf613551f9fa74580000000ba641844ef7ec28e8000000244da393042f10f33 <|
  consChunk 288 0x8000000006a248b46caa52dd80000000519278c1845035f2800000004e2ce2fb1cda9131 <|
  consChunk 288 0x800000000fecc96b98ac1aa7800000001a6dd15cfe9b6e468000000022a07b01e6230748 <|
  consChunk 288 0x8000000003064efe2bab4757800000000a0742fbbb1d965b8000000000bf1646419b6e54 <|
  consChunk 288 0x8000000003df1d1092f129438000000000b5fb3f103774ef800000000702bead4c1cec9a <|
  consChunk 288 0x80000000036ecd138188d6ee80000000014b4ece93592a3e8000000000d0c53dd77bdfec <|
  consChunk 288 0x80000000001834d1aa64ff808000000001a00f69d31242f48000000000de38c807821278 <|
  consChunk 288 0x8000000000001e63f95f548c8000000000171cf6357ce2f38000000001d22fc17cd3a7a4 <|
  0x80000000000b5a6a37b1725d80000000000a68c869a736868000000000000004f913a607

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5008` pass. -/
theorem node5008_first : firstCheck 5008 node5008 = true := by
  cega

/-- The fields `13` to `24` of the node `5008` pass. -/
theorem node5008_second : fieldsCheck 13 12 5008 node5008 = true := by
  cega

/-- The stored value of the node `5009`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5009 : ℕ :=
  consChunk 288 0x80000000000022b5ca2ad674800000000000c0fd9fcee15d7fffffffffff3ba9cb42bcf3 <|
  consChunk 288 0x8000000000000dd62f3c24ed7fffffffffffcf3d49b9df147fffffffffffd9fb4f3d8f8e <|
  consChunk 288 0x7ffffffffffff7b02b6c635680000000000007bcfb7f37f97fffffffffffdfb42f225c5a <|
  consChunk 288 0x800000000000014c21a9a4117ffffffffffffae1c607b1ac80000000000014464f1399b8 <|
  consChunk 288 0x7ffffffffffffb8f880e3d957ffffffffffffb57ba5f213c8000000000000ccb045cb0a6 <|
  consChunk 288 0x7ffffffffffffc31838ee9c8800000000000052d95d7f8948000000000000342ea852c52 <|
  consChunk 288 0x7ffffffffffffcc1c08729cf80000000000005367147279d7ffffffffffffcf47b40ff71 <|
  consChunk 288 0x7ffffffffffffac1a3b0a573800000000000009368efafab7ffffffffffffdc750b5826f <|
  consChunk 288 0x80000004bf09f89828459d65800000028e190b6d7be3e24a7fffffffffffff25a420e2a3 <|
  consChunk 288 0x80000000cac381c7a3c79dd6800000009c7913bdb41da8a080000001f19e0297b25da0bc <|
  consChunk 288 0x80000000056d60fb22ef7a2a8000000046895a9849fba8e9800000004163675b4c114e07 <|
  consChunk 288 0x800000000d73a51e59c8360f8000000016cbe625630e5fcc800000001d0af10618662024 <|
  consChunk 288 0x80000000028b71f02d2195db8000000008cca91bceff393d8000000000980b15c4558eb9 <|
  consChunk 288 0x8000000003430449e2c46ddf8000000000a8969d486407728000000005e3d879b9e0e578 <|
  consChunk 288 0x8000000002eb7027053c577f800000000117589c50e438fb8000000000bd68fbe74122b4 <|
  consChunk 288 0x800000000018afc787c53b5280000000015e248f8e4e06f78000000000c9afaf9a970065 <|
  consChunk 288 0x8000000000001d5903d8d495800000000016d4509ae22afe80000000019170da6f23549d <|
  0x80000000000a6f157d17e465800000000009a2db24add0798000000000000004d90a3217

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5009` pass. -/
theorem node5009_first : firstCheck 5009 node5009 = true := by
  cega

/-- The fields `13` to `24` of the node `5009` pass. -/
theorem node5009_second : fieldsCheck 13 12 5009 node5009 = true := by
  cega

/-- The stored value of the node `5010`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5010 : ℕ :=
  consChunk 288 0x8000000000001dfc657d7f85800000000000b6000b4d4a0e7fffffffffff462d7cdf2421 <|
  consChunk 288 0x8000000000000c88aeede38d7fffffffffffd341c15e8a9d7fffffffffffdc9abed7a978 <|
  consChunk 288 0x7ffffffffffff8a4e93445ea8000000000000760eda22bb27fffffffffffe23eb029f407 <|
  consChunk 288 0x800000000000017edd7097ca7ffffffffffffbbcc36d0e7b80000000000012e88c1decaa <|
  consChunk 288 0x7ffffffffffffc351f4dd9207ffffffffffffba797f484c68000000000000be8304844a5 <|
  consChunk 288 0x7ffffffffffffc62b1aeb5f080000000000004e0283165dd80000000000002e8bc2c90e1 <|
  consChunk 288 0x7ffffffffffffd1f0981584d800000000000049b9b2a49177ffffffffffffd2572b6d007 <|
  consChunk 288 0x7ffffffffffffb3d2ae96d67800000000000007d321903137ffffffffffffde0275beba1 <|
  consChunk 288 0x80000003fd030afac020dc48800000022cf6a4671b8c114a7fffffffffffff2ab58ebd98 <|
  consChunk 288 0x80000000ad7071db648d027f80000000828887c4d404b3a380000001a85ef74327f41e38 <|
  consChunk 288 0x80000000046758f82c16dd92800000003cbca633c0e259d2800000003656fb6f76fd2028 <|
  consChunk 288 0x800000000b4a45c56c3622dd800000001394fc720324023d8000000018345fa7c946486d <|
  consChunk 288 0x80000000022111e268b568088000000007b1dc10ecfbd3f78000000000791ebb82d8b2ba <|
  consChunk 288 0x8000000002bbe06d31456f9e80000000009b7d01ea3208198000000004e9fa7ccf189b04 <|
  consChunk 288 0x80000000027794e03ab930dc8000000000ea5ef99787247a8000000000ab89427b90ebd9 <|
  consChunk 288 0x8000000000191a33be55c9ff800000000125489a27aee52c8000000000b6324a16a9b78f <|
  consChunk 288 0x8000000000001c5261b52985800000000016736e1652e6f7800000000157c5dc57a5aec4 <|
  0x8000000000098f5e75c20d0e800000000008e6300b9378af8000000000000004b98ee098

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5010` pass. -/
theorem node5010_first : firstCheck 5010 node5010 = true := by
  cega

/-- The fields `13` to `24` of the node `5010` pass. -/
theorem node5010_second : fieldsCheck 13 12 5010 node5010 = true := by
  cega

/-- The stored value of the node `5011`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5011 : ℕ :=
  consChunk 288 0x8000000000001a76a34f91dd800000000000acf75f7d3bab7fffffffffff4f30bb66495e <|
  consChunk 288 0x8000000000000ba93817d2cf7fffffffffffd67ca768e9127fffffffffffde8e66e714b1 <|
  consChunk 288 0x7ffffffffffff94d96aea73e80000000000007231dc7e1dc7fffffffffffe452f89a2164 <|
  consChunk 288 0x80000000000001b5942b127e7ffffffffffffc5eee44228280000000000011ca721554b7 <|
  consChunk 288 0x7ffffffffffffcb35c34190c7ffffffffffffbe265887ee58000000000000b2b6b0bcd43 <|
  consChunk 288 0x7ffffffffffffc8c1a6172fe80000000000004a968c341f08000000000000299f90bcca3 <|
  consChunk 288 0x7ffffffffffffd6f6c4d73e8800000000000041d7a4988e27ffffffffffffd492736999e <|
  consChunk 288 0x7ffffffffffffba4ecb16da180000000000000678a8cf0427ffffffffffffdebb8d897a7 <|
  consChunk 288 0x8000000354d63a1808272d4a80000001d7a51aba910d65f37fffffffffffff30b804edb0 <|
  consChunk 288 0x8000000093b2927657425981800000006c352978db83af1d80000001684f3eae6dbdd605 <|
  consChunk 288 0x80000000038b09907d7f08c08000000034166a6145c1fe7a800000002cdd2c2a4ce48b64 <|
  consChunk 288 0x80000000096a2f38ffdc4de78000000010c11f4300b5ba0a80000000140b1cdee7259caa <|
  consChunk 288 0x8000000001c5987c8aefd5888000000006b512e92557aef1800000000060f22ecfac2034 <|
  consChunk 288 0x800000000247a75cac847eaf80000000008ecdca4d188aad8000000004120d70d253b173 <|
  consChunk 288 0x8000000002122cc4e24a59838000000000c3b1365f5bea2d80000000009b1c15334bfe32 <|
  consChunk 288 0x80000000001969c8782df3448000000000f48c6803c5e2ba8000000000a3dadbe9075af1 <|
  consChunk 288 0x8000000000001b506c9e34fb800000000015fce6e47af451800000000124c3c5fc721e6e <|
  0x800000000008bb9dda79fc038000000000083b09be74b4f880000000000000049aa8f315

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5011` pass. -/
theorem node5011_first : firstCheck 5011 node5011 = true := by
  cega

/-- The fields `13` to `24` of the node `5011` pass. -/
theorem node5011_second : fieldsCheck 13 12 5011 node5011 = true := by
  cega

/-- The stored value of the node `5012`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5012 : ℕ :=
  consChunk 288 0x80000000000017ed0ed7a1f6800000000000a587b29ebf0d7fffffffffff56f26ea6658e <|
  consChunk 288 0x8000000000000b21010c74807fffffffffffd91091107baa7fffffffffffdff8a3c0b53b <|
  consChunk 288 0x7ffffffffffff9b96038cb3780000000000006fc7169a3a37fffffffffffe60499c84f61 <|
  consChunk 288 0x80000000000001ed7ae510027ffffffffffffcd27d66a93a80000000000010e0fbef95b5 <|
  consChunk 288 0x7ffffffffffffd113b5cc9757ffffffffffffc0c724ac3228000000000000a8ea9442703 <|
  consChunk 288 0x7ffffffffffffcaeef66b076800000000000048486a0d7258000000000000255920e1162 <|
  consChunk 288 0x7ffffffffffffdb45166e30180000000000003b77f785de47ffffffffffffd625d781ac7 <|
  consChunk 288 0x7ffffffffffffbfbe1d2c5e18000000000000052fa59c5b27ffffffffffffded29f72526 <|
  consChunk 288 0x80000002c41b7de856f83ffd800000018d3cb6bc104067a27fffffffffffff37a3cd29c1 <|
  consChunk 288 0x800000007d3cc6f09fd82e68800000005921bec1f71675cf80000001309d348aa9a0f58f <|
  consChunk 288 0x8000000002d3791efd3ef63a800000002c7f7cf4b874605a8000000024cbf2e9fd725308 <|
  consChunk 288 0x8000000007ccb7682ced1785800000000e480cf181f88f2f80000000107d8e4018e02a6c <|
  consChunk 288 0x80000000017775d95bafba798000000005d4539a76e0b64b80000000004e4d81a4f1011d <|
  consChunk 288 0x8000000001e458b644ffce03800000000082a281f354be6e800000000358e6d504c3565f <|
  consChunk 288 0x8000000001ba1491247e459a8000000000a2a2ebb16b353980000000008c13c8958369cb <|
  consChunk 288 0x80000000001997968857da3d8000000000cb08a54cc87279800000000092bb0c0c4e9065 <|
  consChunk 288 0x8000000000001a537a410de880000000001573856123b1da8000000000f7f3f350829fb5 <|
  0x800000000007f407f6d081778000000000079867e33108a780000000000000047c5d7f72

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5012` pass. -/
theorem node5012_first : firstCheck 5012 node5012 = true := by
  cega

/-- The fields `13` to `24` of the node `5012` pass. -/
theorem node5012_second : fieldsCheck 13 12 5012 node5012 = true := by
  cega

/-- The stored value of the node `5013`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5013 : ℕ :=
  consChunk 288 0x800000000000162ea6bb55248000000000009f604895fdfe7fffffffffff5daa8d2c5daf <|
  consChunk 288 0x8000000000000adc2fe27ec57fffffffffffdb1c28b49e587fffffffffffe0f77565bc7a <|
  consChunk 288 0x7ffffffffffff9f58b23904080000000000006e6d18697057fffffffffffe764ff74e019 <|
  consChunk 288 0x8000000000000224572f6f917ffffffffffffd207ce3279b800000000000102269fb78eb <|
  consChunk 288 0x7ffffffffffffd54ecd0ad7c7ffffffffffffc297cc27f078000000000000a0c803e480f <|
  consChunk 288 0x7ffffffffffffccc455e17b6800000000000046d55ef175e800000000000021a79d6e3dd <|
  consChunk 288 0x7ffffffffffffdef13a92efa80000000000003659390f7717ffffffffffffd737b19058d <|
  consChunk 288 0x7ffffffffffffc44b87c49f7800000000000003fe434745a7ffffffffffffde72d94a0f8 <|
  consChunk 288 0x80000002486e2073c1758dd7800000014ccc0c43c9410b9d7fffffffffffff3f69c885b0 <|
  consChunk 288 0x8000000069c14bd5b70afd7d8000000048f334c03f7734f180000001007887d2028bf999 <|
  consChunk 288 0x80000000023bf099defdd45d8000000025e02f60edd92f33800000001dfa938d729b4607 <|
  consChunk 288 0x80000000066b34765f31a621800000000c2171c72a570d23800000000d7a8b24d7100db6 <|
  consChunk 288 0x8000000001352838221e1bea80000000050d85af8326d3958000000000401fe199f4f888 <|
  consChunk 288 0x8000000001900778d143df7f8000000000770f166613f1e78000000002bb5ea1dcf75c4b <|
  consChunk 288 0x80000000016e1e48418af9938000000000868efa637c2c4580000000007e5fd15ea9cfac <|
  consChunk 288 0x8000000000199f9c2d51a4d08000000000a7e183f32cbbe6800000000082dcb29901caa2 <|
  consChunk 288 0x800000000000195bdae99455800000000014da2e974b931f8000000000d0d8952ca414ab <|
  0x80000000000738af7a4eb3ec800000000006fe74bc92004080000000000000045eb1df97

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5013` pass. -/
theorem node5013_first : firstCheck 5013 node5013 = true := by
  cega

/-- The fields `13` to `24` of the node `5013` pass. -/
theorem node5013_second : fieldsCheck 13 12 5013 node5013 = true := by
  cega

/-- The stored value of the node `5014`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5014 : ℕ :=
  consChunk 288 0x8000000000001510a8516f8b8000000000009a3b32c840db7fffffffffff638a37ee70d8 <|
  consChunk 288 0x8000000000000ac9b87466a77fffffffffffdcba47e6d55c7fffffffffffe1a4adf8012b <|
  consChunk 288 0x7ffffffffffffa0d8a0d75d680000000000006dd1b4410287fffffffffffe8837acebe2a <|
  consChunk 288 0x800000000000025870065ec67ffffffffffffd50d5d0f94d8000000000000f8638b0d77f <|
  consChunk 288 0x7ffffffffffffd83d94fbd3f7ffffffffffffc3cb9f0475580000000000009a024922224 <|
  consChunk 288 0x7ffffffffffffce513a67da68000000000000460472a814080000000000001e7aa2b848e <|
  consChunk 288 0x7ffffffffffffe20fb625791800000000000032416f3a0597ffffffffffffd7e8bc8ff10 <|
  consChunk 288 0x7ffffffffffffc81d3e1aa90800000000000002e8a5af4a77ffffffffffffddc0bb1f92d <|
  consChunk 288 0x80000001df7a08065f97e30980000001155f29e3bfe7f1657fffffffffffff47f4f2e3e1 <|
  consChunk 288 0x8000000058f3824cee61bd9d800000003b5249c033043a4680000000d7166f17cbf6ba3b <|
  consChunk 288 0x8000000001c00b1b656bc87a800000002020e85acf85070c8000000018424abcbe16ac18 <|
  consChunk 288 0x80000000053f230c2c2cd1f2800000000a45192c8f0ebe24800000000af1aabb10a6b9bb <|
  consChunk 288 0x8000000000fd41e9a281806080000000045e82b9f0f1151a8000000000357e6ceb3980e4 <|
  consChunk 288 0x800000000148e16acab219d780000000006c2229f8df487280000000023661410502596f <|
  consChunk 288 0x80000000012d19eae482bf2f80000000006ed9cc0d30127f800000000071ed8a9e45e2e2 <|
  consChunk 288 0x800000000019804eba933e9e80000000008a4975b657196580000000007442bf0ea75399 <|
  consChunk 288 0x8000000000001869d856fbf580000000001433cc1654b1098000000000aef0a0d15f8bfa <|
  0x8000000000068988ae6b4f878000000000067634d5ad2389800000000000000441a9a862

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5014` pass. -/
theorem node5014_first : firstCheck 5014 node5014 = true := by
  cega

/-- The fields `13` to `24` of the node `5014` pass. -/
theorem node5014_second : fieldsCheck 13 12 5014 node5014 = true := by
  cega

/-- The stored value of the node `5015`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5015 : ℕ :=
  consChunk 288 0x800000000000146e3f0e2a7880000000000095dcbde31bb47fffffffffff68bbfbe46927 <|
  consChunk 288 0x8000000000000adb2f57e1a77fffffffffffde0223e35fb57fffffffffffe216319a02aa <|
  consChunk 288 0x7ffffffffffffa0b18ad713980000000000006db0d6191f37fffffffffffe96d5840f8ec <|
  consChunk 288 0x80000000000002887e42c2e57ffffffffffffd6a5ba145348000000000000f05119a9521 <|
  consChunk 288 0x7ffffffffffffda2ab6cd2407ffffffffffffc48de7007508000000000000945653d9841 <|
  consChunk 288 0x7ffffffffffffcfa34e5df82800000000000045a5c420e1980000000000001bc284761ad <|
  consChunk 288 0x7ffffffffffffe4b3aa965ee80000000000002efde3ca5757ffffffffffffd8547aa65d4 <|
  consChunk 288 0x7ffffffffffffcb54db46472800000000000001f13722f9c7ffffffffffffdcda9cb31fd <|
  consChunk 288 0x80000001870626aa832d903280000000e605959cca5d5b8f7fffffffffffff512bde2be3 <|
  consChunk 288 0x800000004a89625f69bc4394800000002feccf38ed25405e80000000b3b4f7ef727a424d <|
  consChunk 288 0x80000000015bc0423b93fc94800000001b2aa1f81422ad6180000000137ecec77ee31d61 <|
  consChunk 288 0x80000000044244d8b674058d8000000008ab155ab53861cc8000000008d37ec4611adc09 <|
  consChunk 288 0x8000000000ce6d9989f04f8b8000000003c52457ce0216ac80000000002da21be1a82bee <|
  consChunk 288 0x80000000010d346807bc3a6e800000000061e57ed8e501cc8000000001c6fdc8fea1c371 <|
  consChunk 288 0x8000000000f5dcbd2bfaf86a80000000005af2e694d1761b800000000066a8ec2d1dbc9d <|
  consChunk 288 0x8000000000193a254957fad280000000007182fe61f67ffa800000000066ea2bf5561e4c <|
  consChunk 288 0x800000000000177db4cb4ce08000000000138337cb3061e9800000000091bb2c15c4ee06 <|
  0x800000000005e66cc7687b66800000000005f6240e18ab2a800000000000000425487bd1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5015` pass. -/
theorem node5015_first : firstCheck 5015 node5015 = true := by
  cega

/-- The fields `13` to `24` of the node `5015` pass. -/
theorem node5015_second : fieldsCheck 13 12 5015 node5015 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
