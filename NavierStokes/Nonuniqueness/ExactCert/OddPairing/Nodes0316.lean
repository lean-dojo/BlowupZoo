/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0304
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2528` to `2535` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2528` to `2535`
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

* `node2528` to `node2535`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2528_first`, `_second` to `node2535_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2528`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2528 : ℕ :=
  consChunk 288 0x7ffffffffffffff72000a36b7fffffffffffffefd5dbe2ca80000000000000052dd975e6 <|
  consChunk 288 0x7ffffffffffffffb3db0b84680000000000000051ac774f780000000000000076384d658 <|
  consChunk 288 0x8000000000000002dbfd1c0d7ffffffffffffffe6d62bd598000000000000002fbff3a18 <|
  consChunk 288 0x7fffffffffffffff47213d0f8000000000000001b9299b757ffffffffffffffe19596194 <|
  consChunk 288 0x80000000000000012a8bccd78000000000000000d2c6352c7ffffffffffffffef49dfe3a <|
  consChunk 288 0x8000000000000000532f181f7fffffffffffffff26b494eb7fffffffffffffffdc0ba23e <|
  consChunk 288 0x80000000000000002bc2546c7fffffffffffffff510cbd3180000000000000009a41d37d <|
  consChunk 288 0x80000000000000008195b74f80000000000000001613dfd080000000000000009a4215dc <|
  consChunk 288 0x80000000001e82d1e847081b80000000006160d39bbb41e77ffffffffffffffffc5efe07 <|
  consChunk 288 0x800000000002d78d5383ccdd800000000005b75ff9a05e6a80000000000839c17d2cdf0a <|
  consChunk 288 0x8000000000004daa003a537a800000000000f745b7d7cc9e8000000000025195685bc0e9 <|
  consChunk 288 0x8000000000004c83a936a0da80000000000065918f5fe9cc800000000000d631f0ea2506 <|
  consChunk 288 0x80000000000012675821ef828000000000001ef8aaebef2f8000000000000e948ad1c875 <|
  consChunk 288 0x800000000000141cfd376ce0800000000000008656e0c16580000000000022f0564fbc35 <|
  consChunk 288 0x8000000000000c13dd5ae29a80000000000009c59fba5d2180000000000003148950a29b <|
  consChunk 288 0x800000000000003844574dba8000000000000a24cf7c85c580000000000000c4fad36dfe <|
  consChunk 288 0x80000000000000002e5a7433800000000000000363c8e23a80000000000006b116c95237 <|
  0x80000000000088eb4745274c80000000000022f2abeaec79800000000000000018c6c495

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2528` pass. -/
theorem node2528_first : firstCheck 2528 node2528 = true := by
  cega

/-- The fields `13` to `24` of the node `2528` pass. -/
theorem node2528_second : fieldsCheck 13 12 2528 node2528 = true := by
  cega

/-- The stored value of the node `2529`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2529 : ℕ :=
  consChunk 288 0x7ffffffffffffff6ff54b5f17fffffffffffffef9a2fce07800000000000000541e3234a <|
  consChunk 288 0x7ffffffffffffffb2bf639d180000000000000052da1f7a980000000000000077eeac0a6 <|
  consChunk 288 0x8000000000000002e6acdb537ffffffffffffffe6769cff680000000000000030706a56b <|
  consChunk 288 0x7fffffffffffffff445b5c898000000000000001bfa171767ffffffffffffffe1241d679 <|
  consChunk 288 0x80000000000000012ef6666a8000000000000000d5c8e70c7ffffffffffffffef0bd6f72 <|
  consChunk 288 0x800000000000000054684fc77fffffffffffffff238e3b6e7fffffffffffffffdb96fc14 <|
  consChunk 288 0x80000000000000002c5cfa717fffffffffffffff4e70844c80000000000000009c725afd <|
  consChunk 288 0x800000000000000083790b7b80000000000000001659e70880000000000000009c7a84db <|
  consChunk 288 0x80000000001eee4dc5c143e08000000000620660ce2d89dd7ffffffffffffffffc5cca24 <|
  consChunk 288 0x800000000002e20efff6967a800000000005cc65f84f5a3780000000000857d26524a47d <|
  consChunk 288 0x8000000000004ebd6ff13469800000000000fae1d394f5ef8000000000025a32826c1c06 <|
  consChunk 288 0x8000000000004da4524c79978000000000006710f83f357e800000000000d953a6655549 <|
  consChunk 288 0x80000000000012a9d498e3b68000000000001f6ebc32af5d8000000000000ecd0ba7a058 <|
  consChunk 288 0x80000000000014681f14db1f8000000000000087ed96ad82800000000000237542c8461b <|
  consChunk 288 0x8000000000000c424fe9ed6f80000000000009e8c66291ad8000000000000320f6b4e5e6 <|
  consChunk 288 0x8000000000000038dd8f153a8000000000000a4a96c6b92280000000000000c773e28a93 <|
  consChunk 288 0x80000000000000002f0f2e1a80000000000000036aa5aff180000000000006c9dcbc628d <|
  0x8000000000008935740cfd4980000000000023175e49be2f800000000000000018dcdace

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2529` pass. -/
theorem node2529_first : firstCheck 2529 node2529 = true := by
  cega

/-- The fields `13` to `24` of the node `2529` pass. -/
theorem node2529_second : fieldsCheck 13 12 2529 node2529 = true := by
  cega

/-- The stored value of the node `2530`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2530 : ℕ :=
  consChunk 288 0x7ffffffffffffff6de0d6ea67fffffffffffffef5d89420a8000000000000005565de5b5 <|
  consChunk 288 0x7ffffffffffffffb19db1096800000000000000540e1f06880000000000000079ad73583 <|
  consChunk 288 0x8000000000000002f19f1caa7ffffffffffffffe61508b7d80000000000000031252e26f <|
  consChunk 288 0x7fffffffffffffff417e6fe38000000000000001c644d9807ffffffffffffffe0af7ee95 <|
  consChunk 288 0x8000000000000001337fefad8000000000000000d8d5093a7ffffffffffffffeecbdc039 <|
  consChunk 288 0x800000000000000055b14a317fffffffffffffff2054baa47fffffffffffffffdb281070 <|
  consChunk 288 0x80000000000000002cf368aa7fffffffffffffff4bc07b8f80000000000000009ea994d8 <|
  consChunk 288 0x8000000000000000856595978000000000000000169a722880000000000000009ec01e94 <|
  consChunk 288 0x80000000001f5bc8d7a9943d800000000062ad6b73d86fbe7ffffffffffffffffc5fe892 <|
  consChunk 288 0x800000000002ecdd2783b023800000000005e1f0ce8cfa50800000000008769b5ecff133 <|
  consChunk 288 0x8000000000004fd8444427c9800000000000fe9e4ea80c0b800000000002630f9a8663a0 <|
  consChunk 288 0x8000000000004ed042ee76c380000000000068a02dd5dcaf800000000000dc916b831563 <|
  consChunk 288 0x80000000000012ed0ee4bf2a8000000000001fea7c26413b8000000000000f08548cd953 <|
  consChunk 288 0x80000000000014b5c81efc5e800000000000008953f3a46080000000000023ff9ee40686 <|
  consChunk 288 0x8000000000000c72da7388628000000000000a0c4ecdb5cc800000000000032e66f00a3a <|
  consChunk 288 0x80000000000000395aadbb768000000000000a719ac3fee780000000000000c9be7a106b <|
  consChunk 288 0x80000000000000002fc6910e80000000000000036d65537a80000000000006e33eb48e2d <|
  0x800000000000897fbe63ef90800000000000233c31c041ab800000000000000018f30342

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2530` pass. -/
theorem node2530_first : firstCheck 2530 node2530 = true := by
  cega

/-- The fields `13` to `24` of the node `2530` pass. -/
theorem node2530_second : fieldsCheck 13 12 2530 node2530 = true := by
  cega

/-- The stored value of the node `2531`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2531 : ℕ :=
  consChunk 288 0x7ffffffffffffff6bc424f3d7fffffffffffffef1fff01fa80000000000000056b32e7a4 <|
  consChunk 288 0x7ffffffffffffffb07722f5e8000000000000005547361748000000000000007b734f6d2 <|
  consChunk 288 0x8000000000000002fcc3e8537ffffffffffffffe5b1ccd2380000000000000031dd2f05c <|
  consChunk 288 0x7fffffffffffffff3e91a90d8000000000000001cd08683e7ffffffffffffffe0389d250 <|
  consChunk 288 0x8000000000000001382011d58000000000000000dbeb1fc47ffffffffffffffee8a8c5b5 <|
  consChunk 288 0x80000000000000005703a04e7fffffffffffffff1d0c9b707fffffffffffffffdabaf2fd <|
  consChunk 288 0x80000000000000002d8918a97fffffffffffffff49025c708000000000000000a0e7e9ad <|
  consChunk 288 0x80000000000000008759e766800000000000000016d8fed48000000000000000a10fd400 <|
  consChunk 288 0x80000000001fcaf35f1cc59980000000006355d6c555b5e47ffffffffffffffffc6580b8 <|
  consChunk 288 0x800000000002f7e2aab6e840800000000005f7e04fdaa57180000000000895f1f1701524 <|
  consChunk 288 0x80000000000050f896f472008000000000010270b5ef9ee48000000000026c1a8c67536a <|
  consChunk 288 0x800000000000500398e93d9f8000000000006a39a5efb448800000000000dfe222e097eb <|
  consChunk 288 0x800000000000133119f0fe768000000000002069cbc5300b8000000000000f45577da26a <|
  consChunk 288 0x80000000000015052cdae989800000000000008aa6580df0800000000000248d81c2a2a5 <|
  consChunk 288 0x8000000000000ca4b8a729bc8000000000000a30442c2a3f800000000000033c6c0d5c05 <|
  consChunk 288 0x8000000000000039cc27e4458000000000000a9979fff47380000000000000cbf7f8ef84 <|
  consChunk 288 0x80000000000000003080a72780000000000000036e9c64f180000000000006fd171cd268 <|
  0x80000000000089ca208ff9878000000000002361236ead31800000000000000019094038

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2531` pass. -/
theorem node2531_first : firstCheck 2531 node2531 = true := by
  cega

/-- The fields `13` to `24` of the node `2531` pass. -/
theorem node2531_second : fieldsCheck 13 12 2531 node2531 = true := by
  cega

/-- The stored value of the node `2532`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2532 : ℕ :=
  consChunk 288 0x7ffffffffffffff69a0fe0c67fffffffffffffeee1acfc6080000000000000058046937c <|
  consChunk 288 0x7ffffffffffffffaf4d28e5c8000000000000005683e0f718000000000000007d3ea3414 <|
  consChunk 288 0x80000000000000030807e9f97ffffffffffffffe54d5b48980000000000000032972393e <|
  consChunk 288 0x7fffffffffffffff3b9db78b8000000000000001d3de497a7ffffffffffffffdfc08a309 <|
  consChunk 288 0x80000000000000013cccb4c28000000000000000df0bc7757ffffffffffffffee48a64d1 <|
  consChunk 288 0x8000000000000000585795937fffffffffffffff19bb5b007fffffffffffffffda4ae880 <|
  consChunk 288 0x80000000000000002e223c4d7fffffffffffffff463d13668000000000000000a32dd73f <|
  consChunk 288 0x80000000000000008954478980000000000000001719c36d8000000000000000a365f0c9 <|
  consChunk 288 0x8000000000203b6b78adf50f800000000063ff78579d0ed97ffffffffffffffffc6a20ad <|
  consChunk 288 0x80000000000303058307efc98000000000060e0d00f7d553800000000008b5a1af3fb683 <|
  consChunk 288 0x800000000000521c0df6564f800000000001064c2dd328da800000000002753d1632d333 <|
  consChunk 288 0x80000000000051398f40c7918000000000006bd68d2dc1c6800000000000e33a9e2905eb <|
  consChunk 288 0x80000000000013760c5f53c080000000000020ea0cdc35df8000000000000f82c8fc1ad3 <|
  consChunk 288 0x8000000000001555530b5c5b800000000000008c06f98f6f800000000000251c9338c0d8 <|
  consChunk 288 0x8000000000000cd6f987284a8000000000000a54b3e6e78c800000000000034a7d5278c5 <|
  consChunk 288 0x800000000000003a458235f58000000000000ac1bc806b4d80000000000000ce43bb4a38 <|
  consChunk 288 0x8000000000000000313d7aab8000000000000003711b88e78000000000000717380b4962 <|
  0x8000000000008a14991da270800000000000238632aefd708000000000000000191f926e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2532` pass. -/
theorem node2532_first : firstCheck 2532 node2532 = true := by
  cega

/-- The fields `13` to `24` of the node `2532` pass. -/
theorem node2532_second : fieldsCheck 13 12 2532 node2532 = true := by
  cega

/-- The stored value of the node `2533`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2533 : ℕ :=
  consChunk 288 0x7ffffffffffffff6779135d47fffffffffffffeea2ada9288000000000000005957ec24b <|
  consChunk 288 0x7ffffffffffffffae21203fd80000000000000057c2aef728000000000000007f0de6720 <|
  consChunk 288 0x80000000000000031358bc307ffffffffffffffe4e8208358000000000000003351d2275 <|
  consChunk 288 0x7fffffffffffffff38aaded58000000000000001dab94fc87ffffffffffffffdf484b338 <|
  consChunk 288 0x8000000000000001417c3ab78000000000000000e2379b257ffffffffffffffee06df53d <|
  consChunk 288 0x800000000000000059a5c7fe7fffffffffffffff166632897fffffffffffffffd9d36ca4 <|
  consChunk 288 0x80000000000000002ec2d6887fffffffffffffff437738ac8000000000000000a57bda62 <|
  consChunk 288 0x80000000000000008b53161880000000000000001760c5d98000000000000000a5beee18 <|
  consChunk 288 0x800000000020acd32b039192800000000064aa21b598a6c97ffffffffffffffffc6a7c97 <|
  consChunk 288 0x8000000000030e2c710fbd308000000000062450c53442ba800000000008d577bdc959eb <|
  consChunk 288 0x80000000000053405f8c27ff8000000000010a243c1c63808000000000027e61b45d50c8 <|
  consChunk 288 0x800000000000526d86c6fe6b8000000000006d7040ce1912800000000000e6900b907bb1 <|
  consChunk 288 0x80000000000013bbfc238a498000000000002168b27f5c078000000000000fbf677dbbc3 <|
  consChunk 288 0x80000000000015a547ea7160800000000000008d96605dee80000000000025aa8dbc5312 <|
  consChunk 288 0x8000000000000d08b36c192f8000000000000a79aaeb5a408000000000000358146fcb45 <|
  consChunk 288 0x800000000000003ad901fa608000000000000ae9edae739680000000000000d0c3631e3b <|
  consChunk 288 0x800000000000000031fd160f8000000000000003774506148000000000000731753502a8 <|
  0x8000000000008a5f388c23c180000000000023ab67a388a780000000000000001935f45f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2533` pass. -/
theorem node2533_first : firstCheck 2533 node2533 = true := by
  cega

/-- The fields `13` to `24` of the node `2533` pass. -/
theorem node2533_second : fieldsCheck 13 12 2533 node2533 = true := by
  cega

/-- The stored value of the node `2534`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2534 : ℕ :=
  consChunk 288 0x7ffffffffffffff654d9a61e7fffffffffffffee63139f988000000000000005aac8b14e <|
  consChunk 288 0x7ffffffffffffffacf4049ca8000000000000005902966a980000000000000080dfffebf <|
  consChunk 288 0x80000000000000031ea90f9a7ffffffffffffffe4826a785800000000000000340c57716 <|
  consChunk 288 0x7fffffffffffffff35bf1d598000000000000001e18feb1f7ffffffffffffffded09ddec <|
  consChunk 288 0x80000000000000014627a98f8000000000000000e56f192f7ffffffffffffffedc5bb9be <|
  consChunk 288 0x80000000000000005ae8d2717fffffffffffffff1310e9657fffffffffffffffd9512f7c <|
  consChunk 288 0x80000000000000002f6ddb247fffffffffffffff40b595c48000000000000000a7d258d7 <|
  consChunk 288 0x80000000000000008d552d1e800000000000000017b0f9948000000000000000a8183e6c <|
  consChunk 288 0x8000000000211ee603b7735880000000006555ab10b56fa97ffffffffffffffffc64286d <|
  consChunk 288 0x8000000000031944a19c05228000000000063a8f6f5f777a800000000008f54e451572fa <|
  consChunk 288 0x8000000000005463d5d61bbd8000000000010def8fdff299800000000002877871ba0b42 <|
  consChunk 288 0x800000000000539c0e204f188000000000006f01c9455db2800000000000e9da5fe399a3 <|
  consChunk 288 0x8000000000001402fa3beec280000000000021e3d2a180098000000000000ffa43346924 <|
  consChunk 288 0x80000000000015f456368a2f800000000000008f6c8c4da58000000000002635c02ca35b <|
  consChunk 288 0x8000000000000d393824ff5f8000000000000a9f330f79ad8000000000000364cbb62aae <|
  consChunk 288 0x800000000000003b93e3760b8000000000000b11b636ceca80000000000000d38fb3c1ac <|
  consChunk 288 0x800000000000000032bf83f7800000000000000382ada4c7800000000000074badc6e890 <|
  0x8000000000008aaa2079d4c880000000000023d0d61422358000000000000000194c584d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2534` pass. -/
theorem node2534_first : firstCheck 2534 node2534 = true := by
  cega

/-- The fields `13` to `24` of the node `2534` pass. -/
theorem node2534_second : fieldsCheck 13 12 2534 node2534 = true := by
  cega

/-- The stored value of the node `2535`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2535 : ℕ :=
  consChunk 288 0x7ffffffffffffff631f024817fffffffffffffee22e4cd628000000000000005c01d6e9c <|
  consChunk 288 0x7ffffffffffffffabc6345e98000000000000005a433342180000000000000082b48980f <|
  consChunk 288 0x800000000000000329f3c3e87ffffffffffffffe41c5619d80000000000000034c65b390 <|
  consChunk 288 0x7fffffffffffffff32dccc238000000000000001e85e5f6f7ffffffffffffffde59ccb94 <|
  consChunk 288 0x80000000000000014acc47d18000000000000000e8b28ed47ffffffffffffffed856fc3d <|
  consChunk 288 0x80000000000000005c1e85647fffffffffffffff0fbcf3ec7fffffffffffffffd8c2d2f1 <|
  consChunk 288 0x8000000000000000302486d57fffffffffffffff3dfa0b088000000000000000aa318ff8 <|
  consChunk 288 0x80000000000000008f5a27c98000000000000000180b96c18000000000000000aa70e5c3 <|
  consChunk 288 0x800000000021918986555f2f80000000006601fcb539195e7ffffffffffffffffc56234c <|
  consChunk 288 0x80000000000324460bf4c32880000000000650bd554671a7800000000009151545296f29 <|
  consChunk 288 0x8000000000005585b4c215b280000000000111aa29c7774a800000000002907a9c00e8fd <|
  consChunk 288 0x80000000000054c3ae2329b080000000000070890108a93c800000000000ed1633d1f780 <|
  consChunk 288 0x800000000000144b0f82fb68800000000000225a97f4f3978000000000001032f5f8d3a5 <|
  consChunk 288 0x8000000000001642302ff3838000000000000091940882c580000000000026bd725e945b <|
  consChunk 288 0x8000000000000d683d7d61c88000000000000ac551320c2d80000000000003707634f3ad <|
  consChunk 288 0x800000000000003c7bbbf0668000000000000b38f0447e4180000000000000d6b36240bc <|
  consChunk 288 0x80000000000000003384cf33800000000000000393fdfe128000000000000765d4132571 <|
  0x8000000000008af55ba5f57d80000000000023f684582b3380000000000000001962ba30

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2535` pass. -/
theorem node2535_first : firstCheck 2535 node2535 = true := by
  cega

/-- The fields `13` to `24` of the node `2535` pass. -/
theorem node2535_second : fieldsCheck 13 12 2535 node2535 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
