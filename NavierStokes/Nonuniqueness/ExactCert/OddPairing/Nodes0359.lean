/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0347
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2872` to `2879` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2872` to `2879`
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

* `node2872` to `node2879`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2872_first`, `_second` to `node2879_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2872`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2872 : ℕ :=
  consChunk 288 0x7ffffffffffffdb64bf2eaab7ffffffffffffa5fcd0e3ee2800000000000015bf9ff4548 <|
  consChunk 288 0x7ffffffffffffe524344c34c8000000000000149746b015980000000000002998c184766 <|
  consChunk 288 0x80000000000000ecdb0e3b307fffffffffffff2bfad5966180000000000000a93d2f5f33 <|
  consChunk 288 0x7fffffffffffff82b753e1a48000000000000078d3edeb6b7fffffffffffff7627887645 <|
  consChunk 288 0x8000000000000068d2215eb4800000000000004b5d6cb8ce7fffffffffffffd9cb9dcf4e <|
  consChunk 288 0x7ffffffffffffffabf4b02d07fffffffffffffb739c331778000000000000014fd9d35ee <|
  consChunk 288 0x800000000000000332f073eb7fffffffffffffbd17cdac24800000000000002ef1a8835e <|
  consChunk 288 0x800000000000002c53b792608000000000000016d56bd6808000000000000029324918aa <|
  consChunk 288 0x8000000009c8c8b38f91e74e80000000058de7e5fb1c979b800000000000000e3b5fb1db <|
  consChunk 288 0x80000000010184c9d97370f38000000001ce375599e780bd8000000002cdc5e604fa6e58 <|
  consChunk 288 0x80000000001990c6bf7e736480000000005b9f1b1264e75e8000000000b9d8ff00db7a06 <|
  consChunk 288 0x8000000000170d93248920c3800000000024e27ceaaaa72f8000000000428c598faa1e79 <|
  consChunk 288 0x80000000000604d019177c9480000000000e2a9046277d95800000000006dd9b49ea422a <|
  consChunk 288 0x80000000000777014443b96f800000000000fbb79d5ffa97800000000009aa7bcf3297c5 <|
  consChunk 288 0x8000000000033e8f89c8f63a80000000000324941118b4bd8000000000025a365c4806e1 <|
  consChunk 288 0x8000000000007268d7d8c7e480000000000436324589522e8000000000007fddc75d4d73 <|
  consChunk 288 0x800000000000003bd4a677ed80000000000098717808ebbc800000000001bfc86d8d6638 <|
  0x8000000000015d66b2883b47800000000000e3c58d3a6a9e80000000000000004efbceb7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2872` pass. -/
theorem node2872_first : firstCheck 2872 node2872 = true := by
  cega

/-- The fields `13` to `24` of the node `2872` pass. -/
theorem node2872_second : fieldsCheck 13 12 2872 node2872 = true := by
  cega

/-- The stored value of the node `2873`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2873 : ℕ :=
  consChunk 288 0x7ffffffffffffdb3000ac6237ffffffffffffa5191ef010d800000000000015ce38dcc95 <|
  consChunk 288 0x7ffffffffffffe4de6d4d8b5800000000000014b28c40d0480000000000002a08096d686 <|
  consChunk 288 0x80000000000000eedb46bda27fffffffffffff29199bd30580000000000000a9e85591df <|
  consChunk 288 0x7fffffffffffff805795fe7580000000000000792ed2ff6a7fffffffffffff74e39b7169 <|
  consChunk 288 0x800000000000006976e106e3800000000000004c467004967fffffffffffffd9e3e4b3d5 <|
  consChunk 288 0x7ffffffffffffffa6d1780517fffffffffffffb649afda808000000000000015d33f3349 <|
  consChunk 288 0x8000000000000002bbc8a8847fffffffffffffbcbb8eb959800000000000002f7eb9b863 <|
  consChunk 288 0x800000000000002c8c3a9d698000000000000017739657cd8000000000000029b682e4db <|
  consChunk 288 0x8000000009ec16a2b8704fce80000000059d8ec4a27c3f46800000000000000e92708222 <|
  consChunk 288 0x800000000105bddde07f28b08000000001d457adde39ba258000000002d94955ca1c8705 <|
  consChunk 288 0x800000000019dcfd38709ed380000000005d3113775741cd8000000000bc43bc6dc258c4 <|
  consChunk 288 0x800000000017599867c7e56f8000000000257f8000b6184d8000000000436c6b8f7bd3b1 <|
  consChunk 288 0x8000000000061acd72c4ed0880000000000e70509e3ede94800000000006facba9c82161 <|
  consChunk 288 0x80000000000796c653e0b9e4800000000001032e56468fb0800000000009c29bf390777d <|
  consChunk 288 0x80000000000344f5c6f750d98000000000032fd6c68ae5a280000000000266c4fa31931e <|
  consChunk 288 0x800000000000764a46e2c744800000000004494ce2f7c9bd8000000000008415404675d1 <|
  consChunk 288 0x800000000000003d3630d0828000000000009d021b730bfb800000000001c3b76dc4f8b1 <|
  0x8000000000015f1037134f9b800000000000e614e54341db80000000000000004f3142e1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2873` pass. -/
theorem node2873_first : firstCheck 2873 node2873 = true := by
  cega

/-- The fields `13` to `24` of the node `2873` pass. -/
theorem node2873_second : fieldsCheck 13 12 2873 node2873 = true := by
  cega

/-- The stored value of the node `2874`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2874 : ℕ :=
  consChunk 288 0x7ffffffffffffdafd2a34bdd7ffffffffffffa435a53d9fa800000000000015da9166202 <|
  consChunk 288 0x7ffffffffffffe4988cc3222800000000000014cca437ab880000000000002a779a069f1 <|
  consChunk 288 0x80000000000000f0d810a2f57fffffffffffff2630701fbf80000000000000aa882468ed <|
  consChunk 288 0x7fffffffffffff7deb8d9420800000000000007980b3ae0b7fffffffffffff73a0a4fdb7 <|
  consChunk 288 0x800000000000006a1708b47f800000000000004d310718807fffffffffffffda00ae0b2f <|
  consChunk 288 0x7ffffffffffffffa18f7ce1a7fffffffffffffb5575461878000000000000016aff27fb7 <|
  consChunk 288 0x80000000000000023e3096ab7fffffffffffffbc6351b1c880000000000000300d2327d1 <|
  consChunk 288 0x800000000000002cc1f8703b80000000000000181617b718800000000000002a3c4a66b2 <|
  consChunk 288 0x800000000a100b379174d0568000000005ad79693176adec800000000000000eebe57cc1 <|
  consChunk 288 0x80000000010a0fb92edbb8288000000001da93c1e715e00a8000000002e50e809f6553aa <|
  consChunk 288 0x80000000001a2a20d77ac7b980000000005ecca05d857c1d8000000000beb9b53652c250 <|
  consChunk 288 0x800000000017a7681713ea4780000000002620212d56666480000000004450f6f0639d9d <|
  consChunk 288 0x8000000000063127f516443880000000000eb7d2e4312e5e8000000000071885a16b3e47 <|
  consChunk 288 0x800000000007b73447382a4a8000000000010adf77a874e5800000000009db372840c1b9 <|
  consChunk 288 0x8000000000034b7befeebba58000000000033b478ebf3a1080000000000273a34afd50b2 <|
  consChunk 288 0x8000000000007a4c2e2ce1878000000000045ccf583588e3800000000000887b26062f20 <|
  consChunk 288 0x800000000000003ea11a6429800000000000a1b41f71d852800000000001c7b76f1f922b <|
  0x80000000000160be50988f16800000000000e86dbdb6991180000000000000004f66a6e9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2874` pass. -/
theorem node2874_first : firstCheck 2874 node2874 = true := by
  cega

/-- The fields `13` to `24` of the node `2874` pass. -/
theorem node2874_second : fieldsCheck 13 12 2874 node2874 = true := by
  cega

/-- The stored value of the node `2875`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2875 : ℕ :=
  consChunk 288 0x7ffffffffffffdacc5229d247ffffffffffffa3527e16324800000000000015e491a6a38 <|
  consChunk 288 0x7ffffffffffffe4529320d10800000000000014e584083e980000000000002ae77064006 <|
  consChunk 288 0x80000000000000f2d166b5ca7fffffffffffff233f2d591a80000000000000ab1c69213a <|
  consChunk 288 0x7fffffffffffff7b72c89dac8000000000000079c963bd6a7fffffffffffff725e7c8a8d <|
  consChunk 288 0x800000000000006ab27fe7cd800000000000004e1d1e58137fffffffffffffda21e6a14b <|
  consChunk 288 0x7ffffffffffffff9c31222667fffffffffffffb4629707118000000000000017940b8d7f <|
  consChunk 288 0x8000000000000001b9ceaf5b7fffffffffffffbc0f3223dd80000000000000309cddfca0 <|
  consChunk 288 0x800000000000002cf4cc61658000000000000018bcf40095800000000000002ac3b87587 <|
  consChunk 288 0x800000000a34ad06b1bc38498000000005bdaa65d187dd24800000000000000f47e490a7 <|
  consChunk 288 0x80000000010e7ba6a0df55ec8000000001e0ed1acca5b4e48000000002f118730374bd59 <|
  consChunk 288 0x80000000001a78407b0108158000000000607252994670478000000000c13baaae8510ac <|
  consChunk 288 0x800000000017f72a7f0ed86f800000000026c4a057d5a0e28000000000453a579967d6d9 <|
  consChunk 288 0x80000000000647e135216f2680000000000f01335d87ae4d80000000000736d282267a92 <|
  consChunk 288 0x800000000007d854cc67746280000000000112cc43d0c949800000000009f45d9bcf775a <|
  consChunk 288 0x800000000003522828b89a1380000000000346e7277ee61d80000000000280d6b757416c <|
  consChunk 288 0x8000000000007e6f14b9be8280000000000470beee06ee848000000000008d10f3c62380 <|
  consChunk 288 0x800000000000004015abd3f1800000000000a68835680135800000000001cbca1850e630 <|
  0x8000000000016270c7a9f3f7800000000000eacfe367ad2c80000000000000004f9c1ca9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2875` pass. -/
theorem node2875_first : firstCheck 2875 node2875 = true := by
  cega

/-- The fields `13` to `24` of the node `2875` pass. -/
theorem node2875_second : fieldsCheck 13 12 2875 node2875 = true := by
  cega

/-- The stored value of the node `2876`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2876 : ℕ :=
  consChunk 288 0x7ffffffffffffda9d97a424e7ffffffffffffa26fcd521c1800000000000015ec194d568 <|
  consChunk 288 0x7ffffffffffffe40c871adbc800000000000014fd1a3ec0280000000000002b57824805b <|
  consChunk 288 0x80000000000000f4c6f175a27fffffffffffff2045cb8df880000000000000aba497fc63 <|
  consChunk 288 0x7fffffffffffff78ecf54115800000000000007a087b5ac97fffffffffffff711d3fd720 <|
  consChunk 288 0x800000000000006b4902d88e800000000000004f0aa2c6e17fffffffffffffda47abeb46 <|
  consChunk 288 0x7ffffffffffffff96b6e75c47fffffffffffffb36b74791480000000000000187fceffaf <|
  consChunk 288 0x80000000000000012e569ae47fffffffffffffbbbf69a02180000000000000312de46169 <|
  consChunk 288 0x800000000000002d2488e7f78000000000000019684046de800000000000002b4cd702d5 <|
  consChunk 288 0x800000000a5a0140b2b5ba688000000005ce23b15a352ca1800000000000000fa6870a83 <|
  consChunk 288 0x800000000113028dfea33a5b8000000001e764ab7f92efd68000000002fd6975d05b9575 <|
  consChunk 288 0x80000000001ac76297c56d6480000000006222883f28e1c48000000000c3ca09eba42684 <|
  consChunk 288 0x80000000001848f68a6c5a3f8000000000276d2214611b8b80000000004628bf3afac756 <|
  consChunk 288 0x8000000000065efb28fcae2780000000000f4c836aaf994c80000000000755b69fd57a49 <|
  consChunk 288 0x800000000007fa2da0d39f128000000000011af68fbb281880000000000a0e172eb4b140 <|
  consChunk 288 0x80000000000358fd5cbe2d2980000000000352b686ca444a8000000000028e623d9e2cde <|
  consChunk 288 0x80000000000082b3db0c94c1800000000004851efc6a866880000000000091d8a7f49e87 <|
  consChunk 288 0x800000000000004194303dbb800000000000ab7f34438ba1800000000001cff0717951ee <|
  0x8000000000016427bc8c76b8800000000000ed3b9d3fa2ae80000000000000004fd19c47

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2876` pass. -/
theorem node2876_first : firstCheck 2876 node2876 = true := by
  cega

/-- The fields `13` to `24` of the node `2876` pass. -/
theorem node2876_second : fieldsCheck 13 12 2876 node2876 = true := by
  cega

/-- The stored value of the node `2877`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2877 : ℕ :=
  consChunk 288 0x7ffffffffffffda7123ac6777ffffffffffffa18dc1bc578800000000000015f0fe8504e <|
  consChunk 288 0x7ffffffffffffe3c676a17df800000000000015134d7404680000000000002bc7bd03202 <|
  consChunk 288 0x80000000000000f6b7f9cb247fffffffffffff1d4465d75080000000000000ac1fbeb64c <|
  consChunk 288 0x7fffffffffffff7659e6fdf2800000000000007a3d4cce237fffffffffffff6fdd5de694 <|
  consChunk 288 0x800000000000006bda1b0a25800000000000004ff98297737fffffffffffffda725386c7 <|
  consChunk 288 0x7ffffffffffffff911f1b48b7fffffffffffffb2720382728000000000000019736ec56b <|
  consChunk 288 0x80000000000000009b8b9b537fffffffffffffbb7454a28a8000000000000031c032444b <|
  consChunk 288 0x800000000000002d50f6bbd4800000000000001a182589a0800000000000002bd79e7e06 <|
  consChunk 288 0x800000000a800b80c9dc9a618000000005dee697a98d92de800000000000001007d71f02 <|
  consChunk 288 0x800000000117a4e7bb3f30a38000000001edfabe6971af7980000000030a02f6c767bae7 <|
  consChunk 288 0x80000000001b178429cf864a800000000063dd663a5119528000000000c664e1d3dded1a <|
  consChunk 288 0x8000000000189ccfdaace76780000000002819ac302cc0778000000000471c3069547ab8 <|
  consChunk 288 0x80000000000676783378739080000000000f99c820c25adf8000000000077530a82b5296 <|
  consChunk 288 0x8000000000081cc00cb860c78000000000012360cda81f2080000000000a28628d0df151 <|
  consChunk 288 0x8000000000035ffae853b5e28000000000035eb6e1bc1b168000000000029c462359162c <|
  consChunk 288 0x800000000000871bc91af77380000000000499f0a7be322880000000000096d4d0c931ed <|
  consChunk 288 0x80000000000000431cf554b7800000000000b09a21b54381800000000001d42ad616121f <|
  0x80000000000165e37afdf6d7800000000000efb16cb5686f800000000000000050070afd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2877` pass. -/
theorem node2877_first : firstCheck 2877 node2877 = true := by
  cega

/-- The fields `13` to `24` of the node `2877` pass. -/
theorem node2877_second : fieldsCheck 13 12 2877 node2877 = true := by
  cega

/-- The stored value of the node `2878`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2878 : ℕ :=
  consChunk 288 0x7ffffffffffffda4728b073c7ffffffffffffa0ac949fd68800000000000015f30e8521b <|
  consChunk 288 0x7ffffffffffffe380767221380000000000001527fcbe5d980000000000002c3805f13cf <|
  consChunk 288 0x80000000000000f8a36e9cf67fffffffffffff1a3b3933d480000000000000ac8c8b1532 <|
  consChunk 288 0x7fffffffffffff73b9939b23800000000000007a66e7b8fd7fffffffffffff6e9f915806 <|
  consChunk 288 0x800000000000006c6521bf2f8000000000000050e9ad329c7fffffffffffffdaa2673381 <|
  consChunk 288 0x7ffffffffffffff8b660633a7fffffffffffffb17673642f800000000000001a6f0b9cba <|
  consChunk 288 0x8000000000000000013f0ab37fffffffffffffbb2e70bdd7800000000000003253c5a441 <|
  consChunk 288 0x800000000000002d79d59584800000000000001accdf8b33800000000000002c63f6e2a1 <|
  consChunk 288 0x800000000aa6cdfbb6a0b5bc8000000005eff3d2910ec43980000000000000106bd0ccea <|
  consChunk 288 0x80000000011c62ca4023769a8000000001f4af08c78b2ef5800000000316e5a488dfb112 <|
  consChunk 288 0x80000000001b6899b4a73ee3800000000065a2dec33896d78000000000c90bee1776d576 <|
  consChunk 288 0x800000000018f2a92fe233b6800000000028ca290b4a472c80000000004814842588cecb <|
  consChunk 288 0x8000000000068e5b1c55d54780000000000fe8fb9eaf57d2800000000007953a31678c3d <|
  consChunk 288 0x80000000000840095b540fc38000000000012c0df85a55b080000000000a43365224f1a3 <|
  consChunk 288 0x800000000003671d0d408a978000000000036ae9a7a298dd800000000002aa803ef9aaec <|
  consChunk 288 0x8000000000008ba8878bc582800000000004af331b1483bb8000000000009c087e8b015e <|
  consChunk 288 0x8000000000000044b04b7aeb800000000000b5da32f537d3800000000001d8790f45b879 <|
  0x80000000000167a49961ad2e800000000000f2323786a52b8000000000000000503c2e05

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2878` pass. -/
theorem node2878_first : firstCheck 2878 node2878 = true := by
  cega

/-- The fields `13` to `24` of the node `2878` pass. -/
theorem node2878_second : fieldsCheck 13 12 2878 node2878 = true := by
  cega

/-- The stored value of the node `2879`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2879 : ℕ :=
  consChunk 288 0x7ffffffffffffda1fe04fdd97ffffffffffff9fcc87975f8800000000000015f20fb2905 <|
  consChunk 288 0x7ffffffffffffe33aa0535268000000000000153b01897d180000000000002ca83c7d134 <|
  consChunk 288 0x80000000000000fa87fc3a6c7fffffffffffff172a9c981680000000000000ace9645787 <|
  consChunk 288 0x7fffffffffffff710c0863af800000000000007a84294a267fffffffffffff6d64cb2e6d <|
  consChunk 288 0x800000000000006ce94bda288000000000000051db12af8e7fffffffffffffdad8960485 <|
  consChunk 288 0x7ffffffffffffff858683ba57fffffffffffffb079052597800000000000001b72babad9 <|
  consChunk 288 0x7fffffffffffffff5f4b35117fffffffffffffbaee5460d28000000000000032e89e53cb <|
  consChunk 288 0x800000000000002d9ede622c800000000000001b86b7cb06800000000000002cf1bc4248 <|
  consChunk 288 0x800000000ace4a064f19331e8000000006014bc68bb06a298000000000000010d265f226 <|
  consChunk 288 0x8000000001213c0e4326bac68000000001fb80e00534fc7b80000000032411b8ac24d803 <|
  consChunk 288 0x80000000001bba92206da4a980000000006772c3827f00278000000000cbbeb4f2caae87 <|
  consChunk 288 0x8000000000194a6aa6cda94a8000000000297e71211c80608000000000491178c2ccd567 <|
  consChunk 288 0x800000000006a6a6f67eaece8000000000103a10dffb76b5800000000007b5c965eb0e56 <|
  consChunk 288 0x8000000000086404394ad64c800000000001350163acd55880000000000a5e83fbf13218 <|
  consChunk 288 0x8000000000036e5e1b0baa388000000000037750722a8c93800000000002b90ccd2fe025 <|
  consChunk 288 0x800000000000905c05bfdb3d800000000004c4e434d61fbb800000000000a1771f05b2f2 <|
  consChunk 288 0x80000000000000464e85dbc7800000000000bb40c4c6f2e5800000000001dcda90ffb724 <|
  0x800000000001696a6f621db6800000000000f4bd447375ea800000000000000050715547

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2879` pass. -/
theorem node2879_first : firstCheck 2879 node2879 = true := by
  cega

/-- The fields `13` to `24` of the node `2879` pass. -/
theorem node2879_second : fieldsCheck 13 12 2879 node2879 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
