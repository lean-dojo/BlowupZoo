/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0455
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3736` to `3743` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3736` to `3743`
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

* `node3736` to `node3743`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3736_first`, `_second` to `node3743_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3736`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3736 : ℕ :=
  consChunk 288 0x7fffffffffffff13884582047ffffffffffffeb26a47fe5e800000000000016fb3036049 <|
  consChunk 288 0x7fffffffffffffc9406c71238000000000000052657de8f28000000000000089db00ffb9 <|
  consChunk 288 0x800000000000001f18bd6a3b7ffffffffffffff3384d1b73800000000000002496cb3472 <|
  consChunk 288 0x7ffffffffffffff782a83ac380000000000000167818dcea7fffffffffffffe6e0224aec <|
  consChunk 288 0x800000000000001244497d8d800000000000001ee5970dbb7fffffffffffffebcd2b75a8 <|
  consChunk 288 0x800000000000000b3a5b62e67ffffffffffffff59fd3da318000000000000001bf5e25d6 <|
  consChunk 288 0x7ffffffffffffff9020901407ffffffffffffff6c2718bdf7ffffffffffffffa853470be <|
  consChunk 288 0x8000000000000005e7fbb0017ffffffffffffffcdbaa29bf8000000000000004990e86dd <|
  consChunk 288 0x80000005779a931cf0f0169380000005607776c8771658a77fffffffffffffff1c65c413 <|
  consChunk 288 0x80000001afc5bff74a1b9d9180000002a9cd741bdd071fc58000000454a8e5cbeb9a9876 <|
  consChunk 288 0x800000000f9292a7e340ae408000000091d52976c6007ff38000000111923129d3bd603f <|
  consChunk 288 0x80000000178684208d00c4ee800000002d836be93c1065338000000054f1ed688a09bff9 <|
  consChunk 288 0x80000000080d606172c53975800000000e85300434690d5680000000076fe3ac498105b2 <|
  consChunk 288 0x800000000d60b8ee796382038000000000865eea2e2e459e800000000e337eb87edfcd6c <|
  consChunk 288 0x8000000006247ca53821514680000000064769ba4b3974c6800000000233241c0217dd47 <|
  consChunk 288 0x800000000014613623856ac580000000060507db7dcb26b980000000004cee12237ea2b8 <|
  consChunk 288 0x800000000000000021f00bd480000000000b219fd9dd5f3d80000000029aaddb2d011ce8 <|
  0x80000000000a0310381d59d580000000000a029348b5bb278000000000000000025c50c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3736` pass. -/
theorem node3736_first : firstCheck 3736 node3736 = true := by
  cega

/-- The fields `13` to `24` of the node `3736` pass. -/
theorem node3736_second : fieldsCheck 13 12 3736 node3736 = true := by
  cega

/-- The stored value of the node `3737`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3737 : ℕ :=
  consChunk 288 0x7fffffffffffff09ee21b6e27ffffffffffffea7c8da8733800000000000017a205e7b50 <|
  consChunk 288 0x7fffffffffffffc48f1ec9438000000000000058613e490880000000000000916d811830 <|
  consChunk 288 0x8000000000000021a61729707ffffffffffffff21fa9cf338000000000000027f75a1ef3 <|
  consChunk 288 0x7ffffffffffffff6c94108c48000000000000017c806660c7fffffffffffffe505e2df01 <|
  consChunk 288 0x800000000000001349fe7dc3800000000000001fdba746857fffffffffffffeacdf89b92 <|
  consChunk 288 0x800000000000000b8d58bddc7ffffffffffffff487d75836800000000000000160f65231 <|
  consChunk 288 0x7ffffffffffffff9023d45897ffffffffffffff613cc44dd7ffffffffffffffb37b7fc59 <|
  consChunk 288 0x800000000000000648e13f4a7ffffffffffffffcb44177208000000000000005360aec25 <|
  consChunk 288 0x8000000574a50a5283c83035800000055d59368845b592137fffffffffffffff46b7e134 <|
  consChunk 288 0x80000001afdcf23afa0a74e080000002a92aa7d959d275758000000452c0c62c54b61633 <|
  consChunk 288 0x800000000f9f5fe2c227db5680000000923d41b9eb0af2e38000000112000e3a0d131d77 <|
  consChunk 288 0x80000000177ecaec28b5deec800000002d9723b60a44b03f800000005534a350d089be59 <|
  consChunk 288 0x80000000080a12d120be221e800000000e7133a31f5c4dc9800000000769c57b243e1282 <|
  consChunk 288 0x800000000d55e34e1cd97ce28000000000874c771107b6a7800000000e1d8ed09ad8fdfd <|
  consChunk 288 0x800000000626c60ef7d25297800000000649b57b62a600d780000000022f24e236c51842 <|
  consChunk 288 0x8000000000148522fd182de4800000000612aa1ac210d5e480000000004d89aa418c50f5 <|
  consChunk 288 0x800000000000000021e046a580000000000aa8c197a7966e8000000002a410f29da73031 <|
  0x800000000009fd2085b59f65800000000009fca1ec5a34b1800000000000000002590901

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3737` pass. -/
theorem node3737_first : firstCheck 3737 node3737 = true := by
  cega

/-- The fields `13` to `24` of the node `3737` pass. -/
theorem node3737_second : fieldsCheck 13 12 3737 node3737 = true := by
  cega

/-- The stored value of the node `3738`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3738 : ℕ :=
  consChunk 288 0x7fffffffffffff00626348037ffffffffffffe9d3a59250f8000000000000184798ddead <|
  consChunk 288 0x7fffffffffffffbfe0a226cb800000000000005e57d03f3c8000000000000098f717ae13 <|
  consChunk 288 0x8000000000000024326904087ffffffffffffff10770259b800000000000002b56911bea <|
  consChunk 288 0x7ffffffffffffff610dd9037800000000000001916592dd87fffffffffffffe32cd5b1b9 <|
  consChunk 288 0x80000000000000144d4ec0378000000000000020d03431207fffffffffffffe9d0eeefba <|
  consChunk 288 0x800000000000000bde4a34d57ffffffffffffff371396687800000000000000101ba3ed0 <|
  consChunk 288 0x7ffffffffffffff903cfafeb7ffffffffffffff5669a8d477ffffffffffffffbeb2876cc <|
  consChunk 288 0x8000000000000006aa20afaf7ffffffffffffffc8d466d968000000000000005d31f5bda <|
  consChunk 288 0x8000000571acee25a4a07ad7800000055a39316e2e5aa0417fffffffffffffff71c6d70d <|
  consChunk 288 0x80000001aff0b4db64ceaea780000002a883dfac4290b8fe8000000450d4e6095e2eaaf2 <|
  consChunk 288 0x800000000fac2f89a183a8828000000092a4f7f6a778159180000001126bd3d1d3ba4ee8 <|
  consChunk 288 0x800000001777cae1731a2291800000002dabe507983214df8000000055781b0f044d3c48 <|
  consChunk 288 0x800000000806c273b911bbb0800000000e5d8cbcb35ed820800000000763e6e103cec1ff <|
  consChunk 288 0x800000000d4aa83f44da8a648000000000884512db14289c800000000e078a6a3b67184b <|
  consChunk 288 0x8000000006287f86191af8be80000000064bdac3d713be1480000000022af15564d7ea60 <|
  consChunk 288 0x800000000014b29782946c2680000000062003e45c357d4080000000004e299b4bb9c0dd <|
  consChunk 288 0x800000000000000021d094bb80000000000a38c40744ed648000000002ad9adf6d5bbdef <|
  0x800000000009f729619d2f8c800000000009f6a924b9b50880000000000000000255be9f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3738` pass. -/
theorem node3738_first : firstCheck 3738 node3738 = true := by
  cega

/-- The fields `13` to `24` of the node `3738` pass. -/
theorem node3738_second : fieldsCheck 13 12 3738 node3738 = true := by
  cega

/-- The stored value of the node `3739`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3739 : ℕ :=
  consChunk 288 0x7ffffffffffffef6e5ab37b77ffffffffffffe92bf69d140800000000000018ebdf4850b <|
  consChunk 288 0x7fffffffffffffbb3561c350800000000000006448b9105680000000000000a077393292 <|
  consChunk 288 0x8000000000000026bd6f69227fffffffffffffefefbc8164800000000000002eb41b4639 <|
  consChunk 288 0x7ffffffffffffff55990af0d800000000000001a62f03a487fffffffffffffe1552bc130 <|
  consChunk 288 0x80000000000000154e1f1c948000000000000021c330a9c87fffffffffffffe8d627a7ef <|
  consChunk 288 0x800000000000000c2d1a3a007ffffffffffffff25c1628318000000000000000a1a97690 <|
  consChunk 288 0x7ffffffffffffff906d289397ffffffffffffff4bb007da77ffffffffffffffc9f7a540d <|
  consChunk 288 0x80000000000000070ba767d77ffffffffffffffc66d4ba448000000000000006702cc8a3 <|
  consChunk 288 0x800000056eb1bb820f4c29fd800000055716e83ceccb672e7fffffffffffffff9d7a5865 <|
  consChunk 288 0x80000001b000ce5337f27a4180000002a7d8d0c667ce1a0d800000044ee4d7a0e2aaf10a <|
  consChunk 288 0x800000000fb8fdceef2dcc6d80000000930c2b450e6cc8cf8000000112d552617d4dc11c <|
  consChunk 288 0x8000000017717efe0e7a89fa800000002dc1a3d0a094191a8000000055bc3e14f08b0cbf <|
  consChunk 288 0x8000000008036f313459df9d800000000e4a3b065b8ccadb80000000075e46c01a7a0765 <|
  consChunk 288 0x800000000d3f093d61fe1bc280000000008948e58a993707800000000df17385e35ea162 <|
  consChunk 288 0x800000000629a6583dc29ea480000000064dd9a2e5d957de8000000002268a18965a73ec <|
  consChunk 288 0x800000000014e955464eaf5b80000000062d0ec2c32bcd6480000000004ecdd3d06f15d9 <|
  consChunk 288 0x800000000000000021c0f2e7800000000009d20ce5fc11f18000000002b7480e5d07fa2f <|
  0x800000000009f12a4152c3d0800000000009f0a8674913f78000000000000000025271b0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3739` pass. -/
theorem node3739_first : firstCheck 3739 node3739 = true := by
  cega

/-- The fields `13` to `24` of the node `3739` pass. -/
theorem node3739_second : fieldsCheck 13 12 3739 node3739 = true := by
  cega

/-- The stored value of the node `3740`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3740 : ℕ :=
  consChunk 288 0x7ffffffffffffeed787035cd7ffffffffffffe88588589828000000000000198ed20cc9d <|
  consChunk 288 0x7fffffffffffffb68dad1ebc800000000000006a339d430c80000000000000a7ed7ded2e <|
  consChunk 288 0x800000000000002946fad7a47fffffffffffffeed8a3615f80000000000000320fbaa7ed <|
  consChunk 288 0x7ffffffffffffff4a3655c91800000000000001badb77fbe7fffffffffffffdf7f056519 <|
  consChunk 288 0x80000000000000164c5e61088000000000000022b49206f17fffffffffffffe7ddb10add <|
  consChunk 288 0x800000000000000c79b97f9e7ffffffffffffff148825222800000000000000040c5ac8f <|
  consChunk 288 0x7ffffffffffffff90b56a29a7ffffffffffffff4111ae8827ffffffffffffffd54a4d536 <|
  consChunk 288 0x80000000000000076d669bf17ffffffffffffffc410694b280000000000000070d19de00 <|
  consChunk 288 0x800000056bb2f3d19076ff378000000553f1e069f323eb1a7fffffffffffffffc9babd6d <|
  consChunk 288 0x80000001b00d059a0747538b80000002a72931e917cc8b4b800000044cf030947d744b18 <|
  consChunk 288 0x800000000fc5c6cd4eb9801f800000009372ba328e249e4b80000001133c5a205658d601 <|
  consChunk 288 0x80000000176be20fdecd9c7e800000002dd85398e4e7132d800000005600f539a1234c8f <|
  consChunk 288 0x80000000080018f02dd67581800000000e373e1e13470849800000000758e3ebb5db2855 <|
  consChunk 288 0x800000000d3307de5d93dbd480000000008a5814b059af59800000000ddb4c2d3dce7a26 <|
  consChunk 288 0x80000000062a38170208bf9780000000064fb22f8ede8aae800000000221eff5c5766101 <|
  consChunk 288 0x80000000001529195f7ca860800000000639c44a381f038d80000000004f764e660b24e2 <|
  consChunk 288 0x800000000000000021b15e0a80000000000974f4c9bd40348000000002c114bf62069bf0 <|
  0x800000000009eb229ca85601800000000009ea9f2bd087d98000000000000000024f2247

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3740` pass. -/
theorem node3740_first : firstCheck 3740 node3740 = true := by
  cega

/-- The fields `13` to `24` of the node `3740` pass. -/
theorem node3740_second : fieldsCheck 13 12 3740 node3740 = true := by
  cega

/-- The stored value of the node `3741`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3741 : ℕ :=
  consChunk 288 0x7ffffffffffffee41aeef5f57ffffffffffffe7e05e7e88380000000000001a306dc3892 <|
  consChunk 288 0x7fffffffffffffb1e9ad169f8000000000000070184ca66580000000000000af59af7bdd <|
  consChunk 288 0x800000000000002bcef8354f7fffffffffffffedc22e22e9800000000000003569517f0d <|
  consChunk 288 0x7ffffffffffffff3ee5b41bf800000000000001cf6ad6b097fffffffffffffddaa6b36f1 <|
  consChunk 288 0x8000000000000017480956d68000000000000023a450b7067fffffffffffffe6e789d1e9 <|
  consChunk 288 0x800000000000000cc42192f77ffffffffffffff0368876277fffffffffffffffdf13e6a7 <|
  consChunk 288 0x7ffffffffffffff9116a6cf27ffffffffffffff368fc89957ffffffffffffffe0aa2c811 <|
  consChunk 288 0x8000000000000007cf54c5cf7ffffffffffffffc1bf3b4c48000000000000007a9d51fff <|
  consChunk 288 0x8000000568b03b0c11b15fcb8000000550c9c09c201d68ac7ffffffffffffffff671dd53 <|
  consChunk 288 0x80000001b0152ec88b6a1bc280000002a674cd31049d7020800000044af6a3fde5f2996d <|
  consChunk 288 0x800000000fd2872a0ce3cdba8000000093d8885ccee2c1b48000000113a0c423e35f843e <|
  consChunk 288 0x800000001766f01fe7491cb9800000002defe9e9acf3baf88000000056462c920aab1b1e <|
  consChunk 288 0x8000000007fcbf8de1bb0e36800000000e24968954064463800000000753bda968a1ac61 <|
  consChunk 288 0x800000000d26a64dc86c95be80000000008b72ab15afd607800000000dc51757b898453c <|
  consChunk 288 0x80000000062a3303497cb89f8000000006516483f5285ac380000000021d2425eb3bc695 <|
  consChunk 288 0x800000000015719ec8ad8ccf8000000006461e505353514e80000000005023107dbb8ada <|
  consChunk 288 0x800000000000000021a1d30f80000000000921c61ca14a798000000002cafd168aa45636 <|
  0x800000000009e5120e0bbeed800000000009e48d0cb443648000000000000000024bd076

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3741` pass. -/
theorem node3741_first : firstCheck 3741 node3741 = true := by
  cega

/-- The fields `13` to `24` of the node `3741` pass. -/
theorem node3741_second : fieldsCheck 13 12 3741 node3741 = true := by
  cega

/-- The stored value of the node `3742`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3742 : ℕ :=
  consChunk 288 0x7ffffffffffffedacd27218a7ffffffffffffe73c78c160480000000000001ad0b2e58f8 <|
  consChunk 288 0x7fffffffffffffad496168708000000000000075f6c4ed5480000000000000b6bbcb9841 <|
  consChunk 288 0x800000000000002e5572ea937fffffffffffffecac5a33fb8000000000000038c0e478ef <|
  consChunk 288 0x7ffffffffffffff33a65c604800000000000001e3de4617c7fffffffffffffdbd74c31c8 <|
  consChunk 288 0x8000000000000018412bd7f0800000000000002492682f1b7fffffffffffffe5f39fe031 <|
  consChunk 288 0x800000000000000d0c55b4e77fffffffffffffef26286d4e7fffffffffffffff7c9d03d8 <|
  consChunk 288 0x7ffffffffffffff919197aa77ffffffffffffff2c2ad40627ffffffffffffffec17274e2 <|
  consChunk 288 0x8000000000000008316dd83b7ffffffffffffffbf7b0cfbb80000000000000084655564c <|
  consChunk 288 0x8000000565a96e337faa4f0c800000054d9e65deb094ed168000000000000000238b793a <|
  consChunk 288 0x80000001b01934f3983db95580000002a5bb8db6f4aa827b8000000448f816172d9ebb1c <|
  consChunk 288 0x800000000fdf3c99d4d1e76280000000943d82f8f15c0ece800000011402799988e54aa9 <|
  consChunk 288 0x800000001762a7913df8a9f7800000002e08604415d7f7b680000000568bd6928801bcf3 <|
  consChunk 288 0x8000000007f962d83dd6ce19800000000e124678b7f33a2b80000000074ed415aef2e743 <|
  consChunk 288 0x800000000d19e7ace6ef8e0c80000000008c98848be4be84800000000daed99739e03465 <|
  consChunk 288 0x800000000629966275315a7b800000000652f0b9734b1e768000000002182884e56ec562 <|
  consChunk 288 0x800000000015c2a014969746800000000652171ba1cd6b7b800000000050d4271e06aafd <|
  consChunk 288 0x800000000000000021924eed800000000008d8bd0454d53d8000000002d4fd2b32af5a93 <|
  0x800000000009def86703848b800000000009de71db714b17800000000000000002487c51

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3742` pass. -/
theorem node3742_first : firstCheck 3742 node3742 = true := by
  cega

/-- The fields `13` to `24` of the node `3742` pass. -/
theorem node3742_second : fieldsCheck 13 12 3742 node3742 = true := by
  cega

/-- The stored value of the node `3743`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3743 : ℕ :=
  consChunk 288 0x7ffffffffffffed18ee584967ffffffffffffe699d37ae0d80000000000001b6fa5241a6 <|
  consChunk 288 0x7fffffffffffffa8aca7227b800000000000007bcf2a560580000000000000be13fb90a3 <|
  consChunk 288 0x8000000000000030da9052e47fffffffffffffeb971adfa4800000000000003c16956dc2 <|
  consChunk 288 0x7ffffffffffffff2876dc3e7800000000000001f837fe65a7fffffffffffffda05816dfe <|
  consChunk 288 0x800000000000001937debaa880000000000000257ed62ed97fffffffffffffe501d29478 <|
  consChunk 288 0x800000000000000d5261c24f7fffffffffffffee175900c47fffffffffffffff196d81ac <|
  consChunk 288 0x7ffffffffffffff9226c85587ffffffffffffff21e2b7dec7fffffffffffffff7914bef8 <|
  consChunk 288 0x800000000000000893b225707ffffffffffffffbd44fb5ad8000000000000008e2982eec <|
  consChunk 288 0x80000005629ead407d9d3f16800000054a6fecd7b8cc3571800000000000000050f5242d <|
  consChunk 288 0x80000001b0191f0a2fb65fd280000002a4fd85fbeb21e1678000000446f4a51932c66ab7 <|
  consChunk 288 0x800000000febe62a0618b3628000000094a1a34428768ea28000000114617784f2e8e2a2 <|
  consChunk 288 0x80000000175f09b577df4313800000002e21b53262e9f97b8000000056d1edc6e2814e5b <|
  consChunk 288 0x8000000007f6028b5eeaaf6b800000000e005225d297b29a80000000074a285636c9599b <|
  consChunk 288 0x800000000d0cd041da4c368c80000000008dc9429a9c727d800000000d989966b7b0c61c <|
  consChunk 288 0x80000000062862aa5c68bb4b80000000065456e648b1c7de800000000212ffa579495020 <|
  consChunk 288 0x8000000000161bd7ff998aee80000000065da9815b6d8ec580000000005189a22e1b2a4c <|
  consChunk 288 0x80000000000000002182ceaa8000000000089a07fac7e9218000000002df11125ead0941 <|
  0x800000000009d8d5c41e3b8e800000000009d84db48cd7848000000000000000024525e9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3743` pass. -/
theorem node3743_first : firstCheck 3743 node3743 = true := by
  cega

/-- The fields `13` to `24` of the node `3743` pass. -/
theorem node3743_second : fieldsCheck 13 12 3743 node3743 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
