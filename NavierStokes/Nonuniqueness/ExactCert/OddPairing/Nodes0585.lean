/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0573
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4680` to `4687` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4680` to `4687`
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

* `node4680` to `node4687`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4680_first`, `_second` to `node4687_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4680`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4680 : ℕ :=
  consChunk 288 0x7ffffffffffffaea4f84fd5a7fffffffffffed90e03eaf8c8000000000001657e6f40d8e <|
  consChunk 288 0x7ffffffffffffc22216e092080000000000003108d271f5080000000000000935d114908 <|
  consChunk 288 0x80000000000000aeb95960877fffffffffffffbc2be8144580000000000000c6e5e2c24b <|
  consChunk 288 0x800000000000005d386c8c1780000000000000ff53f705467ffffffffffffdfc54b427a6 <|
  consChunk 288 0x8000000000000070a9c24f8480000000000000776facad2c7fffffffffffffce5d440082 <|
  consChunk 288 0x80000000000000434fb8256a7fffffffffffff0b4d1f2b148000000000000097db8fa355 <|
  consChunk 288 0x7ffffffffffffff4bb4ea87380000000000000128a73a8c580000000000000bf1d15e74f <|
  consChunk 288 0x80000000000000ca9c5a39387fffffffffffffa619f5ce547fffffffffffffccae0daaf9 <|
  consChunk 288 0x80000003c709c772cb903de880000002bf070dccc0f410197ffffffffffffff1ae5193a2 <|
  consChunk 288 0x800000009f0b78ae42a16731800000011dd5da799ff79cea80000002a6c22b3759ff9600 <|
  consChunk 288 0x80000000069f85ee3be50c828000000049ebeed83bf551138000000081fd397a3724f234 <|
  consChunk 288 0x800000000ec48ca40a606d5e800000001ccb9f2fc9e5c9d08000000026c12f23772bc591 <|
  consChunk 288 0x8000000004cadbea9a522aca8000000006edd0e321bb9cfb80000000049cca7cb20b2996 <|
  consChunk 288 0x800000000527c2e9d3f1e63f80000000001eb5f3c4867fc18000000006184c95ca6a1721 <|
  consChunk 288 0x80000000023e97503a7d64458000000002a1af516dcd25b780000000014a1241370fb25f <|
  consChunk 288 0x80000000000e0a248c5ce80b800000000251a38971ab07d3800000000053fc20f2b81840 <|
  consChunk 288 0x8000000000000024eb84f5d2800000000009b58fc49c16a680000000017903d2e66ff3fd <|
  0x80000000000e2e488840b18480000000000e40e3babcba8f800000000000000034899dc5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4680` pass. -/
theorem node4680_first : firstCheck 4680 node4680 = true := by
  cega

/-- The fields `13` to `24` of the node `4680` pass. -/
theorem node4680_second : fieldsCheck 13 12 4680 node4680 = true := by
  cega

/-- The stored value of the node `4681`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4681 : ℕ :=
  consChunk 288 0x7ffffffffffffaf9c6572f937fffffffffffed656c071b82800000000000168a127ccbcc <|
  consChunk 288 0x7ffffffffffffc210fec71828000000000000314dd9da36c80000000000000840a0996c7 <|
  consChunk 288 0x80000000000000af72e3538e7fffffffffffffbd77b9664d80000000000000bb60604074 <|
  consChunk 288 0x8000000000000063b060910480000000000000f9c596d6947ffffffffffffdf7d06b28a7 <|
  consChunk 288 0x80000000000000745488a8a58000000000000075ef69a3fd7fffffffffffffce8003c896 <|
  consChunk 288 0x800000000000003f68e217767fffffffffffff09a7041bf0800000000000009a9eb761f8 <|
  consChunk 288 0x7ffffffffffffff195d029688000000000000017a0a2060980000000000000bf1ae04fae <|
  consChunk 288 0x80000000000000cde768689b7fffffffffffffa32211c65a7fffffffffffffce10979e90 <|
  consChunk 288 0x80000003cc424a3091d961e380000002c081753f309d917e7fffffffffffffeec12c30ae <|
  consChunk 288 0x800000009fad04dec34054d5800000011e3ccd4d86536a9a80000002a8c591ab69c5c3e1 <|
  consChunk 288 0x8000000006a09d3a98f7a177800000004a00e1f7694f331680000000828455292c03db78 <|
  consChunk 288 0x800000000ec5e362b7ff985e800000001cf8f7cf8d6ac7ab8000000026df2dba3c14e372 <|
  consChunk 288 0x8000000004ce19a8e32ba0718000000006f0156d739db68380000000049b55cb5711129c <|
  consChunk 288 0x80000000052e08b91892e80a80000000001ead111e40eaa3800000000624583b1adbf43d <|
  consChunk 288 0x80000000023c404cc2fe2e528000000002a4cf0e608944f0800000000148e548aef7e044 <|
  consChunk 288 0x80000000000e034042fab6d78000000002541e9f2eeef0fe800000000053e77e917b431a <|
  consChunk 288 0x8000000000000025bc19ead28000000000098bf5f5c5650f80000000017ca8a2813349fb <|
  0x80000000000e3fe2d3d55cfa80000000000e52aa43ca2a828000000000000000351f73c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4681` pass. -/
theorem node4681_first : firstCheck 4681 node4681 = true := by
  cega

/-- The fields `13` to `24` of the node `4681` pass. -/
theorem node4681_second : fieldsCheck 13 12 4681 node4681 = true := by
  cega

/-- The stored value of the node `4682`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4682 : ℕ :=
  consChunk 288 0x7ffffffffffffb09352b496f7fffffffffffed38af658fb580000000000016bce537f3fa <|
  consChunk 288 0x7ffffffffffffc1fe7a0dfc2800000000000031988e7ee218000000000000074c29e885b <|
  consChunk 288 0x80000000000000b06d7c0ede7fffffffffffffbeaa6a50b080000000000000afc082de9f <|
  consChunk 288 0x800000000000006a33d6461d80000000000000f411c5abe97ffffffffffffdf33bbbe6af <|
  consChunk 288 0x80000000000000781fdc437d80000000000000746bf9eaa37fffffffffffffce6cb9e076 <|
  consChunk 288 0x800000000000003b50ea61a67fffffffffffff080a25c97d800000000000009d591e5859 <|
  consChunk 288 0x7fffffffffffffee499ff631800000000000001cad8191d180000000000000bf1427f41f <|
  consChunk 288 0x80000000000000d11de4b8ef7fffffffffffffa02dd7c69d7fffffffffffffcfa0fec69a <|
  consChunk 288 0x80000003d18a711ee0feb3b480000002c2065c33c6e52eaa7fffffffffffffeba56cef07 <|
  consChunk 288 0x80000000a0501d4056acfb14800000011ea352013a5802eb80000002aac7daa68af7f3ec <|
  consChunk 288 0x8000000006a1bcbf5e71d42f800000004a1577d1ecdc99d380000000830b44e3adf214b0 <|
  consChunk 288 0x800000000ec6f7ddf2ad61d3800000001d263d9bc1a4e4838000000026fdda251495ec66 <|
  consChunk 288 0x8000000004d1526b69c5e9d28000000006f298277f932382800000000499df960586efbf <|
  consChunk 288 0x8000000005342b00684ca24480000000001ea33072e4ac66800000000630948c67e2f2d1 <|
  consChunk 288 0x800000000239f6895a2e9d9e8000000002a7f288b0280b108000000001479cf56c34663d <|
  consChunk 288 0x80000000000e031015152b0c800000000256be08287b6080800000000053c65e3c41f89e <|
  consChunk 288 0x800000000000002691d9500d8000000000096070bf42499e8000000001802fc61d9b922d <|
  0x80000000000e518a5329c9cf80000000000e647e124490ef800000000000000035b63a53

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4682` pass. -/
theorem node4682_first : firstCheck 4682 node4682 = true := by
  cega

/-- The fields `13` to `24` of the node `4682` pass. -/
theorem node4682_second : fieldsCheck 13 12 4682 node4682 = true := by
  cega

/-- The stored value of the node `4683`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4683 : ℕ :=
  consChunk 288 0x7ffffffffffffb1894d4ec9c7fffffffffffed0a9896951480000000000016f0672abffe <|
  consChunk 288 0x7ffffffffffffc1ea60d3c5d800000000000031e948b322280000000000000658b68a828 <|
  consChunk 288 0x80000000000000b1ac17e3407fffffffffffffbfc23afad580000000000000a4078e24b9 <|
  consChunk 288 0x8000000000000070c20819f580000000000000ee386bfa8f7ffffffffffffdee96948cbb <|
  consChunk 288 0x800000000000007c0b9a5d258000000000000072e61e30097fffffffffffffce21329e7c <|
  consChunk 288 0x800000000000003706c3c3747fffffffffffff0676c9442d80000000000000a00960ff2b <|
  consChunk 288 0x7fffffffffffffead63b6d668000000000000021aef310ff80000000000000bf093370ec <|
  consChunk 288 0x80000000000000d43e8021907fffffffffffff9d3f3d7a867fffffffffffffd15ff1e751 <|
  consChunk 288 0x80000003d6e24925f5c615d980000002c395a1fe2821f8077fffffffffffffe859bd6e27 <|
  consChunk 288 0x80000000a0f4bea9175a5486800000011f09620172ec355680000002acc8eab66d91f087 <|
  consChunk 288 0x8000000006a2e4e5a7fa3a2f800000004a29aeb78d3664c8800000008391fe343884a585 <|
  consChunk 288 0x800000000ec7ca9589d524e8800000001d5369caa471917780000000271d34f6f1434728 <|
  consChunk 288 0x8000000004d4862dc740e8918000000006f55abc995470b1800000000498685647d7f5b5 <|
  consChunk 288 0x80000000053a287d24339f5480000000001e97db8dbd928b80000000063cfef2a5c6b538 <|
  consChunk 288 0x800000000237ba84d96e6f888000000002ab19945a87e5478000000001463a822927c455 <|
  consChunk 288 0x80000000000e08fd153f434080000000025981c8eca54f3a800000000053992ca38f60fd <|
  consChunk 288 0x80000000000000276ce81e3c80000000000933c6ce3c4196800000000183978eb6770307 <|
  0x80000000000e633f3fdcb62880000000000e765f5bd4879e8000000000000000364ded48

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4683` pass. -/
theorem node4683_first : firstCheck 4683 node4683 = true := by
  cega

/-- The fields `13` to `24` of the node `4683` pass. -/
theorem node4683_second : fieldsCheck 13 12 4683 node4683 = true := by
  cega

/-- The stored value of the node `4684`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4684 : ℕ :=
  consChunk 288 0x7ffffffffffffb27dd9929447fffffffffffecdb14de41ac8000000000001724a0ed7b10 <|
  consChunk 288 0x7ffffffffffffc1d4876c48d8000000000000324066d77b6800000000000005669616a29 <|
  consChunk 288 0x80000000000000b331df586e7fffffffffffffc0bd4ea478800000000000009836f6d038 <|
  consChunk 288 0x80000000000000775a18d0f480000000000000e8398b11d67ffffffffffffde9e0ceebf7 <|
  consChunk 288 0x800000000000008017a23a6b80000000000000715ea412c37fffffffffffffcd9b1da2b3 <|
  consChunk 288 0x8000000000000032896c5bbc7fffffffffffff04ed287bba80000000000000a2ae11811f <|
  consChunk 288 0x7fffffffffffffe73b24cbc78000000000000026a2b9073580000000000000befa4f41c9 <|
  consChunk 288 0x80000000000000d747f0c4a07fffffffffffff9a584de6c47fffffffffffffd34e1b1cff <|
  consChunk 288 0x80000003dc49e2f0ce56eae880000002c52f2bacc6fe7f917fffffffffffffe4dccf1426 <|
  consChunk 288 0x80000000a19ae4e822bd064f800000011f6ef3fd5d76218480000002aec8a30f4a75c3ba <|
  consChunk 288 0x8000000006a4160500c195a0800000004a3d8432997f00888000000084187620c6610aab <|
  consChunk 288 0x800000000ec85bfef40180f3800000001d80756d52415dc480000000273d3e26d18c9941 <|
  consChunk 288 0x8000000004d7b4e9ce25f0cf8000000006f85ebc7c645f24800000000496f0621c426e16 <|
  consChunk 288 0x80000000053ffffb6bcb376d80000000001e8aa4a0c47bb78000000006499496fd00dcc2 <|
  consChunk 288 0x8000000002358cae189d8a2a8000000002ae44004bb84a41800000000144bf34eb273a68 <|
  consChunk 288 0x80000000000e1464ca59260380000000025c69bf8d6da45f8000000000536065e2a9ec2d <|
  consChunk 288 0x80000000000000284d6c740b80000000000906cbd7167eea800000000186de68ca0feb73 <|
  0x80000000000e7501d50696f880000000000e884e576e8996800000000000000036e68837

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4684` pass. -/
theorem node4684_first : firstCheck 4684 node4684 = true := by
  cega

/-- The fields `13` to `24` of the node `4684` pass. -/
theorem node4684_second : fieldsCheck 13 12 4684 node4684 = true := by
  cega

/-- The stored value of the node `4685`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4685 : ℕ :=
  consChunk 288 0x7ffffffffffffb3706bfe0607fffffffffffecaa10166aa580000000000017599c188d24 <|
  consChunk 288 0x7ffffffffffffc1bcb915e378000000000000329e530cade80000000000000476243d8f2 <|
  consChunk 288 0x80000000000000b5027609687fffffffffffffc199903742800000000000008c50ae1544 <|
  consChunk 288 0x800000000000007dfaf32d3c80000000000000e2156f901b7ffffffffffffde519f30ab4 <|
  consChunk 288 0x800000000000008443f8df1e800000000000006fd664e7ed7fffffffffffffccd7e33530 <|
  consChunk 288 0x800000000000002dd809e0817fffffffffffff036d5dd98a80000000000000a545c86b71 <|
  consChunk 288 0x7fffffffffffffe377d4eb3b800000000000002b865e7f3480000000000000bee7cc7a0f <|
  consChunk 288 0x80000000000000da38f91adb7fffffffffffff977b1b0f467fffffffffffffd56c2c858a <|
  consChunk 288 0x80000003e1c15ab4b8b1614680000002c6d2eadf2b95ba667fffffffffffffe12d682523 <|
  consChunk 288 0x80000000a2428c955e15a914800000011fd3fe1c70e9264d80000002b0c6e605efa92f5f <|
  consChunk 288 0x8000000006a55077189309c0800000004a50f5c82c6a6a6b80000000849ea2c066274e3d <|
  consChunk 288 0x800000000ec8acbef3f293b0800000001dad59f9fdcce3a380000000275df597b889cddd <|
  consChunk 288 0x8000000004dade9bc8b149848000000006fba5b5d5c2418f80000000049577f594d63e89 <|
  consChunk 288 0x800000000545b06b89a74b9a80000000001e7b2a31424f1b80000000065652838264a325 <|
  consChunk 288 0x8000000002336d6a26d754ac8000000002b1719a5dc0dcd48000000001432c669a1864a3 <|
  consChunk 288 0x80000000000e249c336474cd80000000025f75a9e6c6ffb28000000000531c94402287d1 <|
  consChunk 288 0x8000000000000029338d9feb800000000008da5f7fc0340980000000018a02e46f8015ea <|
  0x80000000000e86d24faa1ab580000000000e9a4b3dc1f0f480000000000000003780066a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4685` pass. -/
theorem node4685_first : firstCheck 4685 node4685 = true := by
  cega

/-- The fields `13` to `24` of the node `4685` pass. -/
theorem node4685_second : fieldsCheck 13 12 4685 node4685 = true := by
  cega

/-- The stored value of the node `4686`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4686 : ℕ :=
  consChunk 288 0x7ffffffffffffb46063a85877fffffffffffec777451c707800000000000178f639c6031 <|
  consChunk 288 0x7ffffffffffffc1a2b3bd2e28000000000000330387ca1f780000000000000387cda2e9b <|
  consChunk 288 0x80000000000000b722337ebe7fffffffffffffc2549c51688000000000000080575dec89 <|
  consChunk 288 0x8000000000000084a3301e6380000000000000dbccda12e87ffffffffffffde041064c65 <|
  consChunk 288 0x800000000000008890e58471800000000000006e4e44c50d7fffffffffffffcbd4824e99 <|
  consChunk 288 0x8000000000000028f20053f17fffffffffffff01f753d34780000000000000a7cf31ee7a <|
  consChunk 288 0x7fffffffffffffdf8bb008f980000000000000305722e03680000000000000bed1ffb04b <|
  consChunk 288 0x80000000000000dd106dc58b7fffffffffffff94a9b295f17fffffffffffffd7baea4f62 <|
  consChunk 288 0x80000003e748de3a1d1163f980000002c880e2335f413bc67fffffffffffffdd4a6e8ef7 <|
  consChunk 288 0x80000000a2ebb4c8373d721d800000012038786003af300480000002b2c39b6d15298221 <|
  consChunk 288 0x8000000006a694ad27e9d38d800000004a6401bb59281cdf8000000085247c9d6e1139ed <|
  consChunk 288 0x800000000ec8bdda19c01971800000001dda11c1f1ce266380000000277f5ba81bbdbd23 <|
  consChunk 288 0x8000000004de0346cf3dd06d8000000006ff31539f42d3c1800000000493ff40eb3adf31 <|
  consChunk 288 0x80000000054b38f3a3b3e51c80000000001e69188ac8970f80000000066335c5685c7d82 <|
  consChunk 288 0x8000000002315d1b9be6bd7c8000000002b4a2339561b8078000000001418388421f14fa <|
  consChunk 288 0x80000000000e38f217e16a2a800000000262a52e51ee6d0d800000000052ce4e61a5ac25 <|
  consChunk 288 0x800000000000002a1f742a40800000000008af6c287c048580000000018d03bc1fc784dd <|
  0x80000000000e98b0ef631cc580000000000eac5649e65a508000000000000000381a62e1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4686` pass. -/
theorem node4686_first : firstCheck 4686 node4686 = true := by
  cega

/-- The fields `13` to `24` of the node `4686` pass. -/
theorem node4686_second : fieldsCheck 13 12 4686 node4686 = true := by
  cega

/-- The stored value of the node `4687`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4687 : ℕ :=
  consChunk 288 0x7ffffffffffffb54d073bf007fffffffffffec4329a754df80000000000017c603f1267d <|
  consChunk 288 0x7ffffffffffffc18625c49d88000000000000337092533ed8000000000000029c12714c4 <|
  consChunk 288 0x80000000000000b9964125857fffffffffffffc2ebb5b1d880000000000000744e88d190 <|
  consChunk 288 0x800000000000008b51094c7e80000000000000d56114ee617ffffffffffffddb54727e56 <|
  consChunk 288 0x800000000000008cff001e82800000000000006cc73228327fffffffffffffca8d7f1791 <|
  consChunk 288 0x8000000000000023d6fe1e747fffffffffffff008abc236a80000000000000aa4914816b <|
  consChunk 288 0x7fffffffffffffdb76006000800000000000003511ef5c0b80000000000000beb9406b1f <|
  consChunk 288 0x80000000000000dfcd38e8427fffffffffffff91e6181b947fffffffffffffda3b2fb060 <|
  consChunk 288 0x80000003ece0afe7408f6cfd80000002ca392663c10b1fac7fffffffffffffd932ee28c7 <|
  consChunk 288 0x80000000a3966058b71b841080000001209c5eb05d118f5480000002b4beb3ecec64243d <|
  consChunk 288 0x8000000006a7e3429c55bf31800000004a76a7ab359c0bf58000000085a9ff9a3327b682 <|
  consChunk 288 0x800000000ec890d26b963204800000001e06983a4e81230e8000000027a171aa2f800359 <|
  consChunk 288 0x8000000004e122f844778dbd80000000070303770c4e20a7800000000492867860d4cea8 <|
  consChunk 288 0x80000000055098f9fa31569f80000000001e54287574ec408000000006703b89300d1c9e <|
  consChunk 288 0x80000000022f5c2a112de0b88000000002b7d5a3afe36cc480000000013fc624c200346c <|
  consChunk 288 0x80000000000e50b050cd75aa800000000265f7e49e314dee80000000005276351edd8d5e <|
  consChunk 288 0x800000000000002b1149dfee80000000000886e59709996380000000018fdfd8f7ba201f <|
  0x80000000000eaa9df734bc7880000000000ebe6fba282087800000000000000038b5984f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4687` pass. -/
theorem node4687_first : firstCheck 4687 node4687 = true := by
  cega

/-- The fields `13` to `24` of the node `4687` pass. -/
theorem node4687_second : fieldsCheck 13 12 4687 node4687 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
