/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0991
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `8024` to `8031` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `8024` to `8031`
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

* `node8024` to `node8031`: the stored value of a node, `54` signed slots of
  width `96`.
* `node8024_first`, `_second` to `node8031_first`, `_second`: the two tests of a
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

/-- The stored value of the node `8024`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8024 : ℕ :=
  consChunk 288 0x80000000000000003eddb60f80000000000000004036030e7fffffffffffffffc5b1ab82 <|
  consChunk 288 0x800000000000000037f313117fffffffffffffffc77212307fffffffffffffffc52d15d6 <|
  consChunk 288 0x7fffffffffffffffca06412b800000000000000012412ca87fffffffffffffffca9e98bf <|
  consChunk 288 0x8000000000000000234571997fffffffffffffffd28e0b03800000000000000034e71a58 <|
  consChunk 288 0x7fffffffffffffffd87969be80000000000000002a0c160280000000000000002bbabb97 <|
  consChunk 288 0x7fffffffffffffffcb430871800000000000000006bb04fb7fffffffffffffffd7b7ddbb <|
  consChunk 288 0x80000000000000003096a27b80000000000000002752110c80000000000000001745c419 <|
  consChunk 288 0x7fffffffffffffffefa509b78000000000000000303d92337fffffffffffffffee12399f <|
  consChunk 288 0x800000000002e9318448d7068000000000026a56494222337fffffffffffffffd31e18f8 <|
  consChunk 288 0x80000000000244b7aa9c5bd480000000000276c302078f24800000000002d7da1b88f0de <|
  consChunk 288 0x8000000000003bb989afa110800000000001fff3910525ad80000000000235db9b4b1a23 <|
  consChunk 288 0x8000000000016e7c23e634d6800000000001f1b0f904ad3980000000000208f4af18e5ba <|
  consChunk 288 0x800000000001365fb6f21324800000000001520c36ac6465800000000000db8ba34641d4 <|
  consChunk 288 0x80000000000008c6807fe4ae8000000000011cbce93af72680000000000113d6bca0af56 <|
  consChunk 288 0x8000000000010fa7bcdca42e8000000000005f2c81528392800000000001e860007dd2ac <|
  consChunk 288 0x800000000001981f49c7768e80000000000038a2625541ee8000000000019e0daeae3612 <|
  consChunk 288 0x80000000000000000016d1d08000000000016128cc3603b18000000000002efee04782c0 <|
  0x8000000000002c9749e31b7680000000000003edb5e2bd10800000000000000004e02e68

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8024` pass. -/
theorem node8024_first : firstCheck 8024 node8024 = true := by
  cega

/-- The fields `13` to `24` of the node `8024` pass. -/
theorem node8024_second : fieldsCheck 13 12 8024 node8024 = true := by
  cega

/-- The stored value of the node `8025`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8025 : ℕ :=
  consChunk 288 0x800000000000000030c99638800000000000000031d216767fffffffffffffffd2bdb899 <|
  consChunk 288 0x80000000000000002b619e127fffffffffffffffd422f2e97fffffffffffffffd25dae32 <|
  consChunk 288 0x7fffffffffffffffd630ee1f80000000000000000e275c107fffffffffffffffd6a23121 <|
  consChunk 288 0x80000000000000001b419de07fffffffffffffffdcd40cc3800000000000000028f3ab21 <|
  consChunk 288 0x7fffffffffffffffe16c038a80000000000000002041b4b4800000000000000021d50420 <|
  consChunk 288 0x7fffffffffffffffd752391c800000000000000005508c4f7fffffffffffffffe0f887cf <|
  consChunk 288 0x8000000000000000256cd28480000000000000001e63c35b800000000000000011e0681b <|
  consChunk 288 0x7ffffffffffffffff359723f8000000000000000253007877ffffffffffffffff21a9f73 <|
  consChunk 288 0x8000000000024766786abeb9800000000001e44c4941cd917fffffffffffffffdd651680 <|
  consChunk 288 0x800000000001c6c3f33ad8b1800000000001edf17b7f20d88000000000023a0a9358ab8c <|
  consChunk 288 0x8000000000002ecb10b5a38c80000000000190aac96b5b4a800000000001bb16a52bac40 <|
  consChunk 288 0x8000000000011e6ef59b50bd8000000000018508cfca700d800000000001978d55ff9907 <|
  consChunk 288 0x800000000000ee71d3428850800000000001081b2654cbb6800000000000ab1c7e59d58d <|
  consChunk 288 0x800000000000071e81fed12f800000000000dc90173ef4f8800000000000d78204ff8a1b <|
  consChunk 288 0x800000000000d3deebe7411c800000000000494d9e0eeb298000000000017b56858e9666 <|
  consChunk 288 0x8000000000013c9fed892e568000000000002c6d825fad8b80000000000140b0fb8d96de <|
  consChunk 288 0x800000000000000000117b2780000000000112145c96d8e480000000000024b4daf03b30 <|
  0x8000000000002a4bc1b94306800000000000038891d59580800000000000000004bdfe6d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8025` pass. -/
theorem node8025_first : firstCheck 8025 node8025 = true := by
  cega

/-- The fields `13` to `24` of the node `8025` pass. -/
theorem node8025_second : fieldsCheck 13 12 8025 node8025 = true := by
  cega

/-- The stored value of the node `8026`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8026 : ℕ :=
  consChunk 288 0x80000000000000002441b0a58000000000000000250491fe7fffffffffffffffde5bee12 <|
  consChunk 288 0x8000000000000000203717227fffffffffffffffdf6b2c207fffffffffffffffde18da93 <|
  consChunk 288 0x7fffffffffffffffe0fa717480000000000000000a82b45e7fffffffffffffffe14b92ba <|
  consChunk 288 0x8000000000000000142f21f77fffffffffffffffe5ebcdc380000000000000001e5ea9d3 <|
  consChunk 288 0x7fffffffffffffffe9559d9e800000000000000017bd5cae800000000000000019141d5f <|
  consChunk 288 0x7fffffffffffffffe1ec2b8080000000000000000401c15f7fffffffffffffffe91565fd <|
  consChunk 288 0x80000000000000001ba384fc80000000000000001682095180000000000000000d2bcd8c <|
  consChunk 288 0x7ffffffffffffffff69fa73480000000000000001b7b993b7ffffffffffffffff5aedcd6 <|
  consChunk 288 0x800000000001ae41491b6f6680000000000164ad611882677fffffffffffffffe66bf247 <|
  consChunk 288 0x800000000001515b589f9db88000000000016db4684a945c800000000001a51d02212094 <|
  consChunk 288 0x80000000000022d8d196581f8000000000012a25b1cd7df38000000000014941c6c53019 <|
  consChunk 288 0x800000000000d59fc8cb585380000000000121fb07a4dabc8000000000012f9b37793f4d <|
  consChunk 288 0x800000000000afaee4b3756f800000000000c50f9d5345648000000000007f71f9af6964 <|
  consChunk 288 0x800000000000055897baa222800000000000a3ac057b4185800000000000a0d3d56342bf <|
  consChunk 288 0x8000000000009e0a277203c8800000000000361ae198130e8000000000011a1648e3e75f <|
  consChunk 288 0x800000000000eb4a6db4ee3c800000000000213dc4583f7e800000000000edf7f8187024 <|
  consChunk 288 0x8000000000000000000cd979800000000000cbbd3c1659a78000000000001b62c1471815 <|
  0x80000000000027511e47dd6d800000000000030d9116682c800000000000000004b41a6a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8026` pass. -/
theorem node8026_first : firstCheck 8026 node8026 = true := by
  cega

/-- The fields `13` to `24` of the node `8026` pass. -/
theorem node8026_second : fieldsCheck 13 12 8026 node8026 = true := by
  cega

/-- The stored value of the node `8027`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8027 : ℕ :=
  consChunk 288 0x8000000000000000196a5865800000000000000019f1fa3c7fffffffffffffffe86a1734 <|
  consChunk 288 0x80000000000000001691b2a67fffffffffffffffe92b7a227fffffffffffffffe83d820d <|
  consChunk 288 0x7fffffffffffffffea48078d8000000000000000075d0ab77fffffffffffffffea7f36e1 <|
  consChunk 288 0x80000000000000000e1bd7b37fffffffffffffffedc07b5d80000000000000001540d65d <|
  consChunk 288 0x7ffffffffffffffff024e2f1800000000000000010828b458000000000000000118b5c12 <|
  consChunk 288 0x7fffffffffffffffeb0072e1800000000000000002d77b967ffffffffffffffff0042c93 <|
  consChunk 288 0x80000000000000001346e8d080000000000000000fbc5fbb8000000000000000092b2349 <|
  consChunk 288 0x7ffffffffffffffff970c74f8000000000000000132dfd377ffffffffffffffff8c5ccbe <|
  consChunk 288 0x8000000000012fa50eebf184800000000000fbaf0451a20b7fffffffffffffffee259e3a <|
  consChunk 288 0x800000000000eec77c3b7ced80000000000102a23f888a398000000000012990a2ffdc74 <|
  consChunk 288 0x80000000000018b41a0fe537800000000000d31615eeaab8800000000000e9282aaae0bf <|
  consChunk 288 0x8000000000009708900b51c0800000000000cd12b612c13e800000000000d6e5628b7374 <|
  consChunk 288 0x8000000000007a4c49a48a988000000000008b3acb920f3a80000000000059d89d2dc21b <|
  consChunk 288 0x80000000000003eb7e56e91780000000000072b59ffca5a88000000000007198683aad8e <|
  consChunk 288 0x8000000000006f5e23b92f8580000000000025b8c58dccac800000000000c624d680153c <|
  consChunk 288 0x800000000000a50c2e05606a8000000000001781e3ff3263800000000000a6b843207bdc <|
  consChunk 288 0x80000000000000000008ed4d8000000000008ef0a8c5b5148000000000001349094767ce <|
  0x8000000000002645095c7c9280000000000002e3830768f280000000000000000424533e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8027` pass. -/
theorem node8027_first : firstCheck 8027 node8027 = true := by
  cega

/-- The fields `13` to `24` of the node `8027` pass. -/
theorem node8027_second : fieldsCheck 13 12 8027 node8027 = true := by
  cega

/-- The stored value of the node `8028`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8028 : ℕ :=
  consChunk 288 0x80000000000000001062df71800000000000000010b9d0137ffffffffffffffff0caaac7 <|
  consChunk 288 0x80000000000000000e8b6d167ffffffffffffffff148f28e7ffffffffffffffff0af2188 <|
  consChunk 288 0x7ffffffffffffffff202af4b800000000000000004bed3537ffffffffffffffff2257243 <|
  consChunk 288 0x80000000000000000913a4bc7ffffffffffffffff44031eb80000000000000000daf74e3 <|
  consChunk 288 0x7ffffffffffffffff5caee7280000000000000000a9435a480000000000000000b4b5b57 <|
  consChunk 288 0x7ffffffffffffffff280f774800000000000000001d95a6d7ffffffffffffffff5bc0aa6 <|
  consChunk 288 0x80000000000000000c616ccf80000000000000000a2015bf800000000000000005e11b06 <|
  consChunk 288 0x7ffffffffffffffffbc6e35680000000000000000c52f3097ffffffffffffffffb578d7b <|
  consChunk 288 0x800000000000db242ef7f1ac800000000000b772abac3a647ffffffffffffffff486ea41 <|
  consChunk 288 0x800000000000a7ec7ed69be9800000000000b7a257a195aa800000000000d5b9c762fa80 <|
  consChunk 288 0x800000000000111172e8693f80000000000091419f3b07e8800000000000a2605932cc77 <|
  consChunk 288 0x800000000000653df379041a8000000000008a3d0e05cfa38000000000009267e120941c <|
  consChunk 288 0x8000000000004e781a51c3068000000000005ca1ee71421b8000000000003b70c0d2ae90 <|
  consChunk 288 0x8000000000000342c377bc168000000000004a3b4a8bdc4d8000000000004b6398d5055f <|
  consChunk 288 0x80000000000048ed2d40ed29800000000000184736e9d3dc80000000000080d6850beb34 <|
  consChunk 288 0x8000000000006ab4e3a13af68000000000000f9f008c1bad8000000000006bab85d028c1 <|
  consChunk 288 0x80000000000000000005b7178000000000005c6284255f408000000000000ca2cededde2 <|
  0x80000000000027d837f47513800000000000031f93ed9f3380000000000000000310729d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8028` pass. -/
theorem node8028_first : firstCheck 8028 node8028 = true := by
  cega

/-- The fields `13` to `24` of the node `8028` pass. -/
theorem node8028_second : fieldsCheck 13 12 8028 node8028 = true := by
  cega

/-- The stored value of the node `8029`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8029 : ℕ :=
  consChunk 288 0x80000000000000000944a39e8000000000000000097597717ffffffffffffffff765b79b <|
  consChunk 288 0x8000000000000000083950f37ffffffffffffffff7adca7c7ffffffffffffffff756a356 <|
  consChunk 288 0x7ffffffffffffffff817c3ed800000000000000002aee75c7ffffffffffffffff82b18f9 <|
  consChunk 288 0x8000000000000000052034047ffffffffffffffff95c6b8e800000000000000007bbc527 <|
  consChunk 288 0x7ffffffffffffffffa3b9fef800000000000000005f4c720800000000000000006619b95 <|
  consChunk 288 0x7ffffffffffffffff86238988000000000000000010d93ff7ffffffffffffffffa35cfe1 <|
  consChunk 288 0x800000000000000006fb9aa8800000000000000005b80cb88000000000000000034fe890 <|
  consChunk 288 0x7ffffffffffffffffd9d1748800000000000000006f41b9a7ffffffffffffffffd5da856 <|
  consChunk 288 0x800000000000b4e3da005fd58000000000009ba9b39d9ef77ffffffffffffffff986a7bc <|
  consChunk 288 0x8000000000007f6051143c4d8000000000008fc1b63120c9800000000000ad781783cb8d <|
  consChunk 288 0x8000000000000c2b99e8ca2e800000000000668a7ca22ba4800000000000773b17e93045 <|
  consChunk 288 0x80000000000041504fb0d2fc8000000000005afcd423152c80000000000063e3627c5480 <|
  consChunk 288 0x8000000000002c530814cf388000000000003a3108a9cdeb80000000000024bfca3f4d06 <|
  consChunk 288 0x800000000000037d0c9c3d828000000000002a9f8f0522598000000000002ef567f84a48 <|
  consChunk 288 0x8000000000002b59701b31068000000000000dd964eef7368000000000004b03a38d7808 <|
  consChunk 288 0x8000000000003ce3a01da85680000000000009c843b1d5ec8000000000003d5e4bb9ab7b <|
  consChunk 288 0x800000000000000000033734800000000000349fd7b6b2108000000000000791bd8d8e2d <|
  0x80000000000028ed375f93518000000000000349d487eb0a8000000000000000022ec1f1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8029` pass. -/
theorem node8029_first : firstCheck 8029 node8029 = true := by
  cega

/-- The fields `13` to `24` of the node `8029` pass. -/
theorem node8029_second : fieldsCheck 13 12 8029 node8029 = true := by
  cega

/-- The stored value of the node `8030`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8030 : ℕ :=
  consChunk 288 0x80000000000000000422900f8000000000000000043855177ffffffffffffffffc2961f7 <|
  consChunk 288 0x800000000000000003ab18047ffffffffffffffffc49bc217ffffffffffffffffc22ce4f <|
  consChunk 288 0x7ffffffffffffffffc794b3580000000000000000132676d7ffffffffffffffffc81d1e1 <|
  consChunk 288 0x80000000000000000248d1617ffffffffffffffffd0a38db80000000000000000372bd01 <|
  consChunk 288 0x7ffffffffffffffffd6dc8c7800000000000000002a620c6800000000000000002d8502f <|
  consChunk 288 0x7ffffffffffffffffc9b706a80000000000000000078da357ffffffffffffffffd6c001f <|
  consChunk 288 0x8000000000000000031c02798000000000000000028c949b80000000000000000179420f <|
  consChunk 288 0x7ffffffffffffffffeef9abb80000000000000000318e22d7ffffffffffffffffed328f5 <|
  consChunk 288 0x800000000000b2251c3ec0108000000000009e6691a70e507ffffffffffffffffd1dbe7e <|
  consChunk 288 0x8000000000006f8f3da9d43980000000000083dce5a1f000800000000000a71141e39368 <|
  consChunk 288 0x80000000000009a033320c788000000000004fcf97172b0a80000000000063397c5d8e0d <|
  consChunk 288 0x8000000000002a5c9fc586658000000000003db9cef8481680000000000048ef9143c868 <|
  consChunk 288 0x80000000000013ede72e8350800000000000236a0dfa62d8800000000000158506e8b157 <|
  consChunk 288 0x800000000000045192eeb2cb800000000000141056fd99aa8000000000001bfbdf30e174 <|
  consChunk 288 0x80000000000016b417aa487680000000000006727e28b76e80000000000024e9677b75d5 <|
  consChunk 288 0x8000000000001bfdc6e808c980000000000005edb5277ee68000000000001c2838286bf8 <|
  consChunk 288 0x800000000000000000016df080000000000018080b06265a800000000000041550d696cf <|
  0x80000000000029340c1bc17a8000000000000353bf28d7ec80000000000000000170246f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8030` pass. -/
theorem node8030_first : firstCheck 8030 node8030 = true := by
  cega

/-- The fields `13` to `24` of the node `8030` pass. -/
theorem node8030_second : fieldsCheck 13 12 8030 node8030 = true := by
  cega

/-- The stored value of the node `8031`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node8031 : ℕ :=
  consChunk 288 0x8000000000000000010948d98000000000000000010ebab17fffffffffffffffff09bcf1 <|
  consChunk 288 0x800000000000000000eb4fb87fffffffffffffffff11e0cc7fffffffffffffffff081d56 <|
  consChunk 288 0x7fffffffffffffffff1dd7bc8000000000000000004cc6e87fffffffffffffffff1ff680 <|
  consChunk 288 0x8000000000000000009275337fffffffffffffffff422d56800000000000000000dd21bc <|
  consChunk 288 0x7fffffffffffffffff5b204b800000000000000000a999ab800000000000000000b66ed0 <|
  consChunk 288 0x7fffffffffffffffff268d138000000000000000001e60387fffffffffffffffff5ace80 <|
  consChunk 288 0x800000000000000000c73c5d800000000000000000a3700e8000000000000000005e6072 <|
  consChunk 288 0x7fffffffffffffffffbbc447800000000000000000c67c347fffffffffffffffffb49d8f <|
  consChunk 288 0x800000000000be1a60a63d4d800000000000ac89da4954557fffffffffffffffff472ec2 <|
  consChunk 288 0x8000000000006d5e461b632680000000000085ec94606569800000000000af9ae7043d18 <|
  consChunk 288 0x80000000000008a1b7dbeb62800000000000468494f8e7d68000000000005d3c9500b25a <|
  consChunk 288 0x8000000000001e22ef2a682a8000000000002eb535d8374e8000000000003c492c138840 <|
  consChunk 288 0x800000000000054c8d89ccb480000000000016cde8e8e8e28000000000000cf334d57d84 <|
  consChunk 288 0x800000000000053052f3577980000000000006911011cf3d8000000000001160c4da9f13 <|
  consChunk 288 0x8000000000000aa05d8b4fa88000000000000209a0e7f25d8000000000000e4cef61cdb4 <|
  consChunk 288 0x800000000000083558b7d10580000000000003ce0810f8e280000000000008328ce297fb <|
  consChunk 288 0x800000000000000000005b7f80000000000006d087593f8b800000000000021329cebf2a <|
  0x8000000000002865bddcd72280000000000003316bd2d2cb800000000000000000bfc9dd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8031` pass. -/
theorem node8031_first : firstCheck 8031 node8031 = true := by
  cega

/-- The fields `13` to `24` of the node `8031` pass. -/
theorem node8031_second : fieldsCheck 13 12 8031 node8031 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
