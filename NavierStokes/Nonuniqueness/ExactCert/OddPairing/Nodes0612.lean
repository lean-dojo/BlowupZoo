/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0600
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4896` to `4903` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4896` to `4903`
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

* `node4896` to `node4903`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4896_first`, `_second` to `node4903_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4896`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4896 : ℕ :=
  consChunk 288 0x7ffffffffff9465dcea68ed37ffffffffff48e9e8614fc30800000000007c9e001a82da7 <|
  consChunk 288 0x7ffffffffffd279e11493289800000000004345134487e9f8000000000045e5d1e3e6e2e <|
  consChunk 288 0x800000000001d6de61e7ea737fffffffffff18f2e64aec1d8000000000026c4b30b8c493 <|
  consChunk 288 0x7fffffffffff8e03f784186480000000000125edf613ca5d7ffffffffffe9297ce5f807a <|
  consChunk 288 0x800000000000bea6c54db5ba800000000000904bd3f8685a7fffffffffff331b7fe6c71a <|
  consChunk 288 0x80000000000033eb7b0adcea7fffffffffff54a4f7828ef37fffffffffffec65b320eaa7 <|
  consChunk 288 0x800000000000174eb56d6c487fffffffffff8e4c86532e48800000000000616f6047d0d5 <|
  consChunk 288 0x8000000000004e47ec700d598000000000001745d6531a9d800000000000781b1dcf1f04 <|
  consChunk 288 0x80000051359d1d5a7cc6d6d080000020f828f21f697d96c07ffffffffffffa5eaaeb4216 <|
  consChunk 288 0x8000000b04d40fbe4d5bb0588000000cac1e048e286bc64c8000001ecb36a4bfb1b2e580 <|
  consChunk 288 0x80000000ab68304c933f976d800000035b20b4ef745425cd80000005de15fe56b9e13a37 <|
  consChunk 288 0x80000000c69f704972ff44c6800000014236d77b3a96b0ef800000026cc72c6c4df302cf <|
  consChunk 288 0x800000003befe90c723392118000000063cf9e8db5e91737800000004165b9dca4331620 <|
  consChunk 288 0x8000000054a6dccb7f06f6878000000000409e2368df4d33800000004d4bc2102294968e <|
  consChunk 288 0x8000000018e090a2fd1e7d69800000001c0a0af6f2c3fc4e8000000009df566e6674dc05 <|
  consChunk 288 0x8000000000f968e5ee6ae154800000002822dd04ee00ac658000000000e3ffb9876f1b9f <|
  consChunk 288 0x80000000000025c68101e06f800000000038fbfe666a273e80000000102f40d196351723 <|
  0x80000000003d353f5f99324680000000003b015ec345af6e8000000000000005fefa0fe8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4896` pass. -/
theorem node4896_first : firstCheck 4896 node4896 = true := by
  cega

/-- The fields `13` to `24` of the node `4896` pass. -/
theorem node4896_second : fieldsCheck 13 12 4896 node4896 = true := by
  cega

/-- The stored value of the node `4897`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4897 : ℕ :=
  consChunk 288 0x7ffffffffff90883c072c4287ffffffffff42471d9624ea780000000000812744e82de4e <|
  consChunk 288 0x7ffffffffffd0d62766e5a048000000000045b1a003537ae800000000004862270dd3478 <|
  consChunk 288 0x800000000001e7f67a7f917c7fffffffffff104054b3e69c800000000002822c7ec49260 <|
  consChunk 288 0x7fffffffffff89e78ec6f22d8000000000013080641ce7367ffffffffffe85a720a4352c <|
  consChunk 288 0x800000000000c55dfb729ead8000000000009569d527cd1d7fffffffffff2ba6bd32df2c <|
  consChunk 288 0x80000000000035ee99931b7f7fffffffffff4e70a5fec5277fffffffffffeb7fb3a67621 <|
  consChunk 288 0x800000000000186d27151cc17fffffffffff8a2f3722d3bd80000000000064bfac536dd3 <|
  consChunk 288 0x8000000000005118b9dc85d18000000000001804c9f878068000000000007c656d869ea5 <|
  consChunk 288 0x80000054117900e0204139708000002246e921e963b78ad87ffffffffffffa5f7c7bab12 <|
  consChunk 288 0x8000000b626b13c15bef0d7c8000000d0dbbb72f7271de368000001faef1161a4c425dc0 <|
  consChunk 288 0x80000000b061462e2df39be580000003788f4aafa9de9a5480000006077193a932ba7170 <|
  consChunk 288 0x80000000cddd584300c44fcf800000014c124d07d8070129800000027ecfb6398abbc04f <|
  consChunk 288 0x800000003d9ab094da88959d80000000669335a56620f1c68000000042906ab2e6c963ca <|
  consChunk 288 0x80000000571888caa0405d718000000000440ab8c66804018000000050544f7cd8176298 <|
  consChunk 288 0x8000000019cd6b1333b7dca6800000001cbcb56fb239aa01800000000a05b0820a50a268 <|
  consChunk 288 0x80000000010360dbffdcc5fd80000000297784a3e24f860f8000000000ed6e660c75e4f5 <|
  consChunk 288 0x80000000000026e84dcde93880000000003a2031f2b9f756800000001084f3551ff0d8d1 <|
  0x80000000003e6301c9890dce80000000003c23aac551f66c80000000000000061689003e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4897` pass. -/
theorem node4897_first : firstCheck 4897 node4897 = true := by
  cega

/-- The fields `13` to `24` of the node `4897` pass. -/
theorem node4897_second : fieldsCheck 13 12 4897 node4897 = true := by
  cega

/-- The stored value of the node `4898`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4898 : ℕ :=
  consChunk 288 0x7ffffffffff8ca54b24ea2f37ffffffffff3b92280ae2eab8000000000085c49ba387ca8 <|
  consChunk 288 0x7ffffffffffcf30f70d1f4fd800000000004823f49822641800000000004ae22d3a8cc0d <|
  consChunk 288 0x800000000001f9259cb574ae7fffffffffff0786e8da2ad08000000000029847e056fd57 <|
  consChunk 288 0x7fffffffffff85da1b4741e98000000000013b33ec5a821c7ffffffffffe789fe5597b07 <|
  consChunk 288 0x800000000000cc2bfea2233b8000000000009a8bcc9df6517fffffffffff24254af0ce08 <|
  consChunk 288 0x80000000000037f10d614d5f7fffffffffff48357d5feec07fffffffffffea90a919aaf0 <|
  consChunk 288 0x8000000000001993ba7f7ddc7fffffffffff86043c180d4f800000000000680ff6b84a6f <|
  consChunk 288 0x80000000000053eb77e78ac280000000000018c2f49cf23b80000000000080b740d20849 <|
  consChunk 288 0x80000056ebb82c12807a6110800000239961347b6694b3607ffffffffffffa60392933b2 <|
  consChunk 288 0x8000000bbf6f7da4cec13d668000000d6e138ba483c59398800000208f1f1c7977ea8840 <|
  consChunk 288 0x80000000b53d3e1d34c21ef18000000395eba7df864adef6800000062fff372900c5247d <|
  consChunk 288 0x80000000d5196e0c7f5677e28000000155d6b9ace0876f7c80000002908cc82885fc25ff <|
  consChunk 288 0x800000003f3c9d3ca246620780000000694f84847c31d32a8000000043a589b80d2da584 <|
  consChunk 288 0x80000000597cc744413fb043800000000047be402f31dff2800000005361396e603aaf34 <|
  consChunk 288 0x800000001abd73925d85745a800000001d6a9c8abe4a5d7c800000000a296bde93fafa60 <|
  consChunk 288 0x80000000010d7bc9285d9a04800000002ac64908910debaf8000000000f73927bf07a84a <|
  consChunk 288 0x80000000000028121774d33c80000000003b2040cb600aee8000000010d94c3b874929f5 <|
  0x80000000003f88f4cda879d780000000003d3e3c50a471b880000000000000062e10ac0f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4898` pass. -/
theorem node4898_first : firstCheck 4898 node4898 = true := by
  cega

/-- The fields `13` to `24` of the node `4898` pass. -/
theorem node4898_second : fieldsCheck 13 12 4898 node4898 = true := by
  cega

/-- The stored value of the node `4899`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4899 : ℕ :=
  consChunk 288 0x7ffffffffff88c094f4734f27ffffffffff34d0b5557f920800000000008a72b7e15285e <|
  consChunk 288 0x7ffffffffffcd8be0bc626d9800000000004a99f8ca69dca800000000004d639a561f614 <|
  consChunk 288 0x8000000000020a5baf6e0fe77ffffffffffefecf9e4a47d3800000000002ae8b219269db <|
  consChunk 288 0x7fffffffffff81e16e78346c80000000000145ff8c203f7e7ffffffffffe6b8d46a5a7bf <|
  consChunk 288 0x800000000000d30b4f4e2f7a8000000000009faca7f1f4857fffffffffff1c9d0d419042 <|
  consChunk 288 0x80000000000039f0e14eb45c7fffffffffff41f9b4eb61147fffffffffffe9985f7eff3d <|
  consChunk 288 0x8000000000001ac22c7d93a97fffffffffff81ce46d36c0a8000000000006b5cd3c92f83 <|
  consChunk 288 0x80000000000056be04ff0dba800000000000197f9a644c01800000000000850c176ceee2 <|
  consChunk 288 0x80000059c1955226e34bee5080000024ee8024a6909876887ffffffffffffa6124bc12a7 <|
  consChunk 288 0x8000000c1b848430e193a20e8000000dccbceb8ca18eced2800000216accdb3d1921d7f8 <|
  consChunk 288 0x80000000b9f6393c64ecc38e80000003b31983fa4800e223800000065790a6b6abceb42e <|
  consChunk 288 0x80000000dc4cb48a13db3091800000015f7a081db6d3e7c580000002a1eae34dfdb656a0 <|
  consChunk 288 0x8000000040d3c7e2a48f688a800000006c01e63c200054aa8000000044a348a61ccf0fc7 <|
  consChunk 288 0x800000005bd0cc02a2e19ff180000000004bbe891a50d78880000000566fac002433658c <|
  consChunk 288 0x800000001baffca0011d015a800000001e12e7ea1fabfe30800000000a4a5eb46c0313a3 <|
  consChunk 288 0x800000000117ae700564eca9800000002c0d9283698dcacd800000000101616901a17641 <|
  consChunk 288 0x8000000000002943d668e3eb80000000003bf9430f43554a80000000112c010017e03c3c <|
  0x800000000040a66fbba9c5ec80000000003e506efb219673800000000000000645a73319

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4899` pass. -/
theorem node4899_first : firstCheck 4899 node4899 = true := by
  cega

/-- The fields `13` to `24` of the node `4899` pass. -/
theorem node4899_second : fieldsCheck 13 12 4899 node4899 = true := by
  cega

/-- The stored value of the node `4900`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4900 : ℕ :=
  consChunk 288 0x7ffffffffff84dde5a4feb0d7ffffffffff2e08e953e6875800000000008f2df9e5c2942 <|
  consChunk 288 0x7ffffffffffcbe890d085963800000000004d116a07ad269800000000004fe3f9a17a1fb <|
  consChunk 288 0x8000000000021b87746afd057ffffffffffef62408efac3b800000000002c4e28fcfa7b4 <|
  consChunk 288 0x7fffffffffff7e039f0441ab80000000000150d97d14a1387ffffffffffe5e7b47d68a37 <|
  consChunk 288 0x800000000000d9f5e9ed8d99800000000000a4c6fcd1cf747fffffffffff15145709042d <|
  consChunk 288 0x8000000000003bec0b905f607fffffffffff3bc3edd5bf327fffffffffffe896aa8a76c8 <|
  consChunk 288 0x8000000000001bf8306a27a07fffffffffff7d9050c3daba8000000000006ea29edfcac2 <|
  consChunk 288 0x800000000000598e1c45d2e68000000000001a39ebbeefb3800000000000895f1f494c5c <|
  consChunk 288 0x8000005c9027ea0d7e2ac3d0800000264520d8f9c4d753087ffffffffffffa628653d139 <|
  consChunk 288 0x8000000c76493d381ba8d9668000000e294b6059b3365e5c8000002240fe553ab8c1a860 <|
  consChunk 288 0x80000000be8635cc73cbeed880000003cffb2563bbfc2221800000067df6353c9d386d30 <|
  consChunk 288 0x80000000e36fd41bebbda2718000000168f1af9c671d358d80000002b2d5e2d39afa63b6 <|
  consChunk 288 0x80000000425e3cba61421ab4800000006ea795877486f1d4800000004587dfec4cef5940 <|
  consChunk 288 0x800000005e11ba4c2a60c6d680000000005011a9c416536f80000000597ca42adfaa84d1 <|
  consChunk 288 0x800000001ca44767b2162297800000001eb4ba7b8688b607800000000a685f76ee41239d <|
  consChunk 288 0x800000000121ec5d4d245c5c800000002d4bc07c64ab426680000000010be85c54589a3f <|
  consChunk 288 0x8000000000002a7d7c0b00da80000000003ca8cc1aad51c480000000117cc2f398f30533 <|
  0x800000000041bac7dfc28c4f80000000003f599c78dedcec80000000000000065d9e4706

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4900` pass. -/
theorem node4900_first : firstCheck 4900 node4900 = true := by
  cega

/-- The fields `13` to `24` of the node `4900` pass. -/
theorem node4900_second : fieldsCheck 13 12 4900 node4900 = true := by
  cega

/-- The stored value of the node `4901`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4901 : ℕ :=
  consChunk 288 0x7ffffffffff810149e46ccba7ffffffffff27415cecfcdff8000000000093f26e01ddd43 <|
  consChunk 288 0x7ffffffffffca48ceaf8ea1b800000000004f87dbc711cd9800000000005260ac8c342d0 <|
  consChunk 288 0x8000000000022c968d2647587ffffffffffeed8e5167a2ac800000000002db38fd2a82d7 <|
  consChunk 288 0x7fffffffffff7a47041ae1778000000000015bb73587e9ac7ffffffffffe5176c17606d7 <|
  consChunk 288 0x800000000000e0e546d632c2800000000000a9d50b2c01197fffffffffff0d91e7f2cdce <|
  consChunk 288 0x8000000000003de06f5bba767fffffffffff359b30b002da7fffffffffffe78b66b0d4af <|
  consChunk 288 0x8000000000001d356f83f7837fffffffffff794d9bf0e6c980000000000071dd7c273caa <|
  consChunk 288 0x8000000000005c5956294e818000000000001af1055140e48000000000008dab3671cf05 <|
  consChunk 288 0x8000005f5466bd82ea734de0800000279c0a9c625b1541f07ffffffffffffa64a8213734 <|
  consChunk 288 0x8000000ccf58f7dba4a6cb468000000e834f0f724feb1ddc8000002310b076a4275ab788 <|
  consChunk 288 0x80000000c2e716f25976919080000003ec717e57254ec16780000006a2ff04a5008f3d18 <|
  consChunk 288 0x80000000ea7b20ab25c23ce4800000017232c0ff075b4d0480000002c3391243ec5f4a98 <|
  consChunk 288 0x8000000043d9fd8c2eb34f5280000000713db02c902de7d78000000046519247b1b4627b <|
  consChunk 288 0x80000000603ca843e7d9f391800000000054bdf474549f7a800000005c84f26c160aa22c <|
  consChunk 288 0x800000001d998433a6d6af10800000001f4f33994360cd37800000000a834532a96c228f <|
  consChunk 288 0x80000000012c27ee1165ac0a800000002e7f2b64a1826537800000000116ceec9714a4a3 <|
  consChunk 288 0x8000000000002bbef23794c280000000003d2ce94e02714e8000000011cb3f9846907118 <|
  0x800000000042c550e0fed95f800000000040591cf93a21b780000000000000067589b7df

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4901` pass. -/
theorem node4901_first : firstCheck 4901 node4901 = true := by
  cega

/-- The fields `13` to `24` of the node `4901` pass. -/
theorem node4901_second : fieldsCheck 13 12 4901 node4901 = true := by
  cega

/-- The stored value of the node `4902`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4902 : ℕ :=
  consChunk 288 0x7ffffffffff7d2f0d4f967c27ffffffffff20811bfa749368000000000098bbcc8d87c82 <|
  consChunk 288 0x7ffffffffffc8ae7bee4418f8000000000051fab8422e4ef8000000000054d6ebe43f874 <|
  consChunk 288 0x8000000000023d7582629dbb7ffffffffffee5192fcc22ef800000000002f177c6c30c47 <|
  consChunk 288 0x7fffffffffff76b22fb1422f800000000001668d6a5f062b7ffffffffffe448d5bc2c823 <|
  consChunk 288 0x800000000000e7d25b01d12f800000000000aed0c01d61d67fffffffffff061ce9a73ab3 <|
  consChunk 288 0x8000000000003fcbdee220e37fffffffffff2f86e9c84f407fffffffffffe6767a5e5331 <|
  consChunk 288 0x8000000000001e79883ea7457fffffffffff7509b370963080000000000075095ae7b402 <|
  consChunk 288 0x8000000000005f1d292325788000000000001ba3efdb806f80000000000091eaedc4170a <|
  consChunk 288 0x800000620b2aef9434c8f11080000028f1f1c9d033cd1bb87ffffffffffffa67d6eff619 <|
  consChunk 288 0x8000000d264ba77846982c488000000eda554a072f59ba2080000023d8da45ab1afc6260 <|
  consChunk 288 0x80000000c712ad77400efede80000004085c4fff6fe665b580000006c67948ffbe252382 <|
  consChunk 288 0x80000000f166a131df35b757800000017b31f64e9da1d75180000002d2ff47f62c4c8638 <|
  consChunk 288 0x8000000045450430372086df8000000073c13b37d687ebc48000000046feb0c85e37000d <|
  consChunk 288 0x80000000624ea2c5b664911b800000000059c9e95fa6d1fc800000005f853e2315adccff <|
  consChunk 288 0x800000001e8ed3239fc73421800000001fe17046c25839e6800000000a9ae80122d4fa61 <|
  consChunk 288 0x8000000001365256b16da4c3800000002fa626de3608056180000000012215a9bd88430a <|
  consChunk 288 0x8000000000002d081ad56cc280000000003d841d49bf073780000000121721141736edc9 <|
  0x800000000043c55e1f5a3d9f8000000000414e478fa9185480000000000000068e2ba338

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4902` pass. -/
theorem node4902_first : firstCheck 4902 node4902 = true := by
  cega

/-- The fields `13` to `24` of the node `4902` pass. -/
theorem node4902_second : fieldsCheck 13 12 4902 node4902 = true := by
  cega

/-- The stored value of the node `4903`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4903 : ℕ :=
  consChunk 288 0x7ffffffffff796bb84654f4d7ffffffffff19cfa25729af6800000000009d857a924b135 <|
  consChunk 288 0x7ffffffffffc71b9333e4b048000000000054674189f1167800000000005743c95b2b529 <|
  consChunk 288 0x8000000000024e0fcea983767ffffffffffedccfe4d35b528000000000030786ddc18bdb <|
  consChunk 288 0x7fffffffffff734be7ac8161800000000001715012d13fa87ffffffffffe37cd87a7efd5 <|
  consChunk 288 0x800000000000eeb599d55353800000000000b3b3b9abec017ffffffffffefebcec4c3d7b <|
  consChunk 288 0x80000000000041ac1d990c9f7fffffffffff298ee464b2647fffffffffffe557d75e25fe <|
  consChunk 288 0x8000000000001fc40d850d257fffffffffff70c86b94484d8000000000007821f8520e2d <|
  consChunk 288 0x80000000000061d6ea8e4b548000000000001c51a020345680000000000096188ca437ab <|
  consChunk 288 0x80000064b1337047c87ebb408000002a4578aa8759a2f6e87ffffffffffffa6c6168a57f <|
  consChunk 288 0x8000000d7ab65d1059b8534a8000000f2de92cc353f17c7080000024986e35ef51905198 <|
  consChunk 288 0x80000000cb02c14dfbe5cac580000004239a525ed7a8abb180000006e83292e857246042 <|
  consChunk 288 0x80000000f82a1888200d889a8000000183e3c42775c53b7680000002e21302d2df057f6d <|
  consChunk 288 0x80000000469d45445df1799580000000762f27c15b7c399f80000000478d9f16bdd35284 <|
  consChunk 288 0x800000006444b1ac46c1ff5f80000000005f3c2564ce416680000000627a097b66750541 <|
  consChunk 288 0x800000001f83451147c14a2280000000206a8c866c3a249d800000000aaf218bd6ef49d3 <|
  consChunk 288 0x8000000001405babe85044078000000030bf041922cef88b80000000012dbcb3a2b1506b <|
  consChunk 288 0x8000000000002e58cf67747080000000003dad5937de73258000000012600eae91472095 <|
  0x800000000044ba596651b93d8000000000423872a53025848000000000000006a7633aae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4903` pass. -/
theorem node4903_first : firstCheck 4903 node4903 = true := by
  cega

/-- The fields `13` to `24` of the node `4903` pass. -/
theorem node4903_second : fieldsCheck 13 12 4903 node4903 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
