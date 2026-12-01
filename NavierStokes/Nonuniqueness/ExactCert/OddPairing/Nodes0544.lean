/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0532
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4352` to `4359` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4352` to `4359`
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

* `node4352` to `node4359`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4352_first`, `_second` to `node4359_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4352`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4352 : ℕ :=
  consChunk 288 0x80000000000002fa3a297c9880000000000003452636f25c7ffffffffffffcd112571d44 <|
  consChunk 288 0x800000000000018898cbb1367ffffffffffffe16cc0fa2267ffffffffffffd9f5e580ad2 <|
  consChunk 288 0x7fffffffffffff1b248c2405800000000000005fdf224eb77ffffffffffffedcafa3852d <|
  consChunk 288 0x8000000000000048695623cc7fffffffffffff80f7ee8f6580000000000000adb8717be7 <|
  consChunk 288 0x7fffffffffffffa354a81a017fffffffffffffbcf35dc652800000000000006242d6d418 <|
  consChunk 288 0x7fffffffffffffdfa033ec198000000000000055063569c28000000000000010c9a6c0eb <|
  consChunk 288 0x7ffffffffffffff64c40f39f800000000000003448b66c1f7fffffffffffffca2995268a <|
  consChunk 288 0x7fffffffffffffd97735335c7ffffffffffffffad0d0c25a7fffffffffffffcc3f3752a2 <|
  consChunk 288 0x80000006d945b1618b5399ce8000000774ad4861278cc8d2800000000000000456cb002f <|
  consChunk 288 0x800000014c8e6ce82efb4ff1800000025832f0d2d2f8824780000004972f227a10ccc573 <|
  consChunk 288 0x800000000d060425bd389da480000000740933167f5c678b80000000cbbe2fff4696957f <|
  consChunk 288 0x800000001b749cf3e9f89d1d800000003146250b611996bc80000000501a87d126795192 <|
  consChunk 288 0x800000000959efb34979d036800000000f818eeaae17a5248000000007e73e4be7ed7cce <|
  consChunk 288 0x8000000008f7db09e4e469cf80000000005a9c006c6d9a64800000000c47390244c6771c <|
  consChunk 288 0x8000000003c0d5c6712fc50e8000000003225114cd1034b280000000018b56f39ce2df98 <|
  consChunk 288 0x800000000012046770ecaeef80000000043b65095a9b1b6480000000002c1bcc66caf419 <|
  consChunk 288 0x800000000000000027f5ada180000000000e29583c46205d8000000002d08ed784607ce0 <|
  0x8000000000083cac75b217f48000000000083ccce4c65efb800000000000000002fa0db0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4352` pass. -/
theorem node4352_first : firstCheck 4352 node4352 = true := by
  cega

/-- The fields `13` to `24` of the node `4352` pass. -/
theorem node4352_second : fieldsCheck 13 12 4352 node4352 = true := by
  cega

/-- The stored value of the node `4353`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4353 : ℕ :=
  consChunk 288 0x8000000000000304473a8b64800000000000035207577de27ffffffffffffcc352cc2ce0 <|
  consChunk 288 0x800000000000018c5620460c7ffffffffffffe120128344c7ffffffffffffd989dcbf12b <|
  consChunk 288 0x7fffffffffffff189d33f7218000000000000060dd672d2e7ffffffffffffed9c7f24b28 <|
  consChunk 288 0x8000000000000049254228a47fffffffffffff7f7cc46cc380000000000000afb9d66cdb <|
  consChunk 288 0x7fffffffffffffa26e7f4dcd7fffffffffffffbc054e769f800000000000006353c2dcbc <|
  consChunk 288 0x7fffffffffffffdf46dc2d9a8000000000000055c1cbf2408000000000000010e1042c36 <|
  consChunk 288 0x7ffffffffffffff6385171aa8000000000000034d13310b37fffffffffffffc9c6ea09df <|
  consChunk 288 0x7fffffffffffffd8f06d04437ffffffffffffffabc8d13387fffffffffffffcba321a2d3 <|
  consChunk 288 0x80000006d505e015030685bc8000000771b7f6ce761d841480000000000000046fc76924 <|
  consChunk 288 0x800000014ac2226a27320a3880000002553b67bb099b63608000000492c4e3b9e3fa71e5 <|
  consChunk 288 0x800000000cfa652fe271dce1800000007397885eafb06b9780000000cabf57b8b4dac1c3 <|
  consChunk 288 0x800000001b597c8c81012ac180000000311ee56e3f5e407a800000004fdddf0a5ef305a1 <|
  consChunk 288 0x80000000094fb98c9063ce23800000000f6b1c1ff00c1eae8000000007dd41a5773d6029 <|
  consChunk 288 0x8000000008e7b8452a32eae9800000000059ca253779352f800000000c322ce16a9a64fb <|
  consChunk 288 0x8000000003bed59c1825e46f80000000031d845fc7d0ca0480000000018a5e1923d2d453 <|
  consChunk 288 0x800000000011e4fa1538220d80000000043a462fd6fff91c80000000002c09b6e23ec888 <|
  consChunk 288 0x80000000000000002829c93e80000000000e7d7ceda9aebd8000000002d14ae8b0e5e734 <|
  0x8000000000083c8ae15a13f88000000000083cacbcd4ac60800000000000000002fc38e9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4353` pass. -/
theorem node4353_first : firstCheck 4353 node4353 = true := by
  cega

/-- The fields `13` to `24` of the node `4353` pass. -/
theorem node4353_second : fieldsCheck 13 12 4353 node4353 = true := by
  cega

/-- The stored value of the node `4354`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4354 : ℕ :=
  consChunk 288 0x800000000000030e36320dd4800000000000035ecc67d5377ffffffffffffcb5aa8811b0 <|
  consChunk 288 0x8000000000000190064623167ffffffffffffe0d49aa4bea7ffffffffffffd91f6e37f2b <|
  consChunk 288 0x7fffffffffffff161caefe118000000000000061d90672547ffffffffffffed6e89b4ce1 <|
  consChunk 288 0x8000000000000049dd7401d87fffffffffffff7e077e5ee880000000000000b1b48a4ad2 <|
  consChunk 288 0x7fffffffffffffa18c17ab5f7fffffffffffffbb1a38ee8180000000000000646010d656 <|
  consChunk 288 0x7fffffffffffffdeedd5bc9c80000000000000567a6bd37a8000000000000010f705d0dc <|
  consChunk 288 0x7ffffffffffffff62416ba40800000000000003558e488ee7fffffffffffffc965a22458 <|
  consChunk 288 0x7fffffffffffffd86b7c23447ffffffffffffffaa77bccd37fffffffffffffcb080b212c <|
  consChunk 288 0x80000006d0ba7f3943d5fac8800000076eb59a81385cebe480000000000000048973c725 <|
  consChunk 288 0x8000000148f6d00e042ff00680000002524362eaa08f1f2d800000048e5510a66533d130 <|
  consChunk 288 0x800000000ceec5fed2e67b7f8000000073260f1ae7a8143280000000c9c1550b8ced0f3e <|
  consChunk 288 0x800000001b3e02d57f3d64078000000030f73124c8c8d9e7800000004fa0dea0e4e7712d <|
  consChunk 288 0x8000000009457c8f6aa85ad7800000000f54842b7f3cfabb8000000007d32a199023eeeb <|
  consChunk 288 0x8000000008d7c3b189052d50800000000058fc00a528d626800000000c1d326a69c88cbf <|
  consChunk 288 0x8000000003bcd7cc7849a219800000000318cba33c40238c80000000018976c66fc90cd9 <|
  consChunk 288 0x800000000011c9156b794c438000000004391d3c63708d2780000000002bf6fc6956caff <|
  consChunk 288 0x8000000000000000285f570480000000000ed88e7535cbe38000000002d208648cfa13c8 <|
  0x8000000000083c5f74d76d618000000000083c82bdd8feee800000000000000002fe5c85

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4354` pass. -/
theorem node4354_first : firstCheck 4354 node4354 = true := by
  cega

/-- The fields `13` to `24` of the node `4354` pass. -/
theorem node4354_second : fieldsCheck 13 12 4354 node4354 = true := by
  cega

/-- The stored value of the node `4355`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4355 : ℕ :=
  consChunk 288 0x800000000000031806de1207800000000000036b751c2dd17ffffffffffffca819d98af9 <|
  consChunk 288 0x8000000000000193a95a56e07ffffffffffffe08a58272b77ffffffffffffd8b69a8cb6d <|
  consChunk 288 0x7fffffffffffff13a2feba2c8000000000000062d2045a837ffffffffffffed4118d52fc <|
  consChunk 288 0x800000000000004a91f3fafc7fffffffffffff7c981a3b5b80000000000000b3a885e19a <|
  consChunk 288 0x7fffffffffffffa0ad57ab027fffffffffffffba3226ba1d800000000000006567d50a89 <|
  consChunk 288 0x7fffffffffffffde9514214280000000000000573026090180000000000000110ba02fab <|
  consChunk 288 0x7ffffffffffffff60f8b58708000000000000035dfcbc7467fffffffffffffc905b63812 <|
  consChunk 288 0x7fffffffffffffd7e871ae4a7ffffffffffffffa919a34817fffffffffffffca6e015428 <|
  consChunk 288 0x80000006cc644d15bf03bfb1800000076ba6e19710fcc2508000000000000004a3c91c56 <|
  consChunk 288 0x80000001472cb345772f0712800000024f4b48e8d4e1c0408000000489e04d0865dcc1d7 <|
  consChunk 288 0x800000000ce328e7e75db93e8000000072b4dbdf1deed20580000000c8c44cd7bfe892d5 <|
  consChunk 288 0x800000001b223914a791798f8000000030cf15392c29cdf5800000004f639697f8b3fb64 <|
  consChunk 288 0x80000000093b390ef82bce68800000000f3dcef20de809518000000007c8fb2955948d5d <|
  consChunk 288 0x8000000008c7ff49b468f7098000000000583164e885d16e800000000c08501465ffc22e <|
  consChunk 288 0x8000000003badbce2f5d5050800000000314269b3a4b87c4800000000188a1668905aed3 <|
  consChunk 288 0x800000000011b115374672ec800000000437eb3bee16276480000000002be39d808e1661 <|
  consChunk 288 0x8000000000000000289660d680000000000f3a68f4f65d608000000002d2c7402f1ae877 <|
  0x8000000000083c2aa200af368000000000083c4f59a6b41a80000000000000000300786c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4355` pass. -/
theorem node4355_first : firstCheck 4355 node4355 = true := by
  cega

/-- The fields `13` to `24` of the node `4355` pass. -/
theorem node4355_second : fieldsCheck 13 12 4355 node4355 = true := by
  cega

/-- The stored value of the node `4356`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4356 : ℕ :=
  consChunk 288 0x8000000000000321b93ce3a98000000000000378015b69707ffffffffffffc9aa0deda45 <|
  consChunk 288 0x80000000000001973f99b0887ffffffffffffe04147915ec7ffffffffffffd84f5fc9cb6 <|
  consChunk 288 0x7fffffffffffff11300db26d8000000000000063c86e1a4c7ffffffffffffed1429d1ea6 <|
  consChunk 288 0x800000000000004b42d421ae7fffffffffffff7b2e8603a280000000000000b595d5bfd4 <|
  consChunk 288 0x7fffffffffffff9fd21a9b657fffffffffffffb94d1eaf3180000000000000666b30ee4e <|
  consChunk 288 0x7fffffffffffffde3c8517338000000000000057e313473580000000000000111ec5b282 <|
  consChunk 288 0x7ffffffffffffff5faab482b800000000000003665f068ad7fffffffffffffc8a71bff12 <|
  consChunk 288 0x7fffffffffffffd76757405e7ffffffffffffffa7ae7f6fc7fffffffffffffc9d50bb7b2 <|
  consChunk 288 0x80000006c804286e8704f88080000007688c97fa47bc13ee8000000000000004bebe0315 <|
  consChunk 288 0x80000001456416634c7f9df3800000024c53935641a1aaed800000048567592cca736e3a <|
  consChunk 288 0x800000000cd790d673b1679f800000007244085f42f1121c80000000c7c86c9c5a6a4d9f <|
  consChunk 288 0x800000001b062a53d836e7428000000030a6a174783ff509800000004f261ab713caee3b <|
  consChunk 288 0x800000000930ef7b96c9152a800000000f27057e2d88328e8000000007beb8fa2ed49d37 <|
  consChunk 288 0x8000000008b86d6a2bd411be8000000000576a19f9f3a518800000000bf38d160117c918 <|
  consChunk 288 0x8000000003b8e15528f23a9180000000030f9520506bfae1800000000187de706541ec58 <|
  consChunk 288 0x8000000000119d4ec6e8996b800000000436b17f627458b980000000002bcf99a25b793d <|
  consChunk 288 0x800000000000000028cef0c580000000000fa2dd41d517f98000000002d38781f7a7e796 <|
  0x8000000000083becd66b97f08000000000083c12fdd05c68800000000000000003028c84

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4356` pass. -/
theorem node4356_first : firstCheck 4356 node4356 = true := by
  cega

/-- The fields `13` to `24` of the node `4356` pass. -/
theorem node4356_second : fieldsCheck 13 12 4356 node4356 = true := by
  cega

/-- The stored value of the node `4357`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4357 : ℕ :=
  consChunk 288 0x800000000000032b4d61fcdd800000000000038471228d5e7ffffffffffffc8d3fa12558 <|
  consChunk 288 0x800000000000019ac94e57197ffffffffffffdff9646fbd87ffffffffffffd7e9bad92bc <|
  consChunk 288 0x7fffffffffffff0ec3bd43698000000000000064bc547a117ffffffffffffece7b94e946 <|
  consChunk 288 0x800000000000004bf02ab7aa7fffffffffffff79caa8f8c580000000000000b77c8e90e1 <|
  consChunk 288 0x7fffffffffffff9efa3746b07fffffffffffffb86b26306180000000000000676a4b90bd <|
  consChunk 288 0x7fffffffffffffdde414b0a88000000000000058934f5b5a8000000000000011306860ab <|
  consChunk 288 0x7ffffffffffffff5e572c9288000000000000036eb5c240e7fffffffffffffc849c7b089 <|
  consChunk 288 0x7fffffffffffffd6e8337a857ffffffffffffffa6365c6ce7fffffffffffffc93d2f4bad <|
  consChunk 288 0x80000006c39ae6f890c37bfe8000000765677fda578e97e08000000000000004da47d3f0 <|
  consChunk 288 0x80000001439d41d6bc13226a80000002495cb89e7ae418648000000480eaef4d785cac23 <|
  consChunk 288 0x800000000ccc00997a72bee28000000071d3ad5dad7214a780000000c6cde079d828e693 <|
  consChunk 288 0x800000001ae9e1366d71924580000000307de50931fedfbf800000004ee87dfbd6f83ebe <|
  consChunk 288 0x800000000926a05a793ea2b1800000000f103082734abce18000000007b4678dcad148e7 <|
  consChunk 288 0x8000000008a91048e1d6665f800000000056a5ef4e764d21800000000bdef041c5798481 <|
  consChunk 288 0x8000000003b6e80ccbb8f84280000000030b171b752103018000000001872e2aad67e8b9 <|
  consChunk 288 0x8000000000118e1581e38147800000000435716a20c5db9380000000002bbaf12b696e84 <|
  consChunk 288 0x80000000000000002909111280000000001011b6376a9d718000000002d44923a074914b <|
  0x8000000000083ba664cc54628000000000083bcdfd06eeb28000000000000000030498b4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4357` pass. -/
theorem node4357_first : firstCheck 4357 node4357 = true := by
  cega

/-- The fields `13` to `24` of the node `4357` pass. -/
theorem node4357_second : fieldsCheck 13 12 4357 node4357 = true := by
  cega

/-- The stored value of the node `4358`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4358 : ℕ :=
  consChunk 288 0x8000000000000334c35685be8000000000000390c4637b3d7ffffffffffffc7ff6346a5f <|
  consChunk 288 0x800000000000019e46ba83aa7ffffffffffffdfb2aacf8157ffffffffffffd785a930d69 <|
  consChunk 288 0x7fffffffffffff0c5df57e448000000000000065adc5a2697ffffffffffffecbbc464084 <|
  consChunk 288 0x800000000000004c9a0bdcbe7fffffffffffff786c6dfb9f80000000000000b95cbfc41a <|
  consChunk 288 0x7fffffffffffff9e258788f27fffffffffffffb78c42bc0580000000000000686548fa6d <|
  consChunk 288 0x7fffffffffffffdd8bb1fe64800000000000005940f3d1068000000000000011407bb63a <|
  consChunk 288 0x7ffffffffffffff5cfdd22c680000000000000377015917e7fffffffffffffc7edade053 <|
  consChunk 288 0x7fffffffffffffd66b0d08467ffffffffffffffa4b13df9a7fffffffffffffc8a672bde2 <|
  consChunk 288 0x80000006bf292e0b57eb82888000000762382c7f2fdb2c288000000000000004f65be2df <|
  consChunk 288 0x8000000141d86dee285b657f8000000246671684543a6742800000047c6ba288ad01a121 <|
  consChunk 288 0x800000000cc07a391e535113800000007163dcdc8a512a8e80000000c5d4c99895e110fd <|
  consChunk 288 0x800000001acd65e8a7098b74800000003054eb628ebd07e5800000004eaace401996dbaf <|
  consChunk 288 0x80000000091c4c38c8f55623800000000ef956f344630a9e8000000007aa0a03f33a39f0 <|
  consChunk 288 0x800000000899e9744ca3c1b0800000000055e4cbadd85c29800000000bca7ef93e07ed39 <|
  consChunk 288 0x8000000003b4ef58a2cddc12800000000306ac767d2276658000000001869079171c7cca <|
  consChunk 288 0x80000000001183bf632a49f08000000004342c3e828ea48580000000002ba5a8202ab1e2 <|
  consChunk 288 0x80000000000000002944cc2880000000001086bd4cb8b92c8000000002d50bf27356794f <|
  0x8000000000083b5778157d608000000000083b808239bf2c800000000000000003069ce2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4358` pass. -/
theorem node4358_first : firstCheck 4358 node4358 = true := by
  cega

/-- The fields `13` to `24` of the node `4358` pass. -/
theorem node4358_second : fieldsCheck 13 12 4358 node4358 = true := by
  cega

/-- The stored value of the node `4359`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4359 : ℕ :=
  consChunk 288 0x800000000000033e1afc4f9f800000000000039cfae63c0a7ffffffffffffc72c4d500b3 <|
  consChunk 288 0x80000000000001a1b8050c0a7ffffffffffffdf6d189a7df7ffffffffffffd7232a5e800 <|
  consChunk 288 0x7fffffffffffff09feb396be80000000000000669cc776f57ffffffffffffec9049a5048 <|
  consChunk 288 0x800000000000004d4083d6817fffffffffffff7713ccef8f80000000000000bb366773dd <|
  consChunk 288 0x7fffffffffffff9d53ef2d9d7fffffffffffffb6b07b6f6d80000000000000695c42638d <|
  consChunk 288 0x7fffffffffffffdd335336138000000000000059ec1308fc80000000000000114ef63685 <|
  consChunk 288 0x7ffffffffffffff5b9e3a15b8000000000000037f41b70e17fffffffffffffc792c550ab <|
  consChunk 288 0x7fffffffffffffd5efed74097ffffffffffffffa31f0c5427fffffffffffffc810e24244 <|
  consChunk 288 0x80000006baaf5621c8ff0969800000075efee793f304167e800000000000000512f08c71 <|
  consChunk 288 0x800000014015b838a190fecd800000024372e2326026428c8000000477e9c697bf6fbaf2 <|
  consChunk 288 0x800000000cb4fe78ef9869428000000070f49dd58342ae4f80000000c4dd3708d978b356 <|
  consChunk 288 0x800000001ab0bc9cbddc4fa880000000302bb9cafaee0ab2800000004e6d110720b2040f <|
  consChunk 288 0x800000000911f39d264d268e800000000ee27d0647d8d1d880000000079fa20fbf6a4130 <|
  consChunk 288 0x80000000088af975bb02de1a80000000005526b7b7beaac6800000000bb63c70dbc16851 <|
  consChunk 288 0x8000000003b2f6292b63c84e800000000302550c8e0d12f380000000018604be3b8ea4c4 <|
  consChunk 288 0x8000000000117ea82478276f800000000432e2f3597491d180000000002b8fc9186108ba <|
  consChunk 288 0x800000000000000029822c9c80000000001101bd637b32098000000002d5cf74c7ff8b3a <|
  0x8000000000083afffff36d0d8000000000083b2a7d11d0708000000000000000030898f5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4359` pass. -/
theorem node4359_first : firstCheck 4359 node4359 = true := by
  cega

/-- The fields `13` to `24` of the node `4359` pass. -/
theorem node4359_second : fieldsCheck 13 12 4359 node4359 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
