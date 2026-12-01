/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0571
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4664` to `4671` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4664` to `4671`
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

* `node4664` to `node4671`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4664_first`, `_second` to `node4671_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4664`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4664 : ℕ :=
  consChunk 288 0x7ffffffffffffa04f005a8c47fffffffffffefcc471a202f80000000000013752def29e1 <|
  consChunk 288 0x7ffffffffffffc312495849980000000000002e99eaddff0800000000000017f19ed20c3 <|
  consChunk 288 0x80000000000000baad22a7ed7fffffffffffff9fd770ae50800000000000016b155c1c09 <|
  consChunk 288 0x7fffffffffffffff1678f5ee8000000000000142d5b784bb7ffffffffffffe3ee1f7579f <|
  consChunk 288 0x8000000000000045a4341abb800000000000008c140d4cfc7fffffffffffffb79a02060a <|
  consChunk 288 0x8000000000000069cd9db0b67fffffffffffff2a6f49145b8000000000000069dd2440d4 <|
  consChunk 288 0x80000000000000153316c53f7fffffffffffffc2e80d74ec80000000000000bc522a1d02 <|
  consChunk 288 0x800000000000008ed7ba4f357fffffffffffffd35235b6357fffffffffffffcbbfb208b2 <|
  consChunk 288 0x800000037b57fcf853c71c4880000002acfe1a878c89e127800000000000000b8b748121 <|
  consChunk 288 0x8000000095b7a14dc118382b8000000117240a39a2084c1d80000002860fe810974d6566 <|
  consChunk 288 0x80000000069071d21efff504800000004865d14df083514a80000000797ea82ba6f149b8 <|
  consChunk 288 0x800000000e875fe002fdb83d8000000019f97f9bfb771d6480000000253468b687a6331c <|
  consChunk 288 0x80000000049456b72f8391da8000000006e44c099e65244d8000000004b0efa449123c01 <|
  consChunk 288 0x8000000004b44580b5a77ab480000000001fe815fbec12f08000000005762eaa1298615b <|
  consChunk 288 0x8000000002688925923810bb80000000027200c2266ce83480000000014ad961e5d12d0d <|
  consChunk 288 0x800000000012d5f55fd4274180000000023bd7e3015026cb80000000004e20b44cbdbe49 <|
  consChunk 288 0x800000000000001a3a384caa800000000009c8faf00a375780000000013534749fe9a371 <|
  0x80000000000d1b113876c4a280000000000d2afc3591e3b680000000000000002bb5bbe3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4664` pass. -/
theorem node4664_first : firstCheck 4664 node4664 = true := by
  cega

/-- The fields `13` to `24` of the node `4664` pass. -/
theorem node4664_second : fieldsCheck 13 12 4664 node4664 = true := by
  cega

/-- The stored value of the node `4665`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4665 : ℕ :=
  consChunk 288 0x7ffffffffffffa116edc0e887fffffffffffefad5e29102280000000000013a0cad053aa <|
  consChunk 288 0x7ffffffffffffc2fee6d1a1480000000000002eb1ca4e82780000000000001717d2fea1d <|
  consChunk 288 0x80000000000000b9139856577fffffffffffffa1ccff60ea8000000000000162280d6908 <|
  consChunk 288 0x8000000000000004559e4e5d800000000000013fd4374b157ffffffffffffe3aebeaad48 <|
  consChunk 288 0x80000000000000478ba04269800000000000008b0916a2b47fffffffffffffb9d0d72bd6 <|
  consChunk 288 0x8000000000000068990764747fffffffffffff283feed37c800000000000006cb8236e35 <|
  consChunk 288 0x800000000000001405a469da7fffffffffffffc7847b4f4580000000000000bcacc34b9d <|
  consChunk 288 0x8000000000000092c8dc73fb7fffffffffffffd0c86714aa7fffffffffffffcacb6dac6d <|
  consChunk 288 0x800000037fa8417111b7a63f80000002adce5de0e81d582f800000000000000ae4a9f914 <|
  consChunk 288 0x8000000096422e46fb52cc4180000001179265c7eb43d23f80000002881f1ecad5728a21 <|
  consChunk 288 0x800000000691505eae4b09518000000048813d512d257831800000007a067128a1b6eb85 <|
  consChunk 288 0x800000000e8d88124147434f800000001a25b9993197865e800000002548ea1263fe055f <|
  consChunk 288 0x800000000497e1c8fb97c7268000000006e3aa775e3bf37d8000000004aff2eb3e6eb1fb <|
  consChunk 288 0x8000000004bc17920f4e5df080000000001fc03ea0c15ba380000000057e70c352c77877 <|
  consChunk 288 0x800000000265d03b8727f93e800000000274d64bde1b8e0180000000014be789026dcf2c <|
  consChunk 288 0x8000000000124d5db25e907480000000023c4e34eb0ac4f280000000004ee121e2489ed2 <|
  consChunk 288 0x800000000000001ac8a40354800000000009f25a724d0a888000000001399f26d7e9c244 <|
  0x80000000000d2befa3254af080000000000d3c0425a1895d80000000000000002c3b0e4e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4665` pass. -/
theorem node4665_first : firstCheck 4665 node4665 = true := by
  cega

/-- The fields `13` to `24` of the node `4665` pass. -/
theorem node4665_second : fieldsCheck 13 12 4665 node4665 = true := by
  cega

/-- The stored value of the node `4666`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4666 : ℕ :=
  consChunk 288 0x7ffffffffffffa1e3cfb4d2b7fffffffffffef8e00650f1a80000000000013ccaa8cc03f <|
  consChunk 288 0x7ffffffffffffc2ec85b2f8880000000000002ecabcb41a38000000000000163aecc6af2 <|
  consChunk 288 0x80000000000000b78e1025f57fffffffffffffa3c0fcb6e180000000000001590a79c985 <|
  consChunk 288 0x8000000000000009ac3f79f7800000000000013caa990df47ffffffffffffe36f0112612 <|
  consChunk 288 0x80000000000000498c9e4a3e8000000000000089f44d0ef07fffffffffffffbbf4649bd6 <|
  consChunk 288 0x8000000000000067401a32ed7fffffffffffff2617290dd7800000000000006f974ef1a3 <|
  consChunk 288 0x8000000000000012beb00efb7fffffffffffffcc3354e7a380000000000000bd00de7819 <|
  consChunk 288 0x8000000000000096b86911f27fffffffffffffce308729fc7fffffffffffffc9f551d3a9 <|
  consChunk 288 0x800000038406cda7b95b107680000002aea9e2213175c08c800000000000000a22f881bf <|
  consChunk 288 0x8000000096ce3404bd7213998000000118006f5efb8ca584800000028a2e483892056c14 <|
  consChunk 288 0x800000000692307b9071906280000000489c4861e7bcbf17800000007a8e682e9bdd61e8 <|
  consChunk 288 0x800000000e93605f76d6dceb800000001a522c62f2608d1780000000255df8a8598756a8 <|
  consChunk 288 0x80000000049b68d3cf8d61278000000006e32c9780584f8d8000000004aee9f534465f26 <|
  consChunk 288 0x8000000004c3dd9bce1bf1b580000000001f9c7c3c8d60f7800000000586f6efe81fbe13 <|
  consChunk 288 0x800000000263159dfd91ddc0800000000277b16de7fee78580000000014ccee98dd07f9d <|
  consChunk 288 0x800000000011cb770a5fc6a680000000023ce01abf45db2980000000004f959ac87794b6 <|
  consChunk 288 0x800000000000001b5a6bee3880000000000a1669de52c91080000000013e0ebd837411c1 <|
  0x80000000000d3cd8d78d138180000000000d4d171c60304280000000000000002cc175ff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4666` pass. -/
theorem node4666_first : firstCheck 4666 node4666 = true := by
  cega

/-- The fields `13` to `24` of the node `4666` pass. -/
theorem node4666_second : fieldsCheck 13 12 4666 node4666 = true := by
  cega

/-- The stored value of the node `4667`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4667 : ℕ :=
  consChunk 288 0x7ffffffffffffa2b574c11ea7fffffffffffef6e24f0678680000000000013f8d1171da8 <|
  consChunk 288 0x7ffffffffffffc2db0eec55c80000000000002ee4f18056d8000000000000155b1017308 <|
  consChunk 288 0x80000000000000b61e755ff57fffffffffffffa5b2713ebf800000000000014fbd45432a <|
  consChunk 288 0x800000000000000f19fbd696800000000000013958b0f0407ffffffffffffe32ee0a9896 <|
  consChunk 288 0x800000000000004ba79a43c38000000000000088d5e436bf7fffffffffffffbe0306f4f2 <|
  consChunk 288 0x8000000000000065c1f1ee827fffffffffffff23f542b21b80000000000000727a11d6dd <|
  consChunk 288 0x80000000000000115d650edd7fffffffffffffd0f3741bc480000000000000bd4e841b04 <|
  consChunk 288 0x800000000000009aa54812527fffffffffffffcb8b3db1eb7fffffffffffffc93e602630 <|
  consChunk 288 0x800000038873a44bd93aaa8380000002af908a339ae3d2ed80000000000000094529e1b5 <|
  consChunk 288 0x80000000975bb45cee6b7e3380000001186e288eefcd1039800000028c3d553a097136fb <|
  consChunk 288 0x80000000069312948f6b1aeb8000000048b6f34d7ad5d63d800000007b16877827058c52 <|
  consChunk 288 0x800000000e98e91247c4ff6a800000001a7ed3a798c43a5980000000257397590a951e56 <|
  consChunk 288 0x80000000049eebbc93a8803e8000000006e2d3f852bd5d1c8000000004add5ac3096a832 <|
  consChunk 288 0x8000000004cb95d563bcba3780000000001f7c8e6c25218880000000058fc1122a67a7ab <|
  consChunk 288 0x8000000002605ab05604482b80000000027a9216bef4fdf680000000014d8f7eec4944a3 <|
  consChunk 288 0x80000000001150b8634edf0580000000023d8e74609807e28000000000503da98d3f8ffa <|
  consChunk 288 0x800000000000001befa6f3d380000000000a34e4ed0754e480000000014280ec5bff93c4 <|
  0x80000000000d4dccf179852580000000000d5e3533d14b9480000000000000002d48f203

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4667` pass. -/
theorem node4667_first : firstCheck 4667 node4667 = true := by
  cega

/-- The fields `13` to `24` of the node `4667` pass. -/
theorem node4667_second : fieldsCheck 13 12 4667 node4667 = true := by
  cega

/-- The stored value of the node `4668`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4668 : ℕ :=
  consChunk 288 0x7ffffffffffffa38bb1c50cb7fffffffffffef4dc3185f98800000000000142541fe887f <|
  consChunk 288 0x7ffffffffffffc2ca71e75ef80000000000002f00924cc01800000000000014785a65318 <|
  consChunk 288 0x80000000000000b4c65e3b557fffffffffffffa7a081a1bc800000000000014640b2c1d5 <|
  consChunk 288 0x80000000000000149e9b21f18000000000000135de0cf0697ffffffffffffe2ee5cff8ae <|
  consChunk 288 0x800000000000004ddcc7a2658000000000000087ae18d0d27fffffffffffffbffb4e6b95 <|
  consChunk 288 0x80000000000000641d7fd4697fffffffffffff21daa31a2380000000000000755fb4edb7 <|
  consChunk 288 0x800000000000000fe10625a67fffffffffffffd5c3c8e1b980000000000000bd95c2190c <|
  consChunk 288 0x800000000000009e8e532b267fffffffffffffc8d957c1407fffffffffffffc8a785e442 <|
  consChunk 288 0x800000038ceeb8b1e856d8e680000002b0822a59b890b8a9800000000000000849f1a526 <|
  consChunk 288 0x8000000097eaad23c87e14358000000118db8da33f7c9370800000028e4c2c42c66cc97f <|
  consChunk 288 0x800000000693f6e99e83da718000000048d13cfd7fc8c154800000007b9ec5a065a32b40 <|
  consChunk 288 0x800000000e9e21eca849b6c5800000001aaba9d9da9c7cad800000002589c7d24a16054d <|
  consChunk 288 0x8000000004a26a612e88708d8000000006e2a1f1f91288ff8000000004acb6d5212ebf9e <|
  consChunk 288 0x8000000004d33e4d90cbb4b580000000001f602a77ba1ffd800000000598ceb16cb423d4 <|
  consChunk 288 0x80000000025da0b0c09d44b380000000027d782b85598af580000000014e294369f2ad22 <|
  consChunk 288 0x800000000010dd89e1f0688a80000000023e5a10be27795b800000000050d8e8ee3b0896 <|
  consChunk 288 0x800000000000001c886ca92980000000000a4d93a7f575f5800000000146f3531e215ffc <|
  0x80000000000d5ecc0d588dee80000000000d6f5e8680365f80000000000000002dd18140

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4668` pass. -/
theorem node4668_first : firstCheck 4668 node4668 = true := by
  cega

/-- The fields `13` to `24` of the node `4668` pass. -/
theorem node4668_second : fieldsCheck 13 12 4668 node4668 = true := by
  cega

/-- The stored value of the node `4669`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4669 : ℕ :=
  consChunk 288 0x7ffffffffffffa4665f6eb107fffffffffffef2cd22b428780000000000014520096baf0 <|
  consChunk 288 0x7ffffffffffffc2baa29d8b180000000000002f1dc4eb84780000000000001392e4e02ab <|
  consChunk 288 0x80000000000000b3872561717fffffffffffffa98a6481f0800000000000013c94bf3434 <|
  consChunk 288 0x800000000000001a3a018abe80000000000001323a069c117ffffffffffffe2ad79d1505 <|
  consChunk 288 0x80000000000000502c2ddb9e80000000000000867d306eb17fffffffffffffc1dbef3032 <|
  consChunk 288 0x8000000000000062519490717fffffffffffff1fc7c6d63f80000000000000784764a3c4 <|
  consChunk 288 0x800000000000000e48e85aa67fffffffffffffdaa34ff0b980000000000000bdd6ab7580 <|
  consChunk 288 0x80000000000000a272587d957fffffffffffffc61bc2f8df7fffffffffffffc831a02c44 <|
  consChunk 288 0x800000039177f3e820d8e60c80000002b17e8eb1a4f1afc380000000000000072ff19dd0 <|
  consChunk 288 0x80000000987b18af85edd1b580000001194895bc7921dbb480000002905aaa95639bf476 <|
  consChunk 288 0x800000000694dd90b253049f8000000048eb22acd7b954a6800000007c27166153513cdb <|
  consChunk 288 0x800000000ea30a4f5abc8b7b800000001ad8a86d15654b7d8000000025a08a9872cc80f7 <|
  consChunk 288 0x8000000004a5e4988bea39998000000006e297aa044c78de8000000004ab8e0e47e3fce5 <|
  consChunk 288 0x8000000004dad4f54ecc718780000000001f46ffe818b8598000000005a21ef775deab4e <|
  consChunk 288 0x80000000025ae8bccf9aa5478000000002806387bdea181a80000000014e9c37c642b1b6 <|
  consChunk 288 0x8000000000107244cf1be83780000000023f43a8a3e13e288000000000516704e05849fc <|
  consChunk 288 0x800000000000001d24d5577580000000000a604b35af667880000000014b63822174b642 <|
  0x80000000000d6fd647ced2a880000000000d80932f136ec080000000000000002e5b2276

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4669` pass. -/
theorem node4669_first : firstCheck 4669 node4669 = true := by
  cega

/-- The fields `13` to `24` of the node `4669` pass. -/
theorem node4669_second : fieldsCheck 13 12 4669 node4669 = true := by
  cega

/-- The stored value of the node `4670`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4670 : ℕ :=
  consChunk 288 0x7ffffffffffffa54555d0fea7fffffffffffef0b49306d91800000000000147f103da092 <|
  consChunk 288 0x7ffffffffffffc2ab962ee5980000000000002f3caf0edeb800000000000012aac8518a7 <|
  consChunk 288 0x80000000000000b26217af7e7fffffffffffffab6f509f4c8000000000000132b951fa0c <|
  consChunk 288 0x800000000000001fec1a9293800000000000012e6be34eef7ffffffffffffe26c3c8978c <|
  consChunk 288 0x800000000000005295bf8d8580000000000000854378994e7fffffffffffffc3a3a58a01 <|
  consChunk 288 0x80000000000000605cf25d3d7fffffffffffff1dbd32b98f800000000000007b303bf5d0 <|
  consChunk 288 0x800000000000000c946968e37fffffffffffffdf9102416a80000000000000be115767cb <|
  consChunk 288 0x80000000000000a6501edfde7fffffffffffffc353843e7d7fffffffffffffc7dd8416b0 <|
  consChunk 288 0x80000003960f3c57fa87084780000002b285838db4369c428000000000000005f5c20acb <|
  consChunk 288 0x80000000990cef229b3de51d8000000119b5340bfded2c6c800000029268a78671b429a0 <|
  consChunk 288 0x800000000695c6812df7b4ec800000004904a079187f9fbd800000007caf6bf246cd8782 <|
  consChunk 288 0x800000000ea7a17951c964dc800000001b05c84689b33aa28000000025b7df4fef95c598 <|
  consChunk 288 0x8000000004a95a34c72fce358000000006e2b622fadd9e088000000004aa5bd4b34b0bd0 <|
  consChunk 288 0x8000000004e257b30a30ae5580000000001f30bd72fb70898000000005abb0bc95ca9097 <|
  consChunk 288 0x80000000025833d8f05f8d9280000000028353ff0ab1f2b980000000014ee86efa2eb214 <|
  consChunk 288 0x8000000000100f33ce3898d58000000002404bdda44ff0a9800000000051e7baa258e9d2 <|
  consChunk 288 0x800000000000001dc4fa020f80000000000a6cef00b836cc80000000014fcf01b0d2565d <|
  0x80000000000d80ebbd9518e480000000000d91d34829044b80000000000000002ee5d43b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4670` pass. -/
theorem node4670_first : firstCheck 4670 node4670 = true := by
  cega

/-- The fields `13` to `24` of the node `4670` pass. -/
theorem node4670_second : fieldsCheck 13 12 4670 node4670 = true := by
  cega

/-- The stored value of the node `4671`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4671 : ℕ :=
  consChunk 288 0x7ffffffffffffa62866f7cd87fffffffffffeee91e90497c80000000000014ac74b065c7 <|
  consChunk 288 0x7ffffffffffffc29d3eacf4f80000000000002f5d7ac9a13800000000000011c021e029a <|
  consChunk 288 0x80000000000000b158accc687fffffffffffffad4e66e6098000000000000128ae78ab55 <|
  consChunk 288 0x8000000000000025b4bf19fb800000000000012a72fc50d87ffffffffffffe22aa92a738 <|
  consChunk 288 0x8000000000000055197748f78000000000000084014584297fffffffffffffc551136cd0 <|
  consChunk 288 0x800000000000005e3e637caf7fffffffffffff1bbb63d162800000000000007e19521adf <|
  consChunk 288 0x800000000000000ac2e3bbb07fffffffffffffe48bc0c0a280000000000000be45e00f27 <|
  consChunk 288 0x80000000000000aa266afc1c7fffffffffffffc081ac0c847fffffffffffffc7ac08ea0e <|
  consChunk 288 0x800000039ab47e50f8074d1180000002b396ddd0a5f07996800000000000000499fbc203 <|
  consChunk 288 0x8000000099a028351d341426800000011a2159ecbccb8493800000029475f91110d4a706 <|
  consChunk 288 0x800000000696b1a67d0fcce580000000491db230a3810a55800000007d37b8baa42e1274 <|
  consChunk 288 0x800000000eabe6d0e8cbf45c800000001b33024b116fa7238000000025cfc53743a96e25 <|
  consChunk 288 0x8000000004accb06fdffb74d8000000006e2fe54b833558c8000000004a9208f84090083 <|
  consChunk 288 0x8000000004e9c47a2297426e80000000001f1d1538d418a18000000005b5829fbca7eb47 <|
  consChunk 288 0x80000000025582f924c392dd80000000028649608fd0530a80000000014f0e1b71a657fa <|
  consChunk 288 0x80000000000fb493276bfb57800000000241733d2bd88ec28000000000525ad7f4e39d15 <|
  consChunk 288 0x800000000000001e68f46c8480000000000a73721bbdc1fc800000000154335b06558221 <|
  0x80000000000d920c8baa1f1e80000000000da31eec876ceb80000000000000002f7194fb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4671` pass. -/
theorem node4671_first : firstCheck 4671 node4671 = true := by
  cega

/-- The fields `13` to `24` of the node `4671` pass. -/
theorem node4671_second : fieldsCheck 13 12 4671 node4671 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
