/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0067
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `632` to `639` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `632` to `639`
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

* `node0632` to `node0639`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0632_first`, `_second` to `node0639_first`, `_second`: the two tests of a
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

/-- The stored value of the node `632`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0632 : ℕ :=
  consChunk 288 0x80000000000001a680b861cc800000000000017480f15749800000000000027ec7a0b13f <|
  consChunk 288 0x80000000000001168654821e8000000000000064d5c44d018000000000000103156d836f <|
  consChunk 288 0x80000000000000c5179a5ff67fffffffffffffe17e79d1567fffffffffffffbfdc5c419d <|
  consChunk 288 0x800000000000004b3bf8443f7fffffffffffff7970c3f9dd8000000000000051f514d22b <|
  consChunk 288 0x80000000000000457ba8446a7fffffffffffffee7b1654e47fffffffffffff8fb9cb5947 <|
  consChunk 288 0x7fffffffffffff83bde0c38380000000000000118c82b48d800000000000002ba8f7729a <|
  consChunk 288 0x7fffffffffffffc95fbd81f3800000000000003a8e3218b5800000000000000e24e3f667 <|
  consChunk 288 0x8000000000000014f05953687fffffffffffffb49a9cae2a800000000000003671e98092 <|
  consChunk 288 0x80000000003bd659a0051ff48000000003cb5781b62158677fffffffffffffd9ba2d8bca <|
  consChunk 288 0x80000000002217bd1407cbf380000000009a942cfbd6efbc8000000000eee06c23c2b164 <|
  consChunk 288 0x8000000000069f3a2d67648d800000000005edf1c23e8e55800000000067494d9b6078c8 <|
  consChunk 288 0x80000000001aa2bbad9cf76280000000000cbd072963b5ed800000000049ff88b2cd632d <|
  consChunk 288 0x800000000001af8d76a7121280000000001ffbdc27e82552800000000008e2332e97c9a5 <|
  consChunk 288 0x800000000004bb178b8d48d6800000000009b71b78bc8d4c80000000000e03f00e94a962 <|
  consChunk 288 0x8000000000085be23cd92aee800000000005edcb156901938000000000209de5c513d209 <|
  consChunk 288 0x80000000000e96df42c3256b800000000006b87f7b497bba8000000000065bfe5507ac8c <|
  consChunk 288 0x8000000000000012dc98b800800000000005317bd44e5f5a8000000000022dbaf10332d4 <|
  0x8000000000011b71e3a0a80e8000000000008f84a4fc6d2880000000000000003e7fa6f8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `632` pass. -/
theorem node0632_first : firstCheck 632 node0632 = true := by
  cega

/-- The fields `13` to `24` of the node `632` pass. -/
theorem node0632_second : fieldsCheck 13 12 632 node0632 = true := by
  cega

/-- The stored value of the node `633`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0633 : ℕ :=
  consChunk 288 0x80000000000001a8ee827880800000000000017c681fe89a8000000000000282c1c15e3a <|
  consChunk 288 0x800000000000011ad52d3e3b8000000000000061bd92568880000000000001076b4404a9 <|
  consChunk 288 0x80000000000000c61afd59bf7fffffffffffffdfc1407b717fffffffffffffc3566df828 <|
  consChunk 288 0x80000000000000494448d2bb7fffffffffffff79b9076ed6800000000000005776e63e17 <|
  consChunk 288 0x80000000000000435e72e6ea7fffffffffffffee258ba03a7fffffffffffff8b7d7b0b65 <|
  consChunk 288 0x7fffffffffffff80c2e46b528000000000000013eda45341800000000000002988a5ca49 <|
  consChunk 288 0x7fffffffffffffc666159270800000000000003731ce1526800000000000000dc9ce521d <|
  consChunk 288 0x8000000000000011d824b7497fffffffffffffb5aca864d580000000000000383935c685 <|
  consChunk 288 0x80000000003d2e09e70444898000000003ca5fdaad9672d87fffffffffffffd656d9f090 <|
  consChunk 288 0x80000000002099db00cd070b80000000009cd87a25840cb18000000000ec9484e7573ec9 <|
  consChunk 288 0x800000000006def1e7b018d98000000000056ccccd5897ae8000000000684cd445d59c68 <|
  consChunk 288 0x80000000001a0b4e77e3314180000000000dc23183ebb5f38000000000497fc3cf066b95 <|
  consChunk 288 0x800000000001aca251f798018000000000212d29941fa85780000000000842401231b347 <|
  consChunk 288 0x800000000004f26fc72db91f80000000000937817ae3779680000000000d99595d51249c <|
  consChunk 288 0x800000000007dbfd8c8fc04e800000000005eddb3d3adb328000000000211d97555148cf <|
  consChunk 288 0x80000000000dfba07b4a86f2800000000007054804ac357f800000000006c970f2502b6c <|
  consChunk 288 0x80000000000000133f8b03b78000000000059c0453d9d3f6800000000001fd93003c2881 <|
  0x8000000000011b833ca1bbdf8000000000008f802bb9777480000000000000003f4097c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `633` pass. -/
theorem node0633_first : firstCheck 633 node0633 = true := by
  cega

/-- The fields `13` to `24` of the node `633` pass. -/
theorem node0633_second : fieldsCheck 13 12 633 node0633 = true := by
  cega

/-- The stored value of the node `634`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0634 : ℕ :=
  consChunk 288 0x80000000000001ab59f402f38000000000000184723dd2e78000000000000286bca12ced <|
  consChunk 288 0x800000000000011f2114b1ee800000000000005e8d13cbf6800000000000010bc85582e0 <|
  consChunk 288 0x80000000000000c70440c4107fffffffffffffde002815f17fffffffffffffc6e67c542c <|
  consChunk 288 0x800000000000004739f088267fffffffffffff7a23acd8e1800000000000005d071115d1 <|
  consChunk 288 0x8000000000000041180172a37fffffffffffffedd27b10ef7fffffffffffff8748f95fc6 <|
  consChunk 288 0x7fffffffffffff7de26b61f180000000000000164d4610218000000000000027591705a0 <|
  consChunk 288 0x7fffffffffffffc36fb5a5438000000000000033aca9237f800000000000000d6ad71cf1 <|
  consChunk 288 0x800000000000000eafc638787fffffffffffffb6e7d591358000000000000039e13f5437 <|
  consChunk 288 0x80000000003e88049b5132a28000000003c96f8fa1b4c5077fffffffffffffd2f1ea39a8 <|
  consChunk 288 0x80000000001f249fcc39f73f80000000009f1c744376b3b78000000000ea440c2579d6a6 <|
  consChunk 288 0x8000000000071fef8ee2482d800000000004f9a21e25d90c8000000000694333be6587e6 <|
  consChunk 288 0x8000000000196bdb1c9f5f9b80000000000ed3f9d932d8c2800000000048f0d8d573d6b3 <|
  consChunk 288 0x800000000001a9b62bc925998000000000225a9d8ae2188a800000000007a753ce533d3d <|
  consChunk 288 0x8000000000052d23c4a9e317800000000008bd3bc7f69b9380000000000d2fbddc4343cd <|
  consChunk 288 0x800000000007658f98837155800000000005edf0bb98487e8000000000218f0fef6cf07f <|
  consChunk 288 0x80000000000d5c76f452b3c08000000000074d0eaba4224480000000000738519918f99e <|
  consChunk 288 0x8000000000000013a4b843db8000000000060b3d3eb5f442800000000001d57c5efcee37 <|
  0x8000000000011b95118271f08000000000008f7c336275aa800000000000000040030bf9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `634` pass. -/
theorem node0634_first : firstCheck 634 node0634 = true := by
  cega

/-- The fields `13` to `24` of the node `634` pass. -/
theorem node0634_second : fieldsCheck 13 12 634 node0634 = true := by
  cega

/-- The stored value of the node `635`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0635 : ℕ :=
  consChunk 288 0x80000000000001adc3ce74d8800000000000018ca0dc1fde800000000000028ab73dbc38 <|
  consChunk 288 0x80000000000001236a4ab38a800000000000005b4344fffa80000000000001102bc0f460 <|
  consChunk 288 0x80000000000000c7d22e65447fffffffffffffdc3b8faeb87fffffffffffffca8be8c5b2 <|
  consChunk 288 0x80000000000000451d6f4b5a7fffffffffffff7ab0f2ff768000000000000062a558dbb2 <|
  consChunk 288 0x800000000000003ea7e12eaa7fffffffffffffed81f710237fffffffffffff831dedac36 <|
  consChunk 288 0x7fffffffffffff7b1dce0f0e8000000000000018aa85b54b80000000000000251aaad3be <|
  consChunk 288 0x7fffffffffffffc07e039edb800000000000002fffc56789800000000000000d07ecba41 <|
  consChunk 288 0x800000000000000b78d5378b7fffffffffffffb84c89e9fa800000000000003b687276fe <|
  consChunk 288 0x80000000003fe4678dc8186a8000000003c885d765952cff7fffffffffffffcf8d19ac19 <|
  consChunk 288 0x80000000001db827eb844d0f8000000000a15fb123e896488000000000e7ef87aec0d8ec <|
  consChunk 288 0x800000000007621d177d882d80000000000494a9ca8fc40380000000006a2c5739e309a8 <|
  consChunk 288 0x800000000018c50acaccabe580000000000ff1c1869c944e80000000004852ebb5c4c6db <|
  consChunk 288 0x800000000001a6c8b8ddc3c780000000002383249dca649280000000000711c31e0e1a59 <|
  consChunk 288 0x8000000000056ae6f41da532800000000008487434d73d4c80000000000cc7f12a9318b5 <|
  consChunk 288 0x800000000006f987aba85dbc800000000005ee101ace08c7800000000021f1afbd51bf67 <|
  consChunk 288 0x80000000000cba427638d0b78000000000078f676c6ceb10800000000007a804a5766261 <|
  consChunk 288 0x80000000000000140c2ef4578000000000067e6d844f6160800000000001b585bb079cf2 <|
  0x8000000000011ba74246dfdf8000000000008f78993b10d2800000000000000040c711c7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `635` pass. -/
theorem node0635_first : firstCheck 635 node0635 = true := by
  cega

/-- The fields `13` to `24` of the node `635` pass. -/
theorem node0635_second : fieldsCheck 13 12 635 node0635 = true := by
  cega

/-- The stored value of the node `636`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0636 : ℕ :=
  consChunk 288 0x80000000000001b02d0943628000000000000194f5c37bce800000000000028eb05b7cde <|
  consChunk 288 0x8000000000000127b138778b8000000000000057def459948000000000000114947490e8 <|
  consChunk 288 0x80000000000000c8836bdfa67fffffffffffffda73e5b0e57fffffffffffffce45eb84a3 <|
  consChunk 288 0x8000000000000042ef5c93997fffffffffffff7b60f9fb6b8000000000000068519b0bb7 <|
  consChunk 288 0x800000000000003c0d992f247fffffffffffffed341259da7fffffffffffff7efe19ddcc <|
  consChunk 288 0x7fffffffffffff787652ee2b800000000000001b0486bfe28000000000000022cdbed8f8 <|
  consChunk 288 0x7fffffffffffffbd9271f2fd800000000000002c2c47b073800000000000000ca0feea01 <|
  consChunk 288 0x800000000000000834f66bbc7fffffffffffffb9db202477800000000000003ccd3e70dd <|
  consChunk 288 0x8000000000414398a1cba5888000000003c7a0dfc481d18b7fffffffffffffcc2a27087d <|
  consChunk 288 0x80000000001c546b790ba0c18000000000a3a16070e28b418000000000e59801e0c92393 <|
  consChunk 288 0x800000000007a560d36ffeee8000000000043e1b1b69380c80000000006b0874eedbf27f <|
  consChunk 288 0x80000000001817a17652a83e8000000000111af3752c9e0d800000000047a5f80c32ba3d <|
  consChunk 288 0x800000000001a3d9ab1c5849800000000024a59d59710e0380000000000681e1b0c11419 <|
  consChunk 288 0x800000000005ab6ca6b2b9c1800000000007d94d94baf41a80000000000c62be4d49627b <|
  consChunk 288 0x80000000000698c5bcfd0828800000000005ee3daa1fea7780000000002244f285342eb6 <|
  consChunk 288 0x80000000000c15e64f0227c0800000000007cbf2592297a780000000000817ea02c26554 <|
  consChunk 288 0x800000000000001475fdfa74800000000006f4d50419fa0d8000000000019dac2368f286 <|
  0x8000000000011bb99cbf08f48000000000008f752652634e8000000000000000418cc122

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `636` pass. -/
theorem node0636_first : firstCheck 636 node0636 = true := by
  cega

/-- The fields `13` to `24` of the node `636` pass. -/
theorem node0636_second : fieldsCheck 13 12 636 node0636 = true := by
  cega

/-- The stored value of the node `637`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0637 : ℕ :=
  consChunk 288 0x80000000000001b2969ccafb800000000000019d72bd458d8000000000000292a6b87397 <|
  consChunk 288 0x800000000000012bf647663c80000000000000545eeddccd8000000000000119015db35d <|
  consChunk 288 0x80000000000000c9169c403c7fffffffffffffd8a99b5d087fffffffffffffd213b7bbcd <|
  consChunk 288 0x8000000000000040b05881e67fffffffffffff7c33da2de0800000000000006e0bb1517e <|
  consChunk 288 0x800000000000003948bbc4917fffffffffffffece8dfe2177fffffffffffff7aeb45d574 <|
  consChunk 288 0x7fffffffffffff75ed3aa63a800000000000001d5a68f828800000000000002072b5fcec <|
  consChunk 288 0x7fffffffffffffbaae78c5f68000000000000028336b8d9e800000000000000c35fef74b <|
  consChunk 288 0x8000000000000004e5df1cb57fffffffffffffbb93e0f478800000000000003e0e1cf2c5 <|
  consChunk 288 0x800000000042a62fdec918ce8000000003c6be38d3bfb00a7fffffffffffffc8cad9103f <|
  consChunk 288 0x80000000001af950f95ef82d8000000000a5e06ee561086a8000000000e33ed30e7bff03 <|
  consChunk 288 0x800000000007e99e63bf3672800000000003f625bf764e1980000000006bd7f4d523a2fe <|
  consChunk 288 0x8000000000176474a30419658000000000124f01bf5f81e9800000000046e9e43ff47b6e <|
  consChunk 288 0x800000000001a0e896f01334800000000025c0deb58ee480800000000005f7fe95be058d <|
  consChunk 288 0x800000000005ee6902a32a638000000000076fe4f63db9e980000000000c00eaed419c99 <|
  consChunk 288 0x8000000000064416863529cf800000000005ee7d35871f35800000000022886c6186f014 <|
  consChunk 288 0x80000000000b70496eff28d3800000000008025d056a891b800000000008875edb1c6669 <|
  consChunk 288 0x8000000000000014e234a8268000000000076dad908f0d3f8000000000018ddbd2875796 <|
  0x8000000000011bcbea0c98d18000000000008f719e797037800000000000000042543577

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `637` pass. -/
theorem node0637_first : firstCheck 637 node0637 = true := by
  cega

/-- The fields `13` to `24` of the node `637` pass. -/
theorem node0637_second : fieldsCheck 13 12 637 node0637 = true := by
  cega

/-- The stored value of the node `638`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0638 : ℕ :=
  consChunk 288 0x80000000000001b5014c6d4480000000000001a6195ce0e58000000000000296994044d0 <|
  consChunk 288 0x800000000000013039b71e008000000000000050c2278ea5800000000000011d7199195e <|
  consChunk 288 0x80000000000000c98a82962e7fffffffffffffd6dd17d9ea7fffffffffffffd5f4a08728 <|
  consChunk 288 0x800000000000003e60fc4d937fffffffffffff7d29bc0edd8000000000000073d352e7c9 <|
  consChunk 288 0x800000000000003658f87bec7fffffffffffffeca07277717fffffffffffff76e72a202e <|
  consChunk 288 0x7fffffffffffff7383ccb800800000000000001fab3ed308800000000000001e0a004a5a <|
  consChunk 288 0x7fffffffffffffb7d38e82168000000000000024167708d2800000000000000bc6df98f1 <|
  consChunk 288 0x80000000000000018d5825e57fffffffffffffbd76fb9a24800000000000003f2999ac61 <|
  consChunk 288 0x8000000000440cd5daa406a18000000003c5db621b75c6627fffffffffffffc571035561 <|
  consChunk 288 0x800000000019a6c2997340da8000000000a81bb8a80cc45d8000000000e0e55a95789331 <|
  consChunk 288 0x8000000000082eb8425222d7800000000003bcec75b7815d80000000006c9b4cd8d24c21 <|
  consChunk 288 0x800000000016ac5fe76911108000000000138d5f421930188000000000461e9aad5d4b7c <|
  consChunk 288 0x8000000000019df4e944fcdb800000000026d3c16e37b53f8000000000057460d058018d <|
  consChunk 288 0x800000000006339126d2d1c58000000000070c52ac64575b80000000000ba33b388e2ca6 <|
  consChunk 288 0x800000000005fc2fef0cd36e800000000005eed1d7cd95ff800000000022bbc4d8ef5681 <|
  consChunk 288 0x80000000000aca568ee74cff800000000008326476253431800000000008f5bfda6bb581 <|
  consChunk 288 0x800000000000001550e2bf7a800000000007e82b80e9776d80000000000185f0f405a440 <|
  0x8000000000011bddef055f588000000000008f6dc0ae542e8000000000000000431d8d98

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `638` pass. -/
theorem node0638_first : firstCheck 638 node0638 = true := by
  cega

/-- The fields `13` to `24` of the node `638` pass. -/
theorem node0638_second : fieldsCheck 13 12 638 node0638 = true := by
  cega

/-- The stored value of the node `639`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0639 : ℕ :=
  consChunk 288 0x80000000000001b76d7b393b80000000000001aeead4d2ea800000000000029a87369af7 <|
  consChunk 288 0x80000000000001347b7b7a92800000000000004d07e55d9e8000000000000121e49955de <|
  consChunk 288 0x80000000000000c9de1e4e9d7fffffffffffffd50ead98587fffffffffffffd9e836f5b0 <|
  consChunk 288 0x800000000000003c01cd50997fffffffffffff7e42ebc1d78000000000000079a7fb985e <|
  consChunk 288 0x80000000000000333e2af4167fffffffffffffec5adc35e27fffffffffffff72f35e78d8 <|
  consChunk 288 0x7fffffffffffff713b61f1b78000000000000021f605b461800000000000001b9421b38d <|
  consChunk 288 0x7fffffffffffffb5032156be800000000000001fd6b09c94800000000000000b53948d44 <|
  consChunk 288 0x7ffffffffffffffe2d3ffc4a7fffffffffffffbf847f786a80000000000000401e588b63 <|
  consChunk 288 0x800000000045781db8a4647a8000000003c4f65a3973b2447fffffffffffffc21e8a22a3 <|
  consChunk 288 0x8000000000185cc0f64a259e8000000000aa523fa480b8ec8000000000de8cb75d0f1b3b <|
  consChunk 288 0x800000000008749190c8ad9c800000000003928282ebb2c480000000006d52da75da8479 <|
  consChunk 288 0x800000000015f039b5c38750800000000014d57689cf184480000000004544231f18a23c <|
  consChunk 288 0x8000000000019afdefd62e56800000000027dd2a6854582d800000000004f744daf5d2dc <|
  consChunk 288 0x8000000000067a9a901ebfdf800000000006aeaae1f6fd2a80000000000b4a7534053c6c <|
  consChunk 288 0x800000000005c1ae63c86d3e800000000005ef3df14bc393800000000022deb1a052c554 <|
  consChunk 288 0x80000000000a24fbf6e1ee608000000000085bd7386c4c9c800000000009626bb59d7f79 <|
  consChunk 288 0x8000000000000015c218761a800000000008637e032ee18b80000000000185b850d67c68 <|
  0x8000000000011bef8597915b8000000000008f696344785c800000000000000043e8de98

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `639` pass. -/
theorem node0639_first : firstCheck 639 node0639 = true := by
  cega

/-- The fields `13` to `24` of the node `639` pass. -/
theorem node0639_second : fieldsCheck 13 12 639 node0639 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
