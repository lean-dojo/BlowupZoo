/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0819
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6648` to `6655` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6648` to `6655`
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

* `node6648` to `node6655`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6648_first`, `_second` to `node6655_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6648`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6648 : ℕ :=
  consChunk 288 0x7fffffffffffffdbfcc99d637fffffffffffffbb76690264800000000000000e1c846b49 <|
  consChunk 288 0x7fffffffffffffec182c709f8000000000000014c0b79252800000000000001ee8334292 <|
  consChunk 288 0x800000000000000bedab80e27ffffffffffffff950a1a141800000000000000c12c52602 <|
  consChunk 288 0x7ffffffffffffffce77741c08000000000000007323476107ffffffffffffff8451a2428 <|
  consChunk 288 0x8000000000000004f21d17bb800000000000000366aad83b7ffffffffffffffbdbc79225 <|
  consChunk 288 0x80000000000000013bca6f3b7ffffffffffffffc87d501b47fffffffffffffff77564511 <|
  consChunk 288 0x8000000000000000bcde662e7ffffffffffffffd128f753d8000000000000002764e0105 <|
  consChunk 288 0x800000000000000223c7880c80000000000000005b765e2f80000000000000026d07cceb <|
  consChunk 288 0x80000000007afe6bcb441973800000000009409c150e92657ffffffffffffffff871c353 <|
  consChunk 288 0x80000000000b2fb46cf4f5f38000000000176b9d841fa7da80000000001fb1ac28ed8aae <|
  consChunk 288 0x8000000000010ccff5c34ce4800000000003e3218e53964180000000000978bd6ae9079b <|
  consChunk 288 0x8000000000013888fd10a0188000000000019349aed2b61e8000000000036b8dcd37d560 <|
  consChunk 288 0x8000000000004a3dee12844d8000000000007bc7dd35b7878000000000003bd7b1c3708d <|
  consChunk 288 0x80000000000050af52e6e5e18000000000000215e908fad48000000000008f52ce69349a <|
  consChunk 288 0x80000000000031bbd0473e0a800000000000278d7c76dc768000000000000c8f9192d363 <|
  consChunk 288 0x80000000000000e47bb0ba0d800000000000289cc61b775080000000000002fe866dc703 <|
  consChunk 288 0x8000000000000000dbfdbedc80000000000000199788ffde8000000000001b6caac2840d <|
  0x8000000000009b9fc4ca1b888000000000002b38309941bb80000000000000002c177476

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6648` pass. -/
theorem node6648_first : firstCheck 6648 node6648 = true := by
  cega

/-- The fields `13` to `24` of the node `6648` pass. -/
theorem node6648_second : fieldsCheck 13 12 6648 node6648 = true := by
  cega

/-- The stored value of the node `6649`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6649 : ℕ :=
  consChunk 288 0x7fffffffffffffdb84932a067fffffffffffffba8c474fc2800000000000000e4f2d0dc8 <|
  consChunk 288 0x7fffffffffffffebd4743b6b800000000000001505b4e151800000000000001f515aeae3 <|
  consChunk 288 0x800000000000000c15f1b3d87ffffffffffffff938d7c587800000000000000c3a43b60e <|
  consChunk 288 0x7ffffffffffffffcdcb3b7ae80000000000000074a7bf2087ffffffffffffff82ba66bf5 <|
  consChunk 288 0x8000000000000005031bc8328000000000000003723d70907ffffffffffffffbcea7ba3e <|
  consChunk 288 0x80000000000000013f5d99c07ffffffffffffffc7c50634c7fffffffffffffff759350df <|
  consChunk 288 0x8000000000000000bf9fb0de7ffffffffffffffd086627c780000000000000027e8eb6c3 <|
  consChunk 288 0x80000000000000022b2d5b6c80000000000000005cc9ee86800000000000000274f0c6b1 <|
  consChunk 288 0x80000000007c94a01f97a9f1800000000009628117ccbd377ffffffffffffffff863a27d <|
  consChunk 288 0x80000000000b53feac39fa9e800000000017b83ed702db7b80000000002018f5858e7e37 <|
  consChunk 288 0x800000000001106073ea6233800000000003ef9a2438f077800000000009979859481886 <|
  consChunk 288 0x8000000000013c7580b7def780000000000198507cfbb729800000000003769780be7673 <|
  consChunk 288 0x8000000000004b34011b92f28000000000007d4f92d43bfc8000000000003c9af37739ff <|
  consChunk 288 0x80000000000051b35b435c42800000000000021e0f40b61380000000000091232711dae6 <|
  consChunk 288 0x800000000000325db4279f59800000000000280ff87443de8000000000000cb68eceedab <|
  consChunk 288 0x80000000000000e7fb9c9669800000000000291fa7024cb78000000000000309c399eba1 <|
  consChunk 288 0x8000000000000000df55acd2800000000000001a5185c7628000000000001bc710a1d7d3 <|
  0x8000000000009c2447a03edc8000000000002b8217dcb20180000000000000002c22d528

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6649` pass. -/
theorem node6649_first : firstCheck 6649 node6649 = true := by
  cega

/-- The fields `13` to `24` of the node `6649` pass. -/
theorem node6649_second : fieldsCheck 13 12 6649 node6649 = true := by
  cega

/-- The stored value of the node `6650`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6650 : ℕ :=
  consChunk 288 0x7fffffffffffffdb0a686be47fffffffffffffb99ea3d649800000000000000e82f1f34e <|
  consChunk 288 0x7fffffffffffffeb8f7eec5980000000000000154beebff4800000000000001fbc48166b <|
  consChunk 288 0x800000000000000c3f0940737ffffffffffffff9209cb418800000000000000c628e7277 <|
  consChunk 288 0x7ffffffffffffffcd1a872ca8000000000000007634a244c7ffffffffffffff8119ef21e <|
  consChunk 288 0x8000000000000005147c3fb380000000000000037df443487ffffffffffffffbc132b4dc <|
  consChunk 288 0x80000000000000014317a3447ffffffffffffffc709148787fffffffffffffff73dd9c4c <|
  consChunk 288 0x8000000000000000c25af03d7ffffffffffffffcfdfe442d800000000000000286e85ab5 <|
  consChunk 288 0x800000000000000232b379a980000000000000005e11f9f480000000000000027d00c7c7 <|
  consChunk 288 0x80000000007e31708b4cc32b80000000000985493581920a7ffffffffffffffff8635bb6 <|
  consChunk 288 0x80000000000b791ed02c07f1800000000018066d635fd672800000000020824c12db4db7 <|
  consChunk 288 0x8000000000011405a1ce204f800000000003fc6b5e98327f800000000009b72b745331b5 <|
  consChunk 288 0x8000000000014080e065d2f98000000000019d8127e3797c80000000000381ef695e4ece <|
  consChunk 288 0x8000000000004c2ccde14d038000000000007ee62698daa68000000000003d65ac3708c2 <|
  consChunk 288 0x80000000000052be5722feda8000000000000225d28c2aed80000000000093025de0593f <|
  consChunk 288 0x800000000000330547567de18000000000002893de363b148000000000000ce01b18e5ff <|
  consChunk 288 0x80000000000000eb3befdd1080000000000029a5f25796c08000000000000314a3c42552 <|
  consChunk 288 0x8000000000000000e2bb064e800000000000001b04f242ff8000000000001c234c41d6fe <|
  0x8000000000009ca93343734c8000000000002bcc7aa2cd4280000000000000002c2e4a23

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6650` pass. -/
theorem node6650_first : firstCheck 6650 node6650 = true := by
  cega

/-- The fields `13` to `24` of the node `6650` pass. -/
theorem node6650_second : fieldsCheck 13 12 6650 node6650 = true := by
  cega

/-- The stored value of the node `6651`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6651 : ℕ :=
  consChunk 288 0x7fffffffffffffda8e32337a7fffffffffffffb8ad611c49800000000000000eb7e677be <|
  consChunk 288 0x7fffffffffffffeb493aaf288000000000000015937788d5800000000000002029104154 <|
  consChunk 288 0x800000000000000c6900584b7ffffffffffffff907ea8f51800000000000000c8bb41564 <|
  consChunk 288 0x7ffffffffffffffcc64f6f0a80000000000000077ca917187ffffffffffffff7f6f7ba8b <|
  consChunk 288 0x80000000000000052645d180800000000000000389cf67247ffffffffffffffbb36070fa <|
  consChunk 288 0x800000000000000146fd90eb7ffffffffffffffc6493b4807fffffffffffffff72381f0b <|
  consChunk 288 0x8000000000000000c50d95f17ffffffffffffffcf352da2a80000000000000028f5ae48d <|
  consChunk 288 0x80000000000000023a5b412480000000000000005f4be0dc8000000000000002853a7f61 <|
  consChunk 288 0x80000000007fd53647613f9c800000000009a902151f302c7ffffffffffffffff87338db <|
  consChunk 288 0x80000000000b9f2842e683ba800000000018564818e78221800000000020edd7f356f66d <|
  consChunk 288 0x80000000000117c12a6005c2800000000004099eba349592800000000009d78772e5b6a0 <|
  consChunk 288 0x80000000000144ae9487c274800000000001a2e092d0f8d48000000000038d9dbdad40ee <|
  consChunk 288 0x8000000000004d284fe43c6e800000000000808d7a9c9f608000000000003e38c0b33253 <|
  consChunk 288 0x80000000000053d0fe9fe830800000000000022d1b70785280000000000094f220e511de <|
  consChunk 288 0x80000000000033b33359de0b80000000000029192a86d7e18000000000000d0c982c8af3 <|
  consChunk 288 0x80000000000000ee2ef205ef8000000000002a3001f293bc800000000000031f10418f6e <|
  consChunk 288 0x8000000000000000e62e04d6800000000000001baf6511268000000000001c818067482b <|
  0x8000000000009d2e9572ceb88000000000002c1760e16dc280000000000000002c39cc8c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6651` pass. -/
theorem node6651_first : firstCheck 6651 node6651 = true := by
  cega

/-- The fields `13` to `24` of the node `6651` pass. -/
theorem node6651_second : fieldsCheck 13 12 6651 node6651 = true := by
  cega

/-- The stored value of the node `6652`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6652 : ℕ :=
  consChunk 288 0x7fffffffffffffda0ff592f57fffffffffffffb7b87e96f3800000000000000eee030c3b <|
  consChunk 288 0x7fffffffffffffeb01ac30558000000000000015dc49eae5800000000000002097af4eca <|
  consChunk 288 0x800000000000000c93d266707ffffffffffffff8eec272d5800000000000000cb5af6c71 <|
  consChunk 288 0x7ffffffffffffffcbaaaf88f800000000000000796956aff7ffffffffffffff7dbb54509 <|
  consChunk 288 0x800000000000000538760a5c800000000000000395cf6c477ffffffffffffffba53445ef <|
  consChunk 288 0x80000000000000014b0d08b57ffffffffffffffc5858fb647fffffffffffffff70a15be1 <|
  consChunk 288 0x8000000000000000c7b9054c7ffffffffffffffce865a80f800000000000000297e6b00f <|
  consChunk 288 0x800000000000000242245be480000000000000006078ff6780000000000000028d9d046f <|
  consChunk 288 0x8000000000817fe639355a57800000000009cda02c5064bc7ffffffffffffffff8923bae <|
  consChunk 288 0x80000000000bc615614c701d800000000018a7c7063cf68d8000000000215b8ebd821919 <|
  consChunk 288 0x8000000000011b928be5bc67800000000004173143a9e7e3800000000009f8a75b1a5e44 <|
  consChunk 288 0x80000000000148fd766889ce800000000001a86d19ddedf7800000000003999fd6c9cb01 <|
  consChunk 288 0x8000000000004e2695d4d8d18000000000008244ee5b3d2f8000000000003f13db110d0a <|
  consChunk 288 0x80000000000054eb1868792f8000000000000233f34133a880000000000096f1db966354 <|
  consChunk 288 0x80000000000034673a956f9e800000000000299fe59eb2988000000000000d3be5443ca1 <|
  consChunk 288 0x80000000000000f0da424e708000000000002abdbb5a9ce380000000000003291392a4c0 <|
  consChunk 288 0x8000000000000000e9aee302800000000000001c51b662728000000000001ce1a2aad797 <|
  0x8000000000009db467c8ed468000000000002c62c782875f80000000000000002c4560a6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6652` pass. -/
theorem node6652_first : firstCheck 6652 node6652 = true := by
  cega

/-- The fields `13` to `24` of the node `6652` pass. -/
theorem node6652_second : fieldsCheck 13 12 6652 node6652 = true := by
  cega

/-- The stored value of the node `6653`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6653 : ℕ :=
  consChunk 288 0x7fffffffffffffd98fd215347fffffffffffffb6c016e706800000000000000f2527052a <|
  consChunk 288 0x7fffffffffffffeab8ed3a7c8000000000000016264a5c5c800000000000002108091c9d <|
  consChunk 288 0x800000000000000cbf6933357ffffffffffffff8d52c0696800000000000000ce0688b17 <|
  consChunk 288 0x7ffffffffffffffcaec527278000000000000007b0ff21f57ffffffffffffff7bfeb9084 <|
  consChunk 288 0x80000000000000054b0146568000000000000003a1f55a027ffffffffffffffb96bc4737 <|
  consChunk 288 0x80000000000000014f3cbfcb7ffffffffffffffc4be76f6d7fffffffffffffff6f13a36b <|
  consChunk 288 0x8000000000000000ca625aa67ffffffffffffffcdd3eb2d78000000000000002a08c7ca2 <|
  consChunk 288 0x80000000000000024a0ce06c8000000000000000619e7248800000000000000296240c63 <|
  consChunk 288 0x8000000000833115a3423c5a800000000009f3015c07b1297ffffffffffffffff8bc4c29 <|
  consChunk 288 0x80000000000bedc8b67eaf5e800000000018fabd4244c8bf800000000021cb3601c687aa <|
  consChunk 288 0x8000000000011f77365f50f280000000000425142ff5cfaa80000000000a1a7197687736 <|
  consChunk 288 0x8000000000014d67f9e682b9800000000001ae1ee37285fe800000000003a5e8b9b3f2c0 <|
  consChunk 288 0x8000000000004f27c0c2f30380000000000084097cdfc58f8000000000003ff57b96e0e1 <|
  consChunk 288 0x800000000000560b859f2704800000000000023a827bd45780000000000098fed3f5487b <|
  consChunk 288 0x8000000000003520445340348000000000002a2822b04b128000000000000d6d64ceef65 <|
  consChunk 288 0x80000000000000f355c9348d8000000000002b4e956cb31a8000000000000332d7825098 <|
  consChunk 288 0x8000000000000000ed3ddc86800000000000001cefd04d038000000000001d437e26c9dc <|
  0x8000000000009e3a9346ecb58000000000002caea1eb54cc80000000000000002c511e00

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6653` pass. -/
theorem node6653_first : firstCheck 6653 node6653 = true := by
  cega

/-- The fields `13` to `24` of the node `6653` pass. -/
theorem node6653_second : fieldsCheck 13 12 6653 node6653 = true := by
  cega

/-- The stored value of the node `6654`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6654 : ℕ :=
  consChunk 288 0x7fffffffffffffd90dfa20c37fffffffffffffb5c458159a800000000000000f5d1feeac <|
  consChunk 288 0x7fffffffffffffea6f26adb78000000000000016714d7121800000000000002179f0616b <|
  consChunk 288 0x800000000000000ceba1e9167ffffffffffffff8bb33a097800000000000000d0bba1af4 <|
  consChunk 288 0x7ffffffffffffffca2ada2de8000000000000007cbcd30c37ffffffffffffff7a3b9b63a <|
  consChunk 288 0x80000000000000055dd54c078000000000000003ae4292de7ffffffffffffffb880e3c76 <|
  consChunk 288 0x8000000000000001537e6ef97ffffffffffffffc3f48f5b77fffffffffffffff6d8642d5 <|
  consChunk 288 0x8000000000000000cd1161837ffffffffffffffcd1ea7cdf8000000000000002a94d5755 <|
  consChunk 288 0x80000000000000025211cba2800000000000000062c408ae80000000000000029ec8e02d <|
  consChunk 288 0x800000000084e813c99bb77d80000000000a18f4778c434b7ffffffffffffffff8eb1535 <|
  consChunk 288 0x80000000000c1613668d48a78000000000194ee2e60a6dcb8000000000223c704acca8a0 <|
  consChunk 288 0x800000000001236b1ca1a479800000000004333006c8e7ea80000000000a3cbd882b48d6 <|
  consChunk 288 0x80000000000151e55b057375800000000001b3e989b714d5800000000003b263de916d54 <|
  consChunk 288 0x800000000000502bff42e23080000000000085d65f10c91680000000000040db4980962f <|
  consChunk 288 0x80000000000057307f847bad800000000000024107ff11fc8000000000009b14bea0ec25 <|
  consChunk 288 0x80000000000035dc981a616a8000000000002ab1fd02fe4e8000000000000da01ca41679 <|
  consChunk 288 0x80000000000000f5c66a180f8000000000002be1b5fa5ad9800000000000033c9c2bb511 <|
  consChunk 288 0x8000000000000000f0db2e36800000000000001d8fa9d17c8000000000001da6bf5d0ac9 <|
  0x8000000000009ec117d16d4b8000000000002cfaf194732380000000000000002c5cfb0a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6654` pass. -/
theorem node6654_first : firstCheck 6654 node6654 = true := by
  cega

/-- The fields `13` to `24` of the node `6654` pass. -/
theorem node6654_second : fieldsCheck 13 12 6654 node6654 = true := by
  cega

/-- The stored value of the node `6655`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6655 : ℕ :=
  consChunk 288 0x7fffffffffffffd88aa71d6e7fffffffffffffb4c5776f51800000000000000f95b4df8b <|
  consChunk 288 0x7fffffffffffffea2487132d8000000000000016bd21c22e8000000000000021ed31669f <|
  consChunk 288 0x800000000000000d1854eec67ffffffffffffff8a0e7591b800000000000000d3779ae53 <|
  consChunk 288 0x7ffffffffffffffc967628e78000000000000007e6e3187a7ffffffffffffff787430784 <|
  consChunk 288 0x800000000000000570dd62398000000000000003bab8a4b27ffffffffffffffb7942df8f <|
  consChunk 288 0x800000000000000157c1e4ff7ffffffffffffffc3288cd707fffffffffffffff6bef5f56 <|
  consChunk 288 0x8000000000000000cfcef1117ffffffffffffffcc6773a8b8000000000000002b22a73d7 <|
  consChunk 288 0x80000000000000025a2fba4c800000000000000063f29b8b8000000000000002a783dc62 <|
  consChunk 288 0x800000000086a4133921923580000000000a3f4423e4ba647ffffffffffffffff91761c0 <|
  consChunk 288 0x80000000000c3ebf7769238d800000000019a3e5089a05d5800000000022aed1e811e11a <|
  consChunk 288 0x80000000000127699a777bd68000000000044169ba76996f80000000000a5f5c6dec0464 <|
  consChunk 288 0x800000000001566b830861ba800000000001b9bec6f81a9e800000000003bef9a61ba093 <|
  consChunk 288 0x800000000000513385800ddd80000000000087a6122bc8bb80000000000041c2941b804a <|
  consChunk 288 0x8000000000005857fa54089f8000000000000247cb4e8a3b8000000000009d2eac504f32 <|
  consChunk 288 0x800000000000369a3c8fa6938000000000002b3d9328319f8000000000000dd2eae0b984 <|
  consChunk 288 0x80000000000000f855d9c26d8000000000002c762143a31c8000000000000346aa0fd461 <|
  consChunk 288 0x8000000000000000f487160f800000000000001e37d5189c8000000000001e0b06c9af34 <|
  0x8000000000009f47f5a3b1ea8000000000002d47b4f3909b80000000000000002c68f9a9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6655` pass. -/
theorem node6655_first : firstCheck 6655 node6655 = true := by
  cega

/-- The fields `13` to `24` of the node `6655` pass. -/
theorem node6655_second : fieldsCheck 13 12 6655 node6655 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
