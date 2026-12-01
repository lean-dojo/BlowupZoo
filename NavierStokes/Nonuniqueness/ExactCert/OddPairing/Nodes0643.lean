/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0631
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5144` to `5151` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5144` to `5151`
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

* `node5144` to `node5151`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5144_first`, `_second` to `node5151_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5144`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5144 : ℕ :=
  consChunk 288 0x80000000000000b7e7cc7c8380000000000002ee2d4b1a707ffffffffffffc24fd3f858b <|
  consChunk 288 0x800000000000005eb3426c7b7fffffffffffff3eaf19f72f7fffffffffffff3b9193cd75 <|
  consChunk 288 0x7fffffffffffffcc7dab3663800000000000002d909c3cfc7fffffffffffff8479866f52 <|
  consChunk 288 0x8000000000000025c5c9d2d27ffffffffffffff6284b407b8000000000000059232b6983 <|
  consChunk 288 0x80000000000000000240b2577fffffffffffffe374c4ba29800000000000003855a4d224 <|
  consChunk 288 0x7fffffffffffffe8dcaf31a5800000000000002c192e107a7ffffffffffffffe1a17082e <|
  consChunk 288 0x800000000000000548556da37ffffffffffffffce9644bdf7fffffffffffffed0c35c1ce <|
  consChunk 288 0x7fffffffffffffff8b2a54737ffffffffffffffb1053719b7fffffffffffffddc54752d6 <|
  consChunk 288 0x800000000026904da8d4b4aa8000000003b357ea1bccd0538000000000000006c6837c73 <|
  consChunk 288 0x8000000000015b2e6b6336908000000000025eaea5d20b82800000000002da9ec43db319 <|
  consChunk 288 0x800000000000a7669c6a14568000000000014bc7610b3c76800000000000be8eddc5f398 <|
  consChunk 288 0x8000000000004a0fd35f692780000000000091311d487cc98000000000004b74e943d204 <|
  consChunk 288 0x8000000000000ad2c84d91a18000000000008a05c2a83ea68000000000001ee7fc22726f <|
  consChunk 288 0x800000000000327c5d0ded3d80000000000004742cb7ebbd8000000000006824e45cace6 <|
  consChunk 288 0x8000000000004f4c0827a0a28000000000000918960ab75b8000000000003b55aba2c9a9 <|
  consChunk 288 0x8000000000000394e1c0833b8000000000003860c5a171e98000000000000f661bd1e1fb <|
  consChunk 288 0x800000000000005704438270800000000000160ca5ab3d3f8000000000001d62253f5375 <|
  0x800000000000fbc8bfdd0d86800000000000aabae5b69358800000000000000082bd2af8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5144` pass. -/
theorem node5144_first : firstCheck 5144 node5144 = true := by
  cega

/-- The fields `13` to `24` of the node `5144` pass. -/
theorem node5144_second : fieldsCheck 13 12 5144 node5144 = true := by
  cega

/-- The stored value of the node `5145`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5145 : ℕ :=
  consChunk 288 0x80000000000000b35796335280000000000002dc4558942d7ffffffffffffc3a1ede4944 <|
  consChunk 288 0x800000000000005c91ccfb767fffffffffffff4372c268c47fffffffffffff401ed90205 <|
  consChunk 288 0x7fffffffffffffcda4493c25800000000000002ca85238ad7fffffffffffff879bb31472 <|
  consChunk 288 0x8000000000000024e965c41e7ffffffffffffff64d631bc28000000000000056e5f67ffd <|
  consChunk 288 0x7fffffffffffffffe82327817fffffffffffffe422addd0b8000000000000036da8f03b0 <|
  consChunk 288 0x7fffffffffffffe984d3c60b800000000000002b054fb6b37ffffffffffffffe1aef6709 <|
  consChunk 288 0x80000000000000052839073c7ffffffffffffffd10b27a9c7fffffffffffffed83bbfff9 <|
  consChunk 288 0x7fffffffffffffff83547eb17ffffffffffffffb2588199c7fffffffffffffdea2e9b308 <|
  consChunk 288 0x8000000000263dfb36d1f2f68000000003ad46e3035e933e800000000000000696eb1d89 <|
  consChunk 288 0x8000000000014e5082e8ad8c80000000000257740045ef4e800000000002c01b1ef61030 <|
  consChunk 288 0x800000000000a325a7b54d0d800000000001404582447994800000000000bba0d05ba5ca <|
  consChunk 288 0x80000000000047a3526d55858000000000008bb422326fcc8000000000004a5abf634e8b <|
  consChunk 288 0x8000000000000a841b5fad5680000000000084d7adadb8e18000000000001d7e63a44e56 <|
  consChunk 288 0x80000000000030dbba8fe47580000000000004394d4cd5fe800000000000648b0c9e6a2b <|
  consChunk 288 0x8000000000004c90b7da201f80000000000008dd8adedffe80000000000038fb352ee14d <|
  consChunk 288 0x8000000000000360947e388c800000000000368007b958048000000000000efd2f12051f <|
  consChunk 288 0x8000000000000054f35f36988000000000001522fcc426268000000000001c67a96a1b1b <|
  0x800000000000fb3d7fc1f3ab800000000000a99101cab99e800000000000000081df15f6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5145` pass. -/
theorem node5145_first : firstCheck 5145 node5145 = true := by
  cega

/-- The fields `13` to `24` of the node `5145` pass. -/
theorem node5145_second : fieldsCheck 13 12 5145 node5145 = true := by
  cega

/-- The stored value of the node `5146`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5146 : ℕ :=
  consChunk 288 0x80000000000000aee4b1febd80000000000002cadb020c087ffffffffffffc4ebcaaf539 <|
  consChunk 288 0x800000000000005a7e1e95687fffffffffffff481740621a7fffffffffffff448d8e88a3 <|
  consChunk 288 0x7fffffffffffffcec3b0ad7f800000000000002bc5d420b97fffffffffffff8aa9d6caa8 <|
  consChunk 288 0x8000000000000024114108337ffffffffffffff671389ac98000000000000054b685cd5b <|
  consChunk 288 0x7fffffffffffffffce5cabda7fffffffffffffe4cc14294f800000000000003568a68af2 <|
  consChunk 288 0x7fffffffffffffea28efdc818000000000000029f7a7bac37ffffffffffffffe1cd634ef <|
  consChunk 288 0x800000000000000507ef31a37ffffffffffffffd3741ddbb7fffffffffffffedf80320b9 <|
  consChunk 288 0x7fffffffffffffff7b3055f27ffffffffffffffb3a56c60f7fffffffffffffdf7b769e28 <|
  consChunk 288 0x800000000025ec8e3fcdcd1e8000000003a73c859485d82e8000000000000006689b37c8 <|
  consChunk 288 0x80000000000142036255413380000000000250659d94b51f800000000002a6c43b3a07d6 <|
  consChunk 288 0x8000000000009effb07ef5ef800000000001353969b32925800000000000b8c84d47d106 <|
  consChunk 288 0x80000000000045446dc084aa8000000000008672a03083908000000000004948aaad40b9 <|
  consChunk 288 0x8000000000000a37495c099d8000000000007fdc92ad90a08000000000001c251ac61b3a <|
  consChunk 288 0x8000000000002f4727a52991800000000000040182f4a5628000000000006105f42907fe <|
  consChunk 288 0x80000000000049e5262ee49d80000000000008a3c97f245180000000000036b84bf107b2 <|
  consChunk 288 0x800000000000032f2121350b80000000000034acdacdad298000000000000e964b255114 <|
  consChunk 288 0x8000000000000052f0dc8eb9800000000000144185b14e068000000000001b72d3cd7eab <|
  0x800000000000fab245396842800000000000a86a52fee43680000000000000008103654d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5146` pass. -/
theorem node5146_first : firstCheck 5146 node5146 = true := by
  cega

/-- The fields `13` to `24` of the node `5146` pass. -/
theorem node5146_second : fieldsCheck 13 12 5146 node5146 = true := by
  cega

/-- The stored value of the node `5147`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5147 : ℕ :=
  consChunk 288 0x80000000000000aa8f33e4a380000000000002b9eb2d435d7ffffffffffffc62d97a83b6 <|
  consChunk 288 0x8000000000000058787fcccc7fffffffffffff4c9cbce20b7fffffffffffff48dddff372 <|
  consChunk 288 0x7fffffffffffffcfdb7e93bd800000000000002ae92a5dfb7fffffffffffff8da3e65b6e <|
  consChunk 288 0x80000000000000233d8b51007ffffffffffffff6936d5305800000000000005294f83efc <|
  consChunk 288 0x7fffffffffffffffb4a3fb6c7fffffffffffffe5711d420f80000000000000340003ec06 <|
  consChunk 288 0x7fffffffffffffeac8e17a8e8000000000000028f03b97d07ffffffffffffffe1f966242 <|
  consChunk 288 0x8000000000000004e7a226b57ffffffffffffffd5d431dcd7fffffffffffffee692797c6 <|
  consChunk 288 0x7fffffffffffffff72bc8e877ffffffffffffffb4ee321a27fffffffffffffe04eedc92f <|
  consChunk 288 0x8000000000259bed798650378000000003a1395506cf07d880000000000000063b7414b5 <|
  consChunk 288 0x8000000000013638cec1e32b800000000002497f81faf38a8000000000028e8019e0b1ad <|
  consChunk 288 0x8000000000009af54e8f827b8000000000012a97ad830c52800000000000b604d1b5e842 <|
  consChunk 288 0x80000000000042f50b39d1a380000000000081665e356ca9800000000000483ee92c5521 <|
  consChunk 288 0x80000000000009ec4c2078718000000000007b104ca2e19d8000000000001adac6909f92 <|
  consChunk 288 0x8000000000002dbd9d05761d80000000000003cc8ec5d4c18000000000005d970880ac07 <|
  consChunk 288 0x800000000000474a18f864cf800000000000086b4ea1d68c800000000000348b583a709f <|
  consChunk 288 0x800000000000030069a800fc80000000000032e674f9ac698000000000000e3130c46562 <|
  consChunk 288 0x8000000000000050fc49d16580000000000013682be9bb988000000000001a83bde4f27d <|
  0x800000000000fa27cd53efb3800000000000a7470b40540b80000000000000008029dff7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5147` pass. -/
theorem node5147_first : firstCheck 5147 node5147 = true := by
  cega

/-- The fields `13` to `24` of the node `5147` pass. -/
theorem node5147_second : fieldsCheck 13 12 5147 node5147 = true := by
  cega

/-- The stored value of the node `5148`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5148 : ℕ :=
  consChunk 288 0x80000000000000a6576c981780000000000002a973231d407ffffffffffffc7677d21757 <|
  consChunk 288 0x80000000000000568168e6677fffffffffffff51032a16177fffffffffffff4d0fbbb8a8 <|
  consChunk 288 0x7fffffffffffffd0eb2ab54e800000000000002a126f32637fffffffffffff9089a9b1cc <|
  consChunk 288 0x80000000000000226e839e2a7ffffffffffffff6b387f2458000000000000050819194ad <|
  consChunk 288 0x7fffffffffffffff9a9b7d377fffffffffffffe611eec7f08000000000000032a0d8a9b1 <|
  consChunk 288 0x7fffffffffffffeb647862c28000000000000027ef1c15f97ffffffffffffffe22f3a29e <|
  consChunk 288 0x8000000000000004c782b1cf7ffffffffffffffd82f5ab5e7fffffffffffffeed7464bbc <|
  consChunk 288 0x7fffffffffffffff69f389ec7ffffffffffffffb6357c3b47fffffffffffffe11d475d77 <|
  consChunk 288 0x8000000000254bef096214f280000000039b3e0d136dc15b80000000000000060f4f152b <|
  consChunk 288 0x8000000000012aded887071a80000000000242b975c2ff24800000000002772e442699fe <|
  consChunk 288 0x800000000000970769454a6780000000000120521a38ec4a800000000000b3540ebfa0fc <|
  consChunk 288 0x80000000000040b7499999c08000000000007c878dd66195800000000000473cf1732ce0 <|
  consChunk 288 0x80000000000009a322f9842a800000000000766dda98fa94800000000000199dbab20cf1 <|
  consChunk 288 0x8000000000002c3dc8cdef1e800000000000039a296be0978000000000005a4005ab4fab <|
  consChunk 288 0x80000000000044c0857e119580000000000008341a43313a80000000000032727604bfb7 <|
  consChunk 288 0x80000000000002d4598b1695800000000000312be13816088000000000000dcd8a638a5e <|
  consChunk 288 0x800000000000004f153937fd8000000000001296e9ef0d0e800000000000199a85eb4a3a <|
  0x800000000000f99da7473aae800000000000a6272d267c0080000000000000007f527185

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5148` pass. -/
theorem node5148_first : firstCheck 5148 node5148 = true := by
  cega

/-- The fields `13` to `24` of the node `5148` pass. -/
theorem node5148_second : fieldsCheck 13 12 5148 node5148 = true := by
  cega

/-- The stored value of the node `5149`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5149 : ℕ :=
  consChunk 288 0x80000000000000a23da4bb768000000000000299704c7c1d7ffffffffffffc899a2aab26 <|
  consChunk 288 0x8000000000000054994d0d937fffffffffffff554a7c74d07fffffffffffff51230e6b83 <|
  consChunk 288 0x7fffffffffffffd1f2345ea6800000000000002941be1e9e7fffffffffffff935aeae971 <|
  consChunk 288 0x8000000000000021a46488c67ffffffffffffff6d114a0d3800000000000004e7c94166f <|
  consChunk 288 0x7fffffffffffffff7fe86e847fffffffffffffe6aead3b8080000000000000314b54dcef <|
  consChunk 288 0x7fffffffffffffebfb875b7c8000000000000026f4584a127ffffffffffffffe26b53ad0 <|
  consChunk 288 0x8000000000000004a7be94697ffffffffffffffda8987c587fffffffffffffef427b8b44 <|
  consChunk 288 0x7fffffffffffffff60cead7a7ffffffffffffffb77dccaf07fffffffffffffe1e67d1f23 <|
  consChunk 288 0x800000000024fc61fc790f528000000003954b78bf1904858000000000000005e4061279 <|
  consChunk 288 0x8000000000011fe30b45cecb8000000000023c08cc082aec80000000000260ad3b220449 <|
  consChunk 288 0x8000000000009336d4f20329800000000001165a374e7ff3800000000000b0b25849b5fa <|
  consChunk 288 0x8000000000003e8ced9aa26c80000000000077ce3bcb8fac800000000000464185436a18 <|
  consChunk 288 0x800000000000095bd066494e80000000000071f03228afb5800000000000186c41d0c8f4 <|
  consChunk 288 0x8000000000002ac6531cfdd6800000000000036a0bc5b84d8000000000005702765882ef <|
  consChunk 288 0x8000000000004249486af0f280000000000007fe2e0f5838800000000000306bbc8c69f9 <|
  consChunk 288 0x80000000000002aae05a25048000000000002f7c2a084d318000000000000d6aff4fa6d4 <|
  consChunk 288 0x800000000000004d3b40c79280000000000011cdba03380b80000000000018b743e31560 <|
  0x800000000000f91341197d3f800000000000a50a253724ea80000000000000007e7d78e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5149` pass. -/
theorem node5149_first : firstCheck 5149 node5149 = true := by
  cega

/-- The fields `13` to `24` of the node `5149` pass. -/
theorem node5149_second : fieldsCheck 13 12 5149 node5149 = true := by
  cega

/-- The stored value of the node `5150`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5150 : ℕ :=
  consChunk 288 0x800000000000009e41dc9bad8000000000000289dff096ee7ffffffffffffc9c432f8219 <|
  consChunk 288 0x8000000000000052c0683f3b7fffffffffffff5972e0b49f7fffffffffffff5517fbb581 <|
  consChunk 288 0x7fffffffffffffd2f04c68ca80000000000000287723a25b7fffffffffffff9617a3169b <|
  consChunk 288 0x8000000000000020df51f5957ffffffffffffff6ebc383c4800000000000004c861be210 <|
  consChunk 288 0x7fffffffffffffff6448f7247fffffffffffffe7477ae406800000000000002fff8dee15 <|
  consChunk 288 0x7fffffffffffffec8df469b78000000000000025fff169d67ffffffffffffffe2aaff718 <|
  consChunk 288 0x80000000000000048877a8257ffffffffffffffdce5b374e7fffffffffffffefaae1fa9d <|
  consChunk 288 0x7fffffffffffffff5749c4e87ffffffffffffffb8c8f1ad07fffffffffffffe2aa92e687 <|
  consChunk 288 0x800000000024ad193975bb7b80000000038f6246099f95a08000000000000005b97a8bdb <|
  consChunk 288 0x8000000000011535a1a94e9e8000000000023562b8beb1f88000000000024adff0d5c0c2 <|
  consChunk 288 0x8000000000008f83f9cad3948000000000010ca3ca0e395d800000000000ae1b6c558e14 <|
  consChunk 288 0x8000000000003c76f016b0808000000000007333be1015e0800000000000454af68e2bcc <|
  consChunk 288 0x8000000000000916573e05ed8000000000006d930f1de8bf8000000000001744e64ea4fc <|
  consChunk 288 0x80000000000029562151fa5e800000000000033bf7f316ba80000000000053df478d92e4 <|
  consChunk 288 0x8000000000003fe4e72bb0fe80000000000007c98b6fadd98000000000002e75859d2fd4 <|
  consChunk 288 0x8000000000000283ec69642c8000000000002dd682777c148000000000000d09473c680a <|
  consChunk 288 0x800000000000004b6dfa2b7d800000000000110c884c20cc80000000000017da004f25a2 <|
  0x800000000000f889020db16e800000000000a3f07a0d1e2180000000000000007daa7d3c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5150` pass. -/
theorem node5150_first : firstCheck 5150 node5150 = true := by
  cega

/-- The fields `13` to `24` of the node `5150` pass. -/
theorem node5150_second : fieldsCheck 13 12 5150 node5150 = true := by
  cega

/-- The stored value of the node `5151`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5151 : ℕ :=
  consChunk 288 0x800000000000009a639df6b2800000000000027abf028b3e7ffffffffffffcae75ea62dd <|
  consChunk 288 0x8000000000000050f69a8b397fffffffffffff5d7ce336337fffffffffffff58ef08f960 <|
  consChunk 288 0x7fffffffffffffd3e57395a98000000000000027b290cb6f7fffffffffffff98c01b463b <|
  consChunk 288 0x80000000000000201f4c0dc57ffffffffffffff7037ee640800000000000004a9e039ee7 <|
  consChunk 288 0x7fffffffffffffff47a4752e7fffffffffffffe7dc76f9cc800000000000002ebd6bd0dc <|
  consChunk 288 0x7fffffffffffffed1bc48d5f800000000000002511d2080b7ffffffffffffffe2ecd2c8d <|
  consChunk 288 0x800000000000000469bda1537ffffffffffffffdf452f6487ffffffffffffff01091b69f <|
  consChunk 288 0x7fffffffffffffff4d65b8af7ffffffffffffffba17a18007fffffffffffffe3699ca1b2 <|
  consChunk 288 0x8000000000245df58026e46f80000000038982e010c125e680000000000000058f9b1672 <|
  consChunk 288 0x8000000000010acc0a06537d8000000000022ebeac27525a80000000000235b2199692e1 <|
  consChunk 288 0x8000000000008bee96ca64498000000000010326cb1406d2800000000000ab8b61bf031c <|
  consChunk 288 0x8000000000003a754376b2b58000000000006eb3d00749e580000000000044578c369952 <|
  consChunk 288 0x80000000000008d2b7d434af8000000000006953935bcf2d8000000000001626ab6d31b9 <|
  consChunk 288 0x80000000000027ec895c4c38800000000000030fc0b6eb2680000000000050d685e64138 <|
  consChunk 288 0x8000000000003d9367a539a7800000000000079631a14b0f8000000000002c8ea5216b62 <|
  consChunk 288 0x800000000000025f66a622398000000000002c3a64b8de958000000000000ca839fba356 <|
  consChunk 288 0x8000000000000049ad029190800000000000105329398d7b8000000000001702ae87d1a1 <|
  0x800000000000f7febf467a72800000000000a2d9909ad2a380000000000000007cd9e3f8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5151` pass. -/
theorem node5151_first : firstCheck 5151 node5151 = true := by
  cega

/-- The fields `13` to `24` of the node `5151` pass. -/
theorem node5151_second : fieldsCheck 13 12 5151 node5151 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
