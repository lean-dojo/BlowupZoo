/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0052
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `512` to `519` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `512` to `519`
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

* `node0512` to `node0519`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0512_first`, `_second` to `node0519_first`, `_second`: the two tests of a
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

/-- The stored value of the node `512`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0512 : ℕ :=
  consChunk 288 0x8000000000000093048e56847ffffffffffffff0bfee14dd80000000000000f050db8a13 <|
  consChunk 288 0x7fffffffffffffcf14109dc6800000000000004c9e5791037fffffffffffffdbe6344bbe <|
  consChunk 288 0x7fffffffffffffcc483641ea80000000000000187b61163f7fffffffffffffcfe5bb9575 <|
  consChunk 288 0x7ffffffffffffff3c422bd33800000000000002fef663c447fffffffffffffe9af8582bb <|
  consChunk 288 0x7fffffffffffffd52e3bc2d28000000000000008da7791d38000000000000004a5945268 <|
  consChunk 288 0x7ffffffffffffff8dc2bea3c8000000000000014ec969ffa7ffffffffffffffb76c68e4a <|
  consChunk 288 0x7ffffffffffffff3764d18bf7fffffffffffffdf65ec0e0c800000000000000992b14818 <|
  consChunk 288 0x7fffffffffffffe665a525d47ffffffffffffff823ddefbc800000000000001116301c0c <|
  consChunk 288 0x800000000017f55729c2ce8580000000044efcfcef23c03b7ffffffffffffff40b971a87 <|
  consChunk 288 0x800000000076321fc48800d9800000000014f8dfc589380c8000000001664b2286a13895 <|
  consChunk 288 0x80000000000aba6f9ac21047800000000029ead9fe07707480000000003194ee8fcf4412 <|
  consChunk 288 0x80000000002bb2aa5820db1880000000000e9adab0a37eb680000000002e64840352ebd9 <|
  consChunk 288 0x800000000008729da2940543800000000001bc5ee28d1ab4800000000005c034cb20993d <|
  consChunk 288 0x80000000000f54b4a610a05f80000000000862cbfdfae23b800000000021f7a79fb29148 <|
  consChunk 288 0x800000000018080c1fc1a06b800000000002a91bcd4ecced800000000002214fe4223b96 <|
  consChunk 288 0x800000000003001cebd26d9380000000000af1112489c57a800000000009ded0f7b39d96 <|
  consChunk 288 0x8000000000000001f25ec02b8000000000048fbfa6c21c7c800000000012fee4d9503baa <|
  0x800000000000913f2d5361a48000000000008ca22a9356f88000000000000000098a5071

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `512` pass. -/
theorem node0512_first : firstCheck 512 node0512 = true := by
  cega

/-- The fields `13` to `24` of the node `512` pass. -/
theorem node0512_second : fieldsCheck 13 12 512 node0512 = true := by
  cega

/-- The stored value of the node `513`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0513 : ℕ :=
  consChunk 288 0x8000000000000094e87c7e7c7ffffffffffffff181a60a1480000000000000f2d77567e7 <|
  consChunk 288 0x7fffffffffffffcf8f86d522800000000000004e0a46cd957fffffffffffffdc93a25f29 <|
  consChunk 288 0x7fffffffffffffcc892219ef8000000000000018ebd1b0c47fffffffffffffce5a2cd065 <|
  consChunk 288 0x7ffffffffffffff45e4c6d078000000000000030413538397fffffffffffffe82fbcfc52 <|
  consChunk 288 0x7fffffffffffffd4636d5aa48000000000000008f888336b8000000000000005f96f1b1c <|
  consChunk 288 0x7ffffffffffffff9ebcce27c8000000000000014622790927ffffffffffffffba5083e3d <|
  consChunk 288 0x7ffffffffffffff36e943c8d7fffffffffffffde4fa758748000000000000009b8d45fc7 <|
  consChunk 288 0x7fffffffffffffe56f81cd777ffffffffffffff8eb8e2b5d80000000000000103a8303c5 <|
  consChunk 288 0x8000000000170d798270eaa680000000044dfb3cf780b4bc7ffffffffffffff361351a62 <|
  consChunk 288 0x800000000077b8cd6d6c80fd800000000013dada3f97a4cd8000000001673d78c71c708b <|
  consChunk 288 0x80000000000ad8c957e5738080000000002b81b6ddef4f3080000000002fc79daa98a52c <|
  consChunk 288 0x80000000002b42d8a89ea6ce80000000000fb4d746db21a480000000002cee0d4212890a <|
  consChunk 288 0x800000000008685bbb54b96180000000000201a622427ee38000000000057526ee2e98e1 <|
  consChunk 288 0x80000000000ea6e77eca35768000000000087e3f807d46b580000000002252ed22e56419 <|
  consChunk 288 0x800000000018cab78b5c7d38800000000002a706506f442380000000000208959970bbb1 <|
  consChunk 288 0x800000000002dbf6acbdb36d80000000000a1b3a9ab2b7d1800000000009ed1c9804902a <|
  consChunk 288 0x8000000000000001fb9fecdc800000000004d722cbf35783800000000013a458a91a87b4 <|
  0x800000000000915f8be0c7c68000000000008cb6d43e0772800000000000000009a50412

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `513` pass. -/
theorem node0513_first : firstCheck 513 node0513 = true := by
  cega

/-- The fields `13` to `24` of the node `513` pass. -/
theorem node0513_second : fieldsCheck 13 12 513 node0513 = true := by
  cega

/-- The stored value of the node `514`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0514 : ℕ :=
  consChunk 288 0x8000000000000096ce8304787ffffffffffffff2486265d680000000000000f561e97fe4 <|
  consChunk 288 0x7fffffffffffffd012eb0b4a800000000000004f77c19b947fffffffffffffdd47cd7a7f <|
  consChunk 288 0x7fffffffffffffccd457355a80000000000000195b4f733f7fffffffffffffcccc4324eb <|
  consChunk 288 0x7ffffffffffffff50072529580000000000000308a0e7c4e7fffffffffffffe6ac25c9ce <|
  consChunk 288 0x7fffffffffffffd3a0cf41748000000000000009162c5ddf800000000000000752581599 <|
  consChunk 288 0x7ffffffffffffffb03b169538000000000000013cf338efb7ffffffffffffffbda1dcad5 <|
  consChunk 288 0x7ffffffffffffff36ef718827fffffffffffffdd4092046e8000000000000009decbe89d <|
  consChunk 288 0x7fffffffffffffe47f849cd27ffffffffffffff9b998cf79800000000000000f51d88b2b <|
  consChunk 288 0x8000000000162c4de89d570880000000044cffb19dff444a7ffffffffffffff2bccce46e <|
  consChunk 288 0x80000000007939e9e89742af800000000012c62714c866fe80000000016821a087fb9821 <|
  consChunk 288 0x80000000000af528dbb1a9f680000000002d18994219680e80000000002dffce8653ba67 <|
  consChunk 288 0x80000000002ac572137ffe6f800000000010d88afc460f2e80000000002b7305df7169b9 <|
  consChunk 288 0x8000000000085dac2c299c2c800000000002545a375eabfd8000000000052e142a6aee94 <|
  consChunk 288 0x80000000000dfb32f48cc72d80000000000899fc487fcc978000000000229e33f91e3e14 <|
  consChunk 288 0x80000000001981f1c2d31830800000000002a5827c4b23a0800000000001fb90f8781983 <|
  consChunk 288 0x800000000002be47e506cc2c8000000000094c8cfdd80946800000000009f876247b5f6f <|
  consChunk 288 0x8000000000000002050d50728000000000051cd3fb88c45180000000001441d66f2fe11a <|
  0x80000000000091805a55f3f88000000000008ccbdae8e1c6800000000000000009bff251

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `514` pass. -/
theorem node0514_first : firstCheck 514 node0514 = true := by
  cega

/-- The fields `13` to `24` of the node `514` pass. -/
theorem node0514_second : fieldsCheck 13 12 514 node0514 = true := by
  cega

/-- The stored value of the node `515`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0515 : ℕ :=
  consChunk 288 0x8000000000000098b75ec8137ffffffffffffff31500f10280000000000000f7ef7aabaa <|
  consChunk 288 0x7fffffffffffffd09ee43fc58000000000000050e61546ab7fffffffffffffde021a90d2 <|
  consChunk 288 0x7fffffffffffffcd29901dca8000000000000019c9efb3fb7fffffffffffffcb3baeaf44 <|
  consChunk 288 0x7ffffffffffffff5aaca92818000000000000030c965b56f7fffffffffffffe5255f472b <|
  consChunk 288 0x7fffffffffffffd2e693061380000000000000093352311b8000000000000008b03f1cb3 <|
  consChunk 288 0x7ffffffffffffffc236b6147800000000000001333e1f4357ffffffffffffffc1614d2bc <|
  consChunk 288 0x7ffffffffffffff377af256a7fffffffffffffdc3970bcd3800000000000000a0491575e <|
  consChunk 288 0x7fffffffffffffe3964388d57ffffffffffffffa8daf08da800000000000000e5c329c36 <|
  consChunk 288 0x80000000001551b99a38d22c80000000044c0a7c0c5d41457ffffffffffffff21ed6f12f <|
  consChunk 288 0x80000000007ab54a5722bdc0800000000011baf659fb77f6800000000168f76bf109c2f5 <|
  consChunk 288 0x80000000000b0f80449fb08880000000002eaeda24629c1c80000000002c3dee448659f4 <|
  consChunk 288 0x80000000002a3ad27da517b78000000000120544e3f80fad800000000029f432a8b80710 <|
  consChunk 288 0x800000000008528dbf3d262c800000000002b4002be8ba75800000000004eb598d35ae1d <|
  consChunk 288 0x80000000000d5226c0140b55800000000008b6274c54e31a800000000022d924e5ad8899 <|
  consChunk 288 0x80000000001a2c9bfb812156800000000002a48e79261b32800000000001fa7006dfaf65 <|
  consChunk 288 0x800000000002a73775b9fd7e8000000000088625dedc283e80000000000a0103fce1f5f4 <|
  consChunk 288 0x80000000000000020ea7bd71800000000005604664cd49d4800000000014d6403c0c4c68 <|
  0x80000000000091a18521563f8000000000008ce12af3a589800000000000000009db1bbc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `515` pass. -/
theorem node0515_first : firstCheck 515 node0515 = true := by
  cega

/-- The fields `13` to `24` of the node `515` pass. -/
theorem node0515_second : fieldsCheck 13 12 515 node0515 = true := by
  cega

/-- The stored value of the node `516`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0516 : ℕ :=
  consChunk 288 0x800000000000009aa3c375ec7ffffffffffffff3e854c7ec80000000000000fa7f74f33e <|
  consChunk 288 0x7fffffffffffffd1341456a2800000000000005254946f957fffffffffffffdec1f600be <|
  consChunk 288 0x7fffffffffffffcd8888dde4800000000000001a37c67fad7fffffffffffffc9a823f662 <|
  consChunk 288 0x7ffffffffffffff65d88e34e8000000000000030feb0e3ab7fffffffffffffe39c0909b2 <|
  consChunk 288 0x7fffffffffffffd234ea2f4b80000000000000094fe8ff63800000000000000a131024c0 <|
  consChunk 288 0x7ffffffffffffffd4a878eb78000000000000012905bf6ef7ffffffffffffffc58f82d61 <|
  consChunk 288 0x7ffffffffffffff388f34c107fffffffffffffdb3b07572b800000000000000a2a1fb46a <|
  consChunk 288 0x7fffffffffffffe2b455e7ec7ffffffffffffffb677d4b12800000000000000d599b9722 <|
  consChunk 288 0x8000000000147d71f7a57a9080000000044b19f70ee4b8387ffffffffffffff187c982d7 <|
  consChunk 288 0x80000000007c2a3cb1067755800000000010b9a2240460e7800000000169bfc6bcd6ab4d <|
  consChunk 288 0x80000000000b27cedf573c6580000000003044144a6a9ec980000000002a821d790233ed <|
  consChunk 288 0x800000000029a33594c0dc478000000000133a2fe32b73978000000000287297c24e3a54 <|
  consChunk 288 0x80000000000846ffa2f77a618000000000032017a6c91c7b800000000004ad49084c7a88 <|
  consChunk 288 0x80000000000cac55ec28162e800000000008d2eac58dcb5f80000000002303928867bdf8 <|
  consChunk 288 0x80000000001ac99b7e2b617b800000000002a4288258ffe9800000000002054fd3f296cd <|
  consChunk 288 0x80000000000296dd36478f96800000000007c9132464f82080000000000a06ed8c10bbd8 <|
  consChunk 288 0x800000000000000218700a9e800000000005a0f951eb90f780000000001560885bfc0ca4 <|
  0x80000000000091c2df196b6a8000000000008cf697265f83800000000000000009f680e1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `516` pass. -/
theorem node0516_first : firstCheck 516 node0516 = true := by
  cega

/-- The fields `13` to `24` of the node `516` pass. -/
theorem node0516_second : fieldsCheck 13 12 516 node0516 = true := by
  cega

/-- The stored value of the node `517`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0517 : ℕ :=
  consChunk 288 0x800000000000009c9433761c7ffffffffffffff4c2fca08080000000000000fd1155090c <|
  consChunk 288 0x7fffffffffffffd1d2fae0b58000000000000053c2b6b0fd7fffffffffffffdf86f6baa9 <|
  consChunk 288 0x7fffffffffffffcdf115f1b7800000000000001aa4ddc7357fffffffffffffc811751979 <|
  consChunk 288 0x7ffffffffffffff718d4bd778000000000000031297815af7fffffffffffffe210aeef54 <|
  consChunk 288 0x7fffffffffffffd18c11811e80000000000000096be22de3800000000000000b7aa5f6a0 <|
  consChunk 288 0x7ffffffffffffffe789587e08000000000000011e4c59c4f7ffffffffffffffca2d3eeb4 <|
  consChunk 288 0x7ffffffffffffff3a2f462f07fffffffffffffda46109e0d800000000000000a4f74be69 <|
  consChunk 288 0x7fffffffffffffe1da575d057ffffffffffffffc46a7df2f800000000000000c4a2b9821 <|
  consChunk 288 0x800000000013af0ff2a4f99880000000044a2b1881e122f87ffffffffffffff0f81b309c <|
  consChunk 288 0x80000000007d979fce7b467e80000000000fc29d8f5e435d80000000016a7c803a15a6c5 <|
  consChunk 288 0x80000000000b3e1f1e27ed62800000000031d81c03b0b9f8800000000028cc46485d1166 <|
  consChunk 288 0x800000000028fec0f0d7cfb2800000000014765464c920fc800000000026ef670143021c <|
  consChunk 288 0x8000000000083b013cac3534800000000003981e4b6f22ff800000000004742c4321f449 <|
  consChunk 288 0x80000000000c0a538ea7c8fc800000000008f07565a085878000000000231d7407c8b0f7 <|
  consChunk 288 0x80000000001b57ddc121ec97800000000002a44eeb4279938000000000021c39a5866877 <|
  consChunk 288 0x8000000000028d43141bc27d80000000000716533ecc34ba80000000000a0a5bae65bb70 <|
  consChunk 288 0x800000000000000222671312800000000005de7904a4920d800000000015dfb2d58762d9 <|
  0x80000000000091e42acfb9ed8000000000008d0be20474fa80000000000000000a12224e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `517` pass. -/
theorem node0517_first : firstCheck 517 node0517 = true := by
  cega

/-- The fields `13` to `24` of the node `517` pass. -/
theorem node0517_second : fieldsCheck 13 12 517 node0517 = true := by
  cega

/-- The stored value of the node `518`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0518 : ℕ :=
  consChunk 288 0x800000000000009e88e25d147ffffffffffffff5a54452cf80000000000000ffa4e55f27 <|
  consChunk 288 0x7fffffffffffffd27bdf19cc800000000000005530304ab37fffffffffffffe050f84d37 <|
  consChunk 288 0x7fffffffffffffce6335cef4800000000000001b112ea61e7fffffffffffffc677a4ea00 <|
  consChunk 288 0x7ffffffffffffff7dcc1b24d80000000000000314961953a7fffffffffffffe083b9c390 <|
  consChunk 288 0x7fffffffffffffd0ec59a94780000000000000098731986f800000000000000ce6bfe4e1 <|
  consChunk 288 0x7fffffffffffffffad2e09768000000000000011313872127ffffffffffffffcf3b8c6b1 <|
  consChunk 288 0x7ffffffffffffff3c5da22a07fffffffffffffd95b37ea90800000000000000a74917713 <|
  consChunk 288 0x7fffffffffffffe108e9bc307ffffffffffffffd2ac8052c800000000000000b2e0c5149 <|
  consChunk 288 0x800000000012e6288bebf8408000000004493a208a33968d7ffffffffffffff07044fb58 <|
  consChunk 288 0x80000000007efc14881852a780000000000ed65efc67a5e080000000016b2fe32dd8c95b <|
  consChunk 288 0x80000000000b528236fd59028000000000336ae952cbce8b8000000000271c3d0f65ef24 <|
  consChunk 288 0x8000000000284d9528e366ed800000000015b8a163ec7eb68000000000256be4f06135bf <|
  consChunk 288 0x8000000000082e91fa1f6e858000000000041b903ca0ba6d80000000000440484ce53f60 <|
  consChunk 288 0x80000000000b6caea7c668858000000000090ef8e53334b980000000002326db1c851538 <|
  consChunk 288 0x80000000001bd65f3b947779800000000002a5001912300b8000000000023f21264d146a <|
  consChunk 288 0x8000000000028a6618d2db198000000000066ed595d13c3680000000000a0b79eee7f554 <|
  consChunk 288 0x80000000000000022c8db65c800000000006185e9fdbf3b780000000001652d63db7b0f8 <|
  0x8000000000009205187f0f558000000000008d20bbbadc5680000000000000000a2e0097

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `518` pass. -/
theorem node0518_first : firstCheck 518 node0518 = true := by
  cega

/-- The fields `13` to `24` of the node `518` pass. -/
theorem node0518_second : fieldsCheck 13 12 518 node0518 = true := by
  cega

/-- The stored value of the node `519`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0519 : ℕ :=
  consChunk 288 0x80000000000000a081a84d257ffffffffffffff68f1845a880000000000001023a4a840e <|
  consChunk 288 0x7fffffffffffffd32ec5e7ac80000000000000569cfcabc07fffffffffffffe120262ba5 <|
  consChunk 288 0x7fffffffffffffcedf193007800000000000001b7c9e398e7fffffffffffffc4daefc77e <|
  consChunk 288 0x7ffffffffffffff8a94b934e80000000000000315e37e1467fffffffffffffdef567d285 <|
  consChunk 288 0x7fffffffffffffd0562b65908000000000000009a1cd645e800000000000000e56fcbcda <|
  consChunk 288 0x8000000000000000e7f64f97800000000000001075c13a597ffffffffffffffd4bbdfb4a <|
  consChunk 288 0x7ffffffffffffff3f1c1336c7fffffffffffffd87b15e208800000000000000a9979fc2b <|
  consChunk 288 0x7fffffffffffffe040b56a2f7ffffffffffffffe136a505d800000000000000a057aa613 <|
  consChunk 288 0x8000000000122264604c96da800000000448436f68a443747fffffffffffffeff0c36288 <|
  consChunk 288 0x800000000080563d09625e0d80000000000df54ab88dcd9480000000016bdc329469203d <|
  consChunk 288 0x80000000000b650a622ed980800000000034fc79257eed0780000000002571e3c07ee1e5 <|
  consChunk 288 0x8000000000278fe1cda001b8800000000016fffb291bbf94800000000023e94acc2fef15 <|
  consChunk 288 0x80000000000821b12cb5ced1800000000004a9e591ec2f8180000000000411e1260b6aac <|
  consChunk 288 0x80000000000ad3ee08a22d278000000000092ea83e6d5bc68000000000231fe7cf4e6eb6 <|
  consChunk 288 0x80000000001c4433be292618800000000002a63a726daf6f8000000000026de421a0f8b0 <|
  consChunk 288 0x8000000000028e370e87ffda800000000005d37aa3ae8f3d80000000000a0a782e644b42 <|
  consChunk 288 0x800000000000000236e4d8938000000000064e4f5afc8bd3800000000016b91c1d625204 <|
  0x800000000000922567924dde8000000000008d34e3a701d680000000000000000a4a1c4d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `519` pass. -/
theorem node0519_first : firstCheck 519 node0519 = true := by
  cega

/-- The fields `13` to `24` of the node `519` pass. -/
theorem node0519_second : fieldsCheck 13 12 519 node0519 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
