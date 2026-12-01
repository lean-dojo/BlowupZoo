/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0685
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5576` to `5583` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5576` to `5583`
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

* `node5576` to `node5583`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5576_first`, `_second` to `node5583_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5576`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5576 : ℕ :=
  consChunk 288 0x80000000000000002203f9f180000000000000007123d3107ffffffffffffffe9c869264 <|
  consChunk 288 0x800000000000000013bfb1317fffffffffffffffdfeaa9d87fffffffffffffffdc164592 <|
  consChunk 288 0x7ffffffffffffffff509389780000000000000000fcaff357fffffffffffffffef765525 <|
  consChunk 288 0x8000000000000000060b42727ffffffffffffffffa668e5480000000000000000c788b91 <|
  consChunk 288 0x7ffffffffffffffffb6b62f87ffffffffffffffffb66560e800000000000000005f56270 <|
  consChunk 288 0x7ffffffffffffffffe9b279c8000000000000000057bf61880000000000000000026d163 <|
  consChunk 288 0x7fffffffffffffffff07a0ef800000000000000003337b907ffffffffffffffffd631ea1 <|
  consChunk 288 0x7ffffffffffffffffdb893d47fffffffffffffffff5458317ffffffffffffffffc85884b <|
  consChunk 288 0x80000000000147c1778ab73c80000000003b2a0dbace19de7fffffffffffffffffdc4cf6 <|
  consChunk 288 0x800000000000023412a06aac800000000000067c4e446f43800000000000119aa20b6df2 <|
  consChunk 288 0x8000000000000526a7157ba08000000000000006970ebb9480000000000000dfaceab8e0 <|
  consChunk 288 0x800000000000001d3ccd0cfb8000000000000022504b82c3800000000000008c0a63c6eb <|
  consChunk 288 0x800000000000000039df17ad80000000000000025a88362f800000000000000232c42e8a <|
  consChunk 288 0x80000000000000008429f2a78000000000000000e6b0541a8000000000000002aeea48ea <|
  consChunk 288 0x8000000000000000089904a68000000000000003dcce4f4f80000000000000001ab36463 <|
  consChunk 288 0x8000000000000000f0ba1a1080000000000000003d5641618000000000000003e22fb7d1 <|
  consChunk 288 0x80000000000000000f28ed4780000000000000009ad4ad2580000000000000015e77be04 <|
  0x8000000000006f8753b5d66980000000000019537d55267c8000000000000000139a9ad5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5576` pass. -/
theorem node5576_first : firstCheck 5576 node5576 = true := by
  cega

/-- The fields `13` to `24` of the node `5576` pass. -/
theorem node5576_second : fieldsCheck 13 12 5576 node5576 = true := by
  cega

/-- The stored value of the node `5577`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5577 : ℕ :=
  consChunk 288 0x80000000000000002147444880000000000000006f1b79e97ffffffffffffffea2387ede <|
  consChunk 288 0x80000000000000001345fac27fffffffffffffffe09831397fffffffffffffffdcd82fef <|
  consChunk 288 0x7ffffffffffffffff558405080000000000000000f7e734f7fffffffffffffffefde208c <|
  consChunk 288 0x800000000000000005e378db7ffffffffffffffffa95c3c180000000000000000c27aa69 <|
  consChunk 288 0x7ffffffffffffffffb8fd20f7ffffffffffffffffb784413800000000000000005c84bea <|
  consChunk 288 0x7ffffffffffffffffeae3eca8000000000000000055be3728000000000000000002e5162 <|
  consChunk 288 0x7fffffffffffffffff0462f18000000000000000031a48337ffffffffffffffffd6d1e23 <|
  consChunk 288 0x7ffffffffffffffffdc505897fffffffffffffffff4fe3cf7ffffffffffffffffc9a4a35 <|
  consChunk 288 0x8000000000014597a6b28a2780000000003ac942732a910a7fffffffffffffffffe2cc07 <|
  consChunk 288 0x8000000000000230d4fd56bb8000000000000670ee773f76800000000000117ff5cfb76f <|
  consChunk 288 0x800000000000051e59dd62bd80000000000000069d1bb48a80000000000000de2fa9646f <|
  consChunk 288 0x800000000000001d1549484380000000000000222363e0f3800000000000008b2e305632 <|
  consChunk 288 0x800000000000000038cf0c1d80000000000000025befa050800000000000000231a85664 <|
  consChunk 288 0x800000000000000084c8bdf08000000000000000e6e1968b8000000000000002af24f824 <|
  consChunk 288 0x80000000000000000a9922d88000000000000003d49e8da680000000000000001cb987e3 <|
  consChunk 288 0x8000000000000000ef1a901380000000000000003da7a2308000000000000003de194bc6 <|
  consChunk 288 0x80000000000000000eeb0e5d800000000000000099d6656680000000000000015bd81b6c <|
  0x8000000000006f5339ed8e96800000000000193abc32f94880000000000000001385868b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5577` pass. -/
theorem node5577_first : firstCheck 5577 node5577 = true := by
  cega

/-- The fields `13` to `24` of the node `5577` pass. -/
theorem node5577_second : fieldsCheck 13 12 5577 node5577 = true := by
  cega

/-- The stored value of the node `5578`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5578 : ℕ :=
  consChunk 288 0x800000000000000020ad93ef80000000000000006d3bd1307ffffffffffffffea7b72d53 <|
  consChunk 288 0x800000000000000012e7a5b27fffffffffffffffe12829a57fffffffffffffffdd7a2757 <|
  consChunk 288 0x7ffffffffffffffff590c57480000000000000000f3b06967ffffffffffffffff02db0db <|
  consChunk 288 0x800000000000000005c5ccc57ffffffffffffffffab50f5e80000000000000000beac88e <|
  consChunk 288 0x7ffffffffffffffffba89ed57ffffffffffffffffb8a7485800000000000000005a8de25 <|
  consChunk 288 0x7ffffffffffffffffeb8a8fa800000000000000005425d3380000000000000000030995e <|
  consChunk 288 0x7fffffffffffffffff05b47d800000000000000003090a1b7ffffffffffffffffd7768d1 <|
  consChunk 288 0x7ffffffffffffffffdcf59ba7fffffffffffffffff5008507ffffffffffffffffcaaa3df <|
  consChunk 288 0x800000000001436ff46f59c180000000003a690681e472ba7fffffffffffffffffe57a9c <|
  consChunk 288 0x800000000000022d8cd70de880000000000006656230acae800000000000116569308350 <|
  consChunk 288 0x8000000000000516195893a680000000000000069099dd8880000000000000dc953188f2 <|
  consChunk 288 0x800000000000001ce56d723e8000000000000021ee2929cf800000000000008a3f6b356e <|
  consChunk 288 0x800000000000000037a2d54c8000000000000002590632c880000000000000022e3d9a27 <|
  consChunk 288 0x8000000000000000840c39958000000000000000e684f9678000000000000002ab78e8a2 <|
  consChunk 288 0x80000000000000000aec71b28000000000000003cc4f97fd80000000000000001d1fa8df <|
  consChunk 288 0x8000000000000000ed2c31b480000000000000003d2e4d708000000000000003d9885baf <|
  consChunk 288 0x80000000000000000eae19a3800000000000000098aabefb800000000000000158cf6544 <|
  0x8000000000006f1f2488c45f80000000000019220b0e832a800000000000000013708363

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5578` pass. -/
theorem node5578_first : firstCheck 5578 node5578 = true := by
  cega

/-- The fields `13` to `24` of the node `5578` pass. -/
theorem node5578_second : fieldsCheck 13 12 5578 node5578 = true := by
  cega

/-- The stored value of the node `5579`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5579 : ℕ :=
  consChunk 288 0x8000000000000000203a1d8280000000000000006b881fcf7ffffffffffffffeacffc496 <|
  consChunk 288 0x800000000000000012a73dbf7fffffffffffffffe197e45a7fffffffffffffffddf94035 <|
  consChunk 288 0x7ffffffffffffffff5b0ad4b80000000000000000f0186b27ffffffffffffffff062c32b <|
  consChunk 288 0x800000000000000005b32aaf7ffffffffffffffffac2f08580000000000000000bc3c5fc <|
  consChunk 288 0x7ffffffffffffffffbb4afe97ffffffffffffffffb9cf3fe800000000000000005986564 <|
  consChunk 288 0x7ffffffffffffffffeb9922f8000000000000000052ffd838000000000000000002d2cc0 <|
  consChunk 288 0x7fffffffffffffffff0c040780000000000000000300836f7ffffffffffffffffd82086b <|
  consChunk 288 0x7ffffffffffffffffdd75cc97fffffffffffffffff55369c7ffffffffffffffffcb62c34 <|
  consChunk 288 0x80000000000141498b4377ba80000000003a09637d3d93927fffffffffffffffffe3fb6d <|
  consChunk 288 0x800000000000022a4db2a10880000000000006598ff81844800000000000114b3ca75ead <|
  consChunk 288 0x800000000000050ded7e092580000000000000067032695c80000000000000dad4988e7d <|
  consChunk 288 0x800000000000001caa29c32e8000000000000021b299e2b8800000000000008936b2402a <|
  consChunk 288 0x80000000000000003676107d80000000000000025198b06280000000000000022887116e <|
  consChunk 288 0x8000000000000000823c8c0b8000000000000000e5343c418000000000000002a2f48f73 <|
  consChunk 288 0x80000000000000000961f37c8000000000000003c40e597b80000000000000001b736eb6 <|
  consChunk 288 0x8000000000000000ead303d380000000000000003c2faafc8000000000000003d4091d13 <|
  consChunk 288 0x80000000000000000e720bc18000000000000000973ceea480000000000000015588a731 <|
  0x8000000000006eeb449ca56880000000000019097f1a2dc38000000000000000135b80ce

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5579` pass. -/
theorem node5579_first : firstCheck 5579 node5579 = true := by
  cega

/-- The fields `13` to `24` of the node `5579` pass. -/
theorem node5579_second : fieldsCheck 13 12 5579 node5579 = true := by
  cega

/-- The stored value of the node `5580`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5580 : ℕ :=
  consChunk 288 0x80000000000000001fe82ed7800000000000000069fb9bb67ffffffffffffffeb216f1b7 <|
  consChunk 288 0x800000000000000012810b9a7fffffffffffffffe1eb4f947fffffffffffffffde59af48 <|
  consChunk 288 0x7ffffffffffffffff5bb14d780000000000000000ed0ca6d7ffffffffffffffff080a335 <|
  consChunk 288 0x800000000000000005aa2b9f7ffffffffffffffffac19ef980000000000000000bafe804 <|
  consChunk 288 0x7ffffffffffffffffbb5a2bc7ffffffffffffffffbafaeba80000000000000000594ff7c <|
  consChunk 288 0x7ffffffffffffffffeb233b580000000000000000523e1e780000000000000000024cd61 <|
  consChunk 288 0x7fffffffffffffffff16a6a9800000000000000002ff9ad47ffffffffffffffffd8ceb90 <|
  consChunk 288 0x7ffffffffffffffffddd54ce7fffffffffffffffff5ec4807ffffffffffffffffcbd7b4d <|
  consChunk 288 0x8000000000013f242b063d4f800000000039aa5ff64a75b07fffffffffffffffffded9b7 <|
  consChunk 288 0x8000000000000227387f14f5800000000000064d84d9e6768000000000001131b72f8f35 <|
  consChunk 288 0x8000000000000505dd51cb3480000000000000064945dcac80000000000000d8fb8e4070 <|
  consChunk 288 0x800000000000001c67868c3280000000000000217af958be80000000000000881bd104ff <|
  consChunk 288 0x80000000000000003569ed20800000000000000249ade4ee800000000000000222c56d34 <|
  consChunk 288 0x8000000000000000809fe5258000000000000000e33691f58000000000000002981b10d8 <|
  consChunk 288 0x8000000000000000074ee17b8000000000000003bc0e071380000000000000001906a4e8 <|
  consChunk 288 0x8000000000000000e868e46680000000000000003b6be77a8000000000000003cdba47da <|
  consChunk 288 0x80000000000000000e36e16a800000000000000095c65b4e80000000000000015259a8bc <|
  0x8000000000006eb7c259ff5580000000000018f129928a89800000000000000013467160

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5580` pass. -/
theorem node5580_first : firstCheck 5580 node5580 = true := by
  cega

/-- The fields `13` to `24` of the node `5580` pass. -/
theorem node5580_second : fieldsCheck 13 12 5580 node5580 = true := by
  cega

/-- The stored value of the node `5581`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5581 : ℕ :=
  consChunk 288 0x80000000000000001fac516b8000000000000000688a8e057ffffffffffffffeb707d4d6 <|
  consChunk 288 0x8000000000000000126bfb047fffffffffffffffe22c03a87fffffffffffffffdea5c5aa <|
  consChunk 288 0x7ffffffffffffffff5b78fea80000000000000000ea5f93b7ffffffffffffffff08f5f20 <|
  consChunk 288 0x800000000000000005a76bdc7ffffffffffffffffab6815180000000000000000ba8826c <|
  consChunk 288 0x7ffffffffffffffffbaf67637ffffffffffffffffbc275a18000000000000000059a10ac <|
  consChunk 288 0x7ffffffffffffffffea588278000000000000000051be202800000000000000000194c93 <|
  consChunk 288 0x7fffffffffffffffff240199800000000000000003039fa47ffffffffffffffffd97ea14 <|
  consChunk 288 0x7ffffffffffffffffde1f09d7fffffffffffffffff6b15f87ffffffffffffffffcc205aa <|
  consChunk 288 0x8000000000013d00158e72d38000000000394bfdd6e024af7fffffffffffffffffd76771 <|
  consChunk 288 0x8000000000000224657cac5c80000000000006415dfac1748000000000001118fdd2b26c <|
  consChunk 288 0x80000000000004fdec58a7cf80000000000000062bef0c2a80000000000000d71ebf5e20 <|
  consChunk 288 0x800000000000001c2463b55280000000000000215239e3228000000000000086fc91cef1 <|
  consChunk 288 0x8000000000000000348b704f8000000000000002464fb11e80000000000000021fb6a851 <|
  consChunk 288 0x8000000000000000806f7efb8000000000000000e139a25a80000000000000028e91a859 <|
  consChunk 288 0x8000000000000000066c7a528000000000000003b463855a800000000000000017d9fd45 <|
  consChunk 288 0x8000000000000000e680230d80000000000000003b7f59398000000000000003c71e0e68 <|
  consChunk 288 0x80000000000000000dfc9760800000000000000094a5e37a80000000000000014f7644a0 <|
  0x8000000000006e84403251c280000000000018d8e1d523fb800000000000000013317464

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5581` pass. -/
theorem node5581_first : firstCheck 5581 node5581 = true := by
  cega

/-- The fields `13` to `24` of the node `5581` pass. -/
theorem node5581_second : fieldsCheck 13 12 5581 node5581 = true := by
  cega

/-- The stored value of the node `5582`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5582 : ℕ :=
  consChunk 288 0x80000000000000001f76df8180000000000000006724f2c97ffffffffffffffebbe18c6c <|
  consChunk 288 0x8000000000000000125ba6b37fffffffffffffffe26719d07fffffffffffffffdeeb9e0b <|
  consChunk 288 0x7ffffffffffffffff5b073b080000000000000000e7d2f127ffffffffffffffff099f6a3 <|
  consChunk 288 0x800000000000000005a64e897ffffffffffffffffaa8f50d80000000000000000ba47897 <|
  consChunk 288 0x7ffffffffffffffffba75d2f7ffffffffffffffffbd50913800000000000000005a14dc7 <|
  consChunk 288 0x7ffffffffffffffffe979f50800000000000000005150c078000000000000000000d2220 <|
  consChunk 288 0x7fffffffffffffffff31e6e580000000000000000308e54a7ffffffffffffffffda2ce28 <|
  consChunk 288 0x7ffffffffffffffffde620627fffffffffffffffff77fa397ffffffffffffffffcc5c833 <|
  consChunk 288 0x8000000000013adde36ed91e800000000038ee39c56b42507fffffffffffffffffcf7100 <|
  consChunk 288 0x8000000000000221d01790c480000000000006352fcb1a728000000000001100f552de73 <|
  consChunk 288 0x80000000000004f618a7687780000000000000061d68c7f580000000000000d5480d7ef3 <|
  consChunk 288 0x800000000000001be4acfcf980000000000000213b0009938000000000000085e0f68837 <|
  consChunk 288 0x800000000000000033c9a8e48000000000000002495c6ae3800000000000000220553b8d <|
  consChunk 288 0x800000000000000081d0c0d08000000000000000dfbefa1c8000000000000002880dc636 <|
  consChunk 288 0x800000000000000007664e2d8000000000000003acf7e76c800000000000000018f429f1 <|
  consChunk 288 0x8000000000000000e56edfcd80000000000000003c5e7f778000000000000003c0a9d65e <|
  consChunk 288 0x80000000000000000dc32a738000000000000000941200c180000000000000014cc416db <|
  0x8000000000006e50a956aa6b80000000000018c09eedb1098000000000000000131c9098

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5582` pass. -/
theorem node5582_first : firstCheck 5582 node5582 = true := by
  cega

/-- The fields `13` to `24` of the node `5582` pass. -/
theorem node5582_second : fieldsCheck 13 12 5582 node5582 = true := by
  cega

/-- The stored value of the node `5583`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5583 : ℕ :=
  consChunk 288 0x80000000000000001f377707800000000000000065b9fcc47ffffffffffffffec0b3ecc9 <|
  consChunk 288 0x8000000000000000124313fa7fffffffffffffffe2aa49527fffffffffffffffdf3a012c <|
  consChunk 288 0x7ffffffffffffffff5b08f4d80000000000000000e5257a97ffffffffffffffff0abee25 <|
  consChunk 288 0x800000000000000005a201fa7ffffffffffffffffaa0aea880000000000000000b9a3fef <|
  consChunk 288 0x7ffffffffffffffffba3234b7ffffffffffffffffbe7272f800000000000000005a41f95 <|
  consChunk 288 0x7ffffffffffffffffe8cb8ba8000000000000000050c4ae880000000000000000002e0e1 <|
  consChunk 288 0x7fffffffffffffffff3e109e8000000000000000030b92c07ffffffffffffffffdad6057 <|
  consChunk 288 0x7ffffffffffffffffdeae0b17fffffffffffffffff83277e7ffffffffffffffffccad80f <|
  consChunk 288 0x80000000000138be5ee39cd6800000000038910bbe4095ac7fffffffffffffffffc8d79d <|
  consChunk 288 0x800000000000021f556ea1d08000000000000628ff22c81c80000000000010e94739fe27 <|
  consChunk 288 0x80000000000004ee5afc254480000000000000061416a3a080000000000000d371500c90 <|
  consChunk 288 0x800000000000001ba6cb11f480000000000000212ca7ece98000000000000084c693d4ec <|
  consChunk 288 0x80000000000000003303ab0480000000000000024fd4a7ef800000000000000222f2138a <|
  consChunk 288 0x800000000000000083abf40a8000000000000000deb74a308000000000000002830d79ed <|
  consChunk 288 0x8000000000000000094ab1938000000000000003a59c4ed380000000000000001b83fb66 <|
  consChunk 288 0x8000000000000000e502b38780000000000000003d59e8758000000000000003ba71f40f <|
  consChunk 288 0x80000000000000000d8a9781800000000000000093e60d07800000000000000149f31b42 <|
  0x8000000000006e1cf73c6d6080000000000018a85e06316180000000000000001307c80f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5583` pass. -/
theorem node5583_first : firstCheck 5583 node5583 = true := by
  cega

/-- The fields `13` to `24` of the node `5583` pass. -/
theorem node5583_second : fieldsCheck 13 12 5583 node5583 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
