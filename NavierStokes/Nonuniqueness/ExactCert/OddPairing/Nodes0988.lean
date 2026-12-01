/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0976
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7904` to `7911` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7904` to `7911`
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

* `node7904` to `node7911`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7904_first`, `_second` to `node7911_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7904`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7904 : ℕ :=
  consChunk 288 0x7fffffffffffff94b4ae56cf7fffffffffffff94bd66bf5f80000000000000664cdc75a7 <|
  consChunk 288 0x7fffffffffffffb7602a34b88000000000000052f84c1f34800000000000005dc0482015 <|
  consChunk 288 0x800000000000002efe97b2917fffffffffffffec045c386e800000000000003988578a29 <|
  consChunk 288 0x7ffffffffffffff361a8908f80000000000000191502bcc87fffffffffffffdca979482a <|
  consChunk 288 0x800000000000000ec3bf8e43800000000000000cd69e023e7fffffffffffffed58a7b6be <|
  consChunk 288 0x8000000000000005ebf5f3637ffffffffffffff2ecc2c3ea8000000000000000d155ead1 <|
  consChunk 288 0x80000000000000009183e0267ffffffffffffff5cd76229380000000000000054bc83f2a <|
  consChunk 288 0x80000000000000075f2018a47ffffffffffffffdfc177dad8000000000000009896c65ae <|
  consChunk 288 0x8000000086cf36d26b654dc5800000007c9cb3adefa0faf080000000000000023b8badef <|
  consChunk 288 0x8000000045078c26cd0e2bee80000000597865f9db8a3a1e800000007a7159815b7a8977 <|
  consChunk 288 0x80000000046e3cfecb168e99800000002505dec927c8bcab80000000367765ba4941b135 <|
  consChunk 288 0x800000000a182be91fa6675a800000001231711ac42e5556800000001bafe10dc6fe80b5 <|
  consChunk 288 0x800000000095a96be4670fd980000000060c5bffe04e0f2280000000037595a7328e5143 <|
  consChunk 288 0x800000000203c2947088920b80000000004a3b7f211a3cdd8000000004133ef7e44e527d <|
  consChunk 288 0x80000000015fe8361a00d8498000000000760fc2f2f6a4ca8000000001266b8caec54c3a <|
  consChunk 288 0x80000000000ffadb67105df18000000000fe410cddb795108000000000151a3c449f37a3 <|
  consChunk 288 0x80000000000000000fec37e480000000000a6396bb0de8b780000000008ca05320952640 <|
  0x8000000000024c00c276fb9e8000000000024b7245b2ce9c8000000000000000014e150a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7904` pass. -/
theorem node7904_first : firstCheck 7904 node7904 = true := by
  cega

/-- The fields `13` to `24` of the node `7904` pass. -/
theorem node7904_second : fieldsCheck 13 12 7904 node7904 = true := by
  cega

/-- The stored value of the node `7905`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7905 : ℕ :=
  consChunk 288 0x7fffffffffffff963afaa6be7fffffffffffff964e4d97678000000000000064ca0eafa5 <|
  consChunk 288 0x7fffffffffffffb827cd68ae8000000000000051f3979491800000000000005c7dd7d8bc <|
  consChunk 288 0x800000000000002eaf45ae827fffffffffffffec2cd90f27800000000000003905ada48d <|
  consChunk 288 0x7ffffffffffffff3658cb0b0800000000000001904eafda27fffffffffffffdcd039a0e9 <|
  consChunk 288 0x800000000000000ebf38493b800000000000000ccbd7d4a77fffffffffffffed5d3256ff <|
  consChunk 288 0x8000000000000005eaae5cc27ffffffffffffff2f87c50788000000000000000d746e291 <|
  consChunk 288 0x80000000000000008a76872f7ffffffffffffff5da799a0e80000000000000053bd1d5b7 <|
  consChunk 288 0x800000000000000747140abc7ffffffffffffffdf5d65f278000000000000009712867e3 <|
  consChunk 288 0x80000000830abf209d7e7ef980000000791ad84b717e1a4080000000000000024455e537 <|
  consChunk 288 0x80000000433c702a9f6ad103800000005711972a39d239478000000077132dec619ece1d <|
  consChunk 288 0x8000000004544fc91c4e82658000000024268f1d916c0ab480000000351c34345a58cb4b <|
  consChunk 288 0x8000000009eb5679862e7db78000000011d5e11a451b1b3f800000001b1582c6a8b10c2e <|
  consChunk 288 0x8000000000929cb3d84752578000000005f711867de777868000000003679e417ce6cf44 <|
  consChunk 288 0x8000000001fb90e8e71cbe9980000000004a9933eb5869a28000000004066aa55d1462ac <|
  consChunk 288 0x80000000015d751a0018fcbc80000000007234b691bc9f348000000001260293e7c86e36 <|
  consChunk 288 0x80000000001047c5ce02c4a28000000000f9754e665bb59f80000000001563759f468f87 <|
  consChunk 288 0x80000000000000000fbe19ee80000000000a37ee35706f7b80000000008927d3c6dbe81a <|
  0x800000000002428b7204b5f580000000000241fd8d43d9cb8000000000000000014b595e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7905` pass. -/
theorem node7905_first : firstCheck 7905 node7905 = true := by
  cega

/-- The fields `13` to `24` of the node `7905` pass. -/
theorem node7905_second : fieldsCheck 13 12 7905 node7905 = true := by
  cega

/-- The stored value of the node `7906`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7906 : ℕ :=
  consChunk 288 0x7fffffffffffff97c4cc092b7fffffffffffff97e24cbd3680000000000000634497175a <|
  consChunk 288 0x7fffffffffffffb8f45172058000000000000050ea79f38e800000000000005b37829632 <|
  consChunk 288 0x800000000000002e5b5c21e17fffffffffffffec5719c7ad80000000000000387e41d89d <|
  consChunk 288 0x7ffffffffffffff36ae74f298000000000000018f212bb2b7fffffffffffffdcfad3b532 <|
  consChunk 288 0x800000000000000eb98fc63c800000000000000cc078dd507fffffffffffffed63937f11 <|
  consChunk 288 0x8000000000000005e90ddcea7ffffffffffffff304bf3a678000000000000000dceae1c3 <|
  consChunk 288 0x8000000000000000838616717ffffffffffffff5e7be5cc580000000000000052bf07c32 <|
  consChunk 288 0x80000000000000072ec554507ffffffffffffffdefdf1447800000000000000958cb3ea6 <|
  consChunk 288 0x800000007f55ff79b9ada38e8000000075a7f9146943f5a780000000000000024cb06920 <|
  consChunk 288 0x8000000041772dd03e5ac3528000000054b390e230996ca68000000073c25dac15c98170 <|
  consChunk 288 0x80000000043a906b00e1612b800000002349148bb0145d5a8000000033c4c08f51f0f595 <|
  consChunk 288 0x8000000009be40f40b6a1c3280000000117a4e2ed9bfffcb800000001a7bda1be8d2c123 <|
  consChunk 288 0x80000000008f9f90ce79046e8000000005e1738d48de5e5780000000035981bbb168016f <|
  consChunk 288 0x8000000001f367c7deacefbc80000000004ae8a74cac6b508000000003f96147bf221c5b <|
  consChunk 288 0x80000000015afd2f7e334f6680000000006e758616eb24e48000000001257abb5b5ceb2b <|
  consChunk 288 0x800000000010a3454ad5c49a8000000000f4c3c49ecfb3fe800000000015b6aaf5c96943 <|
  consChunk 288 0x80000000000000000f8ff1f280000000000a1a019d3ca892800000000085c7c9b6dd1532 <|
  0x8000000000023921948c932280000000000238944a324cb9800000000000000001489d60

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7906` pass. -/
theorem node7906_first : firstCheck 7906 node7906 = true := by
  cega

/-- The fields `13` to `24` of the node `7906` pass. -/
theorem node7906_second : fieldsCheck 13 12 7906 node7906 = true := by
  cega

/-- The stored value of the node `7907`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7907 : ℕ :=
  consChunk 288 0x7fffffffffffff9951968fd77fffffffffffff9978d49c5d8000000000000061bcfe3d77 <|
  consChunk 288 0x7fffffffffffffb9c556aeb0800000000000004fdd6001428000000000000059edc2b11b <|
  consChunk 288 0x800000000000002e031691127fffffffffffffec8304d7178000000000000037f25fc1eb <|
  consChunk 288 0x7ffffffffffffff371ab99a08000000000000018dc9393ac7fffffffffffffdd291df0ee <|
  consChunk 288 0x800000000000000eb2d0477c800000000000000cb487d12b7fffffffffffffed6bbcba88 <|
  consChunk 288 0x8000000000000005e71730447ffffffffffffff311824c928000000000000000e2402db4 <|
  consChunk 288 0x80000000000000007cb5bb067ffffffffffffff5f53d169880000000000000051c2cd94d <|
  consChunk 288 0x800000000000000716422f607ffffffffffffffdea33754a80000000000000094061d546 <|
  consChunk 288 0x800000007bb09d19f053a4ba800000007243bd4e406755d680000000000000025499823c <|
  consChunk 288 0x800000003fb7a884ca2367a380000000525e267084801f9580000000707ea05a9a17d156 <|
  consChunk 288 0x800000000420fdb7a307930680000000226d64a952a72a32800000003270f833862b6a7d <|
  consChunk 288 0x800000000990e79a0680c85880000000111eb384c37a2e4a8000000019e2e0290083e760 <|
  consChunk 288 0x80000000008cb15cdfe63b638000000005cb7df833ec431d80000000034b3e8a953eecc7 <|
  consChunk 288 0x8000000001eb4421dfe8b11880000000004b2940c8aa37eb8000000003ec1e79a6dd3df8 <|
  consChunk 288 0x8000000001587d73f14681b880000000006ad10527b384d0800000000124d1b503ca2fa5 <|
  consChunk 288 0x8000000000110d01ca46d4f78000000000f02a6edb7029728000000000161331933335ad <|
  consChunk 288 0x80000000000000000f61c15580000000000a0a10db11c32f8000000000827f0c2d13819b <|
  0x8000000000022fc35b0283268000000000022f36ad72403880000000000000000145e117

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7907` pass. -/
theorem node7907_first : firstCheck 7907 node7907 = true := by
  cega

/-- The fields `13` to `24` of the node `7907` pass. -/
theorem node7907_second : fieldsCheck 13 12 7907 node7907 = true := by
  cega

/-- The stored value of the node `7908`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7908 : ℕ :=
  consChunk 288 0x7fffffffffffff9ae0e1e60f7fffffffffffff9b116a1415800000000000006033b91e75 <|
  consChunk 288 0x7fffffffffffffba9a8b0a05800000000000004ecca778ef8000000000000058a10195e4 <|
  consChunk 288 0x800000000000002da6a652c77fffffffffffffecb084a92b800000000000003762479338 <|
  consChunk 288 0x7ffffffffffffff379d0feba8000000000000018c48054117fffffffffffffdd5af76303 <|
  consChunk 288 0x800000000000000eaafece5d800000000000000ca80adfc17fffffffffffffed75a56f8a <|
  consChunk 288 0x8000000000000005e4c94d877ffffffffffffff31ebfd7f98000000000000000e743474c <|
  consChunk 288 0x8000000000000000760a40ba7ffffffffffffff602f2864b80000000000000050c8ecc8d <|
  consChunk 288 0x8000000000000006fd96ddb37ffffffffffffffde4d72884800000000000000927f614c2 <|
  consChunk 288 0x80000000781a4bdc71fb004b800000006eedd9c89161636d80000000000000025c0e047a <|
  consChunk 288 0x800000003dfdcb35c6b8cbb980000000501134ab5aa98e67800000006d47ba9682a487fc <|
  consChunk 288 0x800000000407970d2f760e1580000000219379823d82da17800000003120ceb65792ceb2 <|
  consChunk 288 0x8000000009634833272949ba8000000010c30ed9e74601c680000000194a91a2c30d82f8 <|
  consChunk 288 0x800000000089d182a28037188000000005b52da4124d315c80000000033cd3b1e88d6374 <|
  consChunk 288 0x8000000001e3233806cc3aed80000000004b5a71544ab5078000000003de9e7e739b4c8e <|
  consChunk 288 0x800000000155f2fd00e6f05c800000000067461bb2d4c04e80000000012405502f69481e <|
  consChunk 288 0x800000000011847a8e6888c98000000000eba769a23171368000000000167846d1bac7cb <|
  consChunk 288 0x80000000000000000f33898180000000000a0837ae513cf180000000007f4c85ca15f9aa <|
  0x8000000000022671035fa13080000000000225e4f4fcee57800000000000000001432488

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7908` pass. -/
theorem node7908_first : firstCheck 7908 node7908 = true := by
  cega

/-- The fields `13` to `24` of the node `7908` pass. -/
theorem node7908_second : fieldsCheck 13 12 7908 node7908 = true := by
  cega

/-- The stored value of the node `7909`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7909 : ℕ :=
  consChunk 288 0x7fffffffffffff9c72580eac7fffffffffffff9cabb5ff8b800000000000005ea91a2033 <|
  consChunk 288 0x7fffffffffffffbb73b3f16a800000000000004db893f2e08000000000000057518b3021 <|
  consChunk 288 0x800000000000002d462b21cb7fffffffffffffecdf8a890c8000000000000036ce25ba15 <|
  consChunk 288 0x7ffffffffffffff38356214b8000000000000018a9e022027fffffffffffffdd904dfc0a <|
  consChunk 288 0x800000000000000ea2179d55800000000000000c9b06f6157fffffffffffffed814edcbf <|
  consChunk 288 0x8000000000000005e21d445c7ffffffffffffff32c782c848000000000000000ebee15ee <|
  consChunk 288 0x80000000000000006f8aa2527ffffffffffffff610e1e7958000000000000004fd1c8bd3 <|
  consChunk 288 0x8000000000000006e4cc38a07ffffffffffffffddfd0519680000000000000090f8cedd7 <|
  consChunk 288 0x800000007492def0037e9542800000006ba62080122108e180000000000000026308bff2 <|
  consChunk 288 0x800000003c49905c17a4e488800000004dccac5bd2882fae800000006a1d8c9cc0f04b4e <|
  consChunk 288 0x8000000003ee5cea7eb3349d8000000020bb5652f087a31a800000002fd444681f55b02b <|
  consChunk 288 0x80000000093563c60df2c496800000001067634dbb7f600e8000000018b2f2b6980925aa <|
  consChunk 288 0x800000000086ff934495cd2380000000059e8190a7e2ab1d80000000032e4161588ccb30 <|
  consChunk 288 0x8000000001db031476f7d08480000000004b7bbea7ff64628000000003d0df1b978a7c11 <|
  consChunk 288 0x8000000001535b442af35219800000000063d3e3a8db199c80000000012313b06544de0e <|
  consChunk 288 0x80000000001208fb7a33334f8000000000e739290e0c759c800000000016e509f800be2d <|
  consChunk 288 0x80000000000000000f054be380000000000a14604dcbb9e380000000007c2f54f90eed43 <|
  0x8000000000021d2aca80e6ce8000000000021c9f5daf657a8000000000000000014067b9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7909` pass. -/
theorem node7909_first : firstCheck 7909 node7909 = true := by
  cega

/-- The fields `13` to `24` of the node `7909` pass. -/
theorem node7909_second : fieldsCheck 13 12 7909 node7909 = true := by
  cega

/-- The stored value of the node `7910`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7910 : ℕ :=
  consChunk 288 0x7fffffffffffff9e05cc644d7fffffffffffff9e478ca622800000000000005d1d49d55a <|
  consChunk 288 0x7fffffffffffffbc50b2dd01800000000000004ca149c27c8000000000000055ff8804c3 <|
  consChunk 288 0x800000000000002ce1afd9407fffffffffffffed100fece98000000000000036360f2079 <|
  consChunk 288 0x7ffffffffffffff38e4213bf80000000000000188cac6f257fffffffffffffddc9213f84 <|
  consChunk 288 0x800000000000000e980cc0c7800000000000000c8d7f48987fffffffffffffed8ec5c27d <|
  consChunk 288 0x8000000000000005df056ff37ffffffffffffff33ab2ba138000000000000000f037b00e <|
  consChunk 288 0x800000000000000069401fed7ffffffffffffff61f15f6118000000000000004edda180e <|
  consChunk 288 0x8000000000000006cbe6f2527ffffffffffffffddb27b9998000000000000008f72569a0 <|
  consChunk 288 0x80000000711a52677ff6dd2d80000000686c899dc5477701800000000000000269825fe6 <|
  consChunk 288 0x800000003a9b067905897613800000004b90981870a739608000000067001a926fcb38c4 <|
  consChunk 288 0x8000000003d55144357f8124800000001fe50a3235fbc80a800000002e8b69fcd84e2367 <|
  consChunk 288 0x8000000009073fa76c375cb680000000100bbb0be08d28c780000000181c1144a03874a7 <|
  consChunk 288 0x8000000000843b53f0076b268000000005877ba2faf5da1080000000031f8956944cf6a3 <|
  consChunk 288 0x8000000001d2e2dafaa11d2080000000004b8ccd73767eb18000000003c2e02b4dd84716 <|
  consChunk 288 0x800000000150b46140d8291d80000000006079bbaedc0664800000000121fb7a03b51078 <|
  consChunk 288 0x800000000012999b78410f008000000000e2dea08c3b133c800000000017587cc6c8e98c <|
  consChunk 288 0x80000000000000000ed709ee80000000000a2e3ddd5dd06980000000007926e0d3e5dc1f <|
  0x80000000000213f0e73e722380000000000213661e61ce178000000000000000013daab1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7910` pass. -/
theorem node7910_first : firstCheck 7910 node7910 = true := by
  cega

/-- The fields `13` to `24` of the node `7910` pass. -/
theorem node7910_second : fieldsCheck 13 12 7910 node7910 = true := by
  cega

/-- The stored value of the node `7911`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7911 : ℕ :=
  consChunk 288 0x7fffffffffffff9f9b39705e7fffffffffffff9fe4eb9119800000000000005b9048ff00 <|
  consChunk 288 0x7fffffffffffffbd3183824f800000000000004b86cfd4dc8000000000000054aaff2ca5 <|
  consChunk 288 0x800000000000002c792c03b87fffffffffffffed4215e1cb80000000000000359a02cd5a <|
  consChunk 288 0x7ffffffffffffff39aa39ba280000000000000186cd21fcf7fffffffffffffde0580dc5a <|
  consChunk 288 0x800000000000000e8cc6ebf9800000000000000c7f753c877fffffffffffffed9e21604f <|
  consChunk 288 0x8000000000000005db6e28397ffffffffffffff3497d9e048000000000000000f414ccf1 <|
  consChunk 288 0x80000000000000006335d69d7ffffffffffffff62da053368000000000000004dec925dc <|
  consChunk 288 0x8000000000000006b2e7afaa7ffffffffffffffdd6e867928000000000000008deb8f258 <|
  consChunk 288 0x800000006db0cb8fddb3f9ba80000000654133dba70175c080000000000000026f71bf14 <|
  consChunk 288 0x8000000038f2500a34e93f5180000000495d1c474988bd5e8000000063ef8caf651ece53 <|
  consChunk 288 0x8000000003bc77867acecaee800000001f10b012d42fb973800000002d4660821533d2e2 <|
  consChunk 288 0x8000000008d8e5a0b2c2f76d800000000fb0277011f63b6880000000178604f5051c601f <|
  consChunk 288 0x80000000008184bf9759dd7680000000057020d1bab6827d800000000310aeed4e7cf194 <|
  consChunk 288 0x8000000001cac2df3704a7ec80000000004b8d6786ad77888000000003b4a3c590448051 <|
  consChunk 288 0x80000000014dfd255e25ed6880000000005d374ac6f79ca7800000000120bbe8da79d1e8 <|
  consChunk 288 0x8000000000133543d5f4b5b38000000000de974eb19f01e5800000000017d18a1972af9a <|
  consChunk 288 0x80000000000000000ea8c51b80000000000a554f9579bfbb80000000007632ddbbf512b5 <|
  0x8000000000020ac39e66d3ff8000000000020a397be2b8188000000000000000013aed75

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7911` pass. -/
theorem node7911_first : firstCheck 7911 node7911 = true := by
  cega

/-- The fields `13` to `24` of the node `7911` pass. -/
theorem node7911_second : fieldsCheck 13 12 7911 node7911 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
