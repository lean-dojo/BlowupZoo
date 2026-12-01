/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0549
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4488` to `4495` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4488` to `4495`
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

* `node4488` to `node4495`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4488_first`, `_second` to `node4495_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4488`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4488 : ℕ :=
  consChunk 288 0x800000000000021a6893f5078000000000000326ecc2d2957ffffffffffffc0e8938165d <|
  consChunk 288 0x800000000000013e7ed96f817ffffffffffffe8f568a99907ffffffffffffe711ec13d45 <|
  consChunk 288 0x7fffffffffffff74bd8ccc3f8000000000000041a88aee6b7fffffffffffff332ece90b2 <|
  consChunk 288 0x800000000000003ca9b5b0627fffffffffffff8d4b1c7dae8000000000000077e0f5a833 <|
  consChunk 288 0x7fffffffffffffc7d45208c57fffffffffffffd153d2979980000000000000575282dd6b <|
  consChunk 288 0x7ffffffffffffffa64225f708000000000000034a780e560800000000000000e035762dc <|
  consChunk 288 0x7fffffffffffffff3b432df280000000000000259374c43b7fffffffffffffd2013e58b1 <|
  consChunk 288 0x7fffffffffffffe1ee5cec71800000000000000b81f82c6e7fffffffffffffd35a89ffe8 <|
  consChunk 288 0x80000003fbb668ede00d390b80000004d5303154436f05657ffffffffffffffea75920d2 <|
  consChunk 288 0x800000009f939404784a98b78000000123b1efaa7c4429ba800000025f0373b1d7389031 <|
  consChunk 288 0x80000000076861712c3ce764800000004238818ab86ba80e80000000699a6f74e7fe9a72 <|
  consChunk 288 0x800000000c8b97c4eac22d088000000018f3a1096467fe63800000002dbf63de1865f45b <|
  consChunk 288 0x80000000048abffecc7100e28000000007632aba7947046c80000000036ea135a0ffb04b <|
  consChunk 288 0x80000000047ab8f7a5176a8680000000002e88e914f5b583800000000633c3d65860a0be <|
  consChunk 288 0x800000000234cd938686e91f8000000001f7db81bc36a17780000000012b0296ac5b6f01 <|
  consChunk 288 0x80000000003d1196c24a69e88000000002d281d0b19a3a4a80000000005ab2adb63635da <|
  consChunk 288 0x8000000000000000ef98418780000000000ee415e8496acf800000000153074cb66f4c85 <|
  0x80000000000a4197fc6128c480000000000a40a34e05d0f68000000000000000065b58b0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4488` pass. -/
theorem node4488_first : firstCheck 4488 node4488 = true := by
  cega

/-- The fields `13` to `24` of the node `4488` pass. -/
theorem node4488_second : fieldsCheck 13 12 4488 node4488 = true := by
  cega

/-- The stored value of the node `4489`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4489 : ℕ :=
  consChunk 288 0x800000000000020b3165f2ac80000000000003152ff823427ffffffffffffc1ee87169c2 <|
  consChunk 288 0x8000000000000138a650375b7ffffffffffffe95e3d9cb3c7ffffffffffffe7af13bbc18 <|
  consChunk 288 0x7fffffffffffff78fb2015ab800000000000003fd45822297fffffffffffff38a503766c <|
  consChunk 288 0x800000000000003bae3a96e57fffffffffffff8ece7a668a8000000000000075881c8e87 <|
  consChunk 288 0x7fffffffffffffc9df4dff1b7fffffffffffffd28f2d0faa80000000000000556c166848 <|
  consChunk 288 0x7ffffffffffffffaf7a36a88800000000000003366b54865800000000000000e4158d1fb <|
  consChunk 288 0x7ffffffffffffffffcdd525480000000000000254561b7fa7fffffffffffffd2d668f175 <|
  consChunk 288 0x7fffffffffffffe2db2b1373800000000000000bc083f7937fffffffffffffd431e147dc <|
  consChunk 288 0x80000003f6bfec3e2e3b180680000004cf73db9cba5e1c137fffffffffffffff127302df <|
  consChunk 288 0x800000009ede038f538e321080000001228263b53eacdc01800000025c4abcb01ee9614b <|
  consChunk 288 0x800000000760f2ff488d48db8000000041fc9f1c39e3f88d800000006926fa85baf31fd8 <|
  consChunk 288 0x800000000c7b04e2a9e954168000000018d1fb38103ba08e800000002d8f5ed6e5e0317c <|
  consChunk 288 0x800000000484fbc73ce3cd9580000000075be46318deacb880000000036aba3fb6f3aa3c <|
  consChunk 288 0x80000000047726b17b6388db80000000002e9041f9db3da680000000063039340427500c <|
  consChunk 288 0x80000000023119ab10d07b298000000001f70cafa6b691fd800000000129393d1b77053a <|
  consChunk 288 0x80000000003c58d7b16e94748000000002ce9015cfb1d06780000000005b5a6df79f202f <|
  consChunk 288 0x8000000000000000f3faafea80000000000e71896401bc8f8000000001507a00870510ef <|
  0x80000000000a416053b6121480000000000a4061a7d937c28000000000000000066c6faf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4489` pass. -/
theorem node4489_first : firstCheck 4489 node4489 = true := by
  cega

/-- The fields `13` to `24` of the node `4489` pass. -/
theorem node4489_second : fieldsCheck 13 12 4489 node4489 = true := by
  cega

/-- The stored value of the node `4490`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4490 : ℕ :=
  consChunk 288 0x80000000000001fbce1a039580000000000003032da028f57ffffffffffffc2f951b41ff <|
  consChunk 288 0x8000000000000132b862d4237ffffffffffffe9c821b96017ffffffffffffe84d919fe20 <|
  consChunk 288 0x7fffffffffffff7d402d8faa800000000000003dfaeb70bf7fffffffffffff3e2d12b5ff <|
  consChunk 288 0x800000000000003aad32ea387fffffffffffff9058912cf880000000000000732cccb3f4 <|
  consChunk 288 0x7fffffffffffffcbef6dcb3b7fffffffffffffd3cd8ee78380000000000000537b330aa6 <|
  consChunk 288 0x7ffffffffffffffb86d7de1a800000000000003225a606f3800000000000000e7f29c45c <|
  consChunk 288 0x8000000000000000bf8379528000000000000024f87d708e7fffffffffffffd3afd31aa8 <|
  consChunk 288 0x7fffffffffffffe3cc3171fb800000000000000bf99d64017fffffffffffffd50fb0f9b2 <|
  consChunk 288 0x80000003f1d14886038ec83880000004c9b9c37ef32a7b937fffffffffffffff8241b7ab <|
  consChunk 288 0x800000009e2a8b173e6e11318000000121577e363e31fe7080000002599b314bad0a5519 <|
  consChunk 288 0x8000000007599e8992e6d21e8000000041c1b3fcd8faf1158000000068b4d13721cadb69 <|
  consChunk 288 0x800000000c6aa4cd1e33e8cc8000000018b0b629c7828b75800000002d5fe6d78ddc9005 <|
  consChunk 288 0x80000000047f48bec3a0a7ac800000000754c536a0de7f75800000000366e416b44a4f8d <|
  consChunk 288 0x8000000004739b20726b1f7a80000000002e9720f5efdb2380000000062cd5925a843477 <|
  consChunk 288 0x80000000022d71b5f821324b8000000001f6416a08eef3118000000001276311532a76cf <|
  consChunk 288 0x80000000003b9480982054fd8000000002caa30cf7ef945d80000000005c00191dd325b2 <|
  consChunk 288 0x8000000000000000f872a52a80000000000e0812edbb233980000000014e031f6b98b972 <|
  0x80000000000a410c29c7132e80000000000a40036025306c8000000000000000067da5c6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4490` pass. -/
theorem node4490_first : firstCheck 4490 node4490 = true := by
  cega

/-- The fields `13` to `24` of the node `4490` pass. -/
theorem node4490_second : fieldsCheck 13 12 4490 node4490 = true := by
  cega

/-- The stored value of the node `4491`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4491 : ℕ :=
  consChunk 288 0x80000000000001ec3f79794180000000000002f0e65041037ffffffffffffc408edb0717 <|
  consChunk 288 0x800000000000012cb54bf8907ffffffffffffea330ee68107ffffffffffffe8ed5b27ede <|
  consChunk 288 0x7fffffffffffff818c5050a1800000000000003c1c662b0c7fffffffffffff43c6aac3b2 <|
  consChunk 288 0x8000000000000039a69659c67fffffffffffff91e96ea2ff8000000000000070cf302d02 <|
  consChunk 288 0x7fffffffffffffce046934587fffffffffffffd50ee8d56080000000000000517fe97a30 <|
  consChunk 288 0x7ffffffffffffffc119865ed8000000000000030e48464f5800000000000000ebcaf3b6b <|
  consChunk 288 0x800000000000000182fd67d58000000000000024aca87fb67fffffffffffffd48d753a4f <|
  consChunk 288 0x7fffffffffffffe4c13c22a4800000000000000c2d1a6ad77fffffffffffffd5f4158758 <|
  consChunk 288 0x80000003eceaefe38be90e5680000004c40254220245cfec7ffffffffffffffff6a02b3b <|
  consChunk 288 0x800000009d7943261777624d8000000120316593faff55c28000000256f521014b456d56 <|
  consChunk 288 0x80000000075265e23fb29f93800000004187d01ef593ff3280000000684408bf90f61c46 <|
  consChunk 288 0x800000000c5a7a4f36b4da7c80000000188fd854420c4496800000002d3106f7d8b3c963 <|
  consChunk 288 0x800000000479a713f2a28eac80000000074dd06d9322d26c8000000003631ffbb6bd185b <|
  consChunk 288 0x80000000047016d06aa0a9a480000000002e9d64850307ec8000000006299a421fdb40b1 <|
  consChunk 288 0x800000000229d70cd5f08ff08000000001f579ca18f5a29a8000000001258114b6d0cd3c <|
  consChunk 288 0x80000000003ac4b749d4ac7f8000000002c6bb6020411e4c80000000005ca3075a36205a <|
  consChunk 288 0x8000000000000000fd00840280000000000da81a1e10963c80000000014ba377e54a9d80 <|
  0x80000000000a409b77aa740480000000000a3f886fa935608000000000000000068efb2c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4491` pass. -/
theorem node4491_first : firstCheck 4491 node4491 = true := by
  cega

/-- The fields `13` to `24` of the node `4491` pass. -/
theorem node4491_second : fieldsCheck 13 12 4491 node4491 = true := by
  cega

/-- The stored value of the node `4492`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4492 : ℕ :=
  consChunk 288 0x80000000000001dc862ff14780000000000002de5a7e6e3a7ffffffffffffc51d573b4ce <|
  consChunk 288 0x80000000000001269d3091837ffffffffffffea9f00923dc7ffffffffffffe98e6766f2c <|
  consChunk 288 0x7fffffffffffff85df346996800000000000003a38e366227fffffffffffff49718bdd37 <|
  consChunk 288 0x80000000000000389a55f2f57fffffffffffff93812cc835800000000000006e6f611e67 <|
  consChunk 288 0x7fffffffffffffd01dfeec977fffffffffffffd6532cae9c800000000000004f7a4294b1 <|
  consChunk 288 0x7ffffffffffffffc97c51eb8800000000000002fa37b9179800000000000000ef9d0a07f <|
  consChunk 288 0x800000000000000247100d81800000000000002461baef3f7fffffffffffffd56f48ba5e <|
  consChunk 288 0x7fffffffffffffe5ba171e14800000000000000c5ad105177fffffffffffffd6df2e81ad <|
  consChunk 288 0x80000003e80d27d65107ccce80000004be4dcaeffecebb9480000000000000006f680f74 <|
  consChunk 288 0x800000009cca396ef3f01499800000011f102ec2403ac12b800000025458bb238aebafc5 <|
  consChunk 288 0x80000000074b4a0c7558a81280000000414efcb76473ecad8000000067d4adaab145ad37 <|
  consChunk 288 0x800000000c4a86968a2f489880000000186f64eec537857b800000002d02c4e471290020 <|
  consChunk 288 0x80000000047416f63e11eb168000000007470829ef3b51b380000000035f6eb9cf041754 <|
  consChunk 288 0x80000000046c99e425eae45a80000000002ea2e157cf9bab800000000626879332e19426 <|
  consChunk 288 0x8000000002264a91c377e1938000000001f4b5e75ab2fc3c80000000012393f3664a1ddd <|
  consChunk 288 0x800000000039e9ca3772f7058000000002c2d97fcf8a6e1380000000005d42abf4b6bcaf <|
  consChunk 288 0x800000000000000101a4b0f580000000000d51ff2dd8dc318000000001495bb7aa27c714 <|
  0x80000000000a400e5c5c071b80000000000a3ef0f5082592800000000000000006a07013

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4492` pass. -/
theorem node4492_first : firstCheck 4492 node4492 = true := by
  cega

/-- The fields `13` to `24` of the node `4492` pass. -/
theorem node4492_second : fieldsCheck 13 12 4492 node4492 = true := by
  cega

/-- The stored value of the node `4493`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4493 : ℕ :=
  consChunk 288 0x80000000000001cca2c2a57980000000000002cb8a776c307ffffffffffffc6368cf67d6 <|
  consChunk 288 0x8000000000000120701b9b817ffffffffffffeb0bf406e827ffffffffffffea30af88d0b <|
  consChunk 288 0x7fffffffffffff8a389903d2800000000000003850770b647fffffffffffff4f2d8afb5d <|
  consChunk 288 0x8000000000000037885bdb2e7fffffffffffff951ff288ca800000000000006c0d685cb1 <|
  consChunk 288 0x7fffffffffffffd23bf529fc7fffffffffffffd79a4ed6a6800000000000004d6a3ef010 <|
  consChunk 288 0x7ffffffffffffffd19454065800000000000002e62af6512800000000000000f3676cad0 <|
  consChunk 288 0x80000000000000030b7ec60780000000000000241783daa57fffffffffffffd65549a7b4 <|
  consChunk 288 0x7fffffffffffffe6b68fab8b800000000000000c8298419b7fffffffffffffd7d11fbb00 <|
  consChunk 288 0x80000003e33800c5a8aa240880000004b89c304dc00787578000000000000000ec712148 <|
  consChunk 288 0x800000009c1d6dccd2ebb92b800000011df3d871ef0207d58000000251c6073a753af8e5 <|
  consChunk 288 0x8000000007444b0f423dd8bd8000000041173abd57458bf9800000006766c1be5dd5fc71 <|
  consChunk 288 0x800000000c3ac8e50e31057e80000000184f5b4c9dede394800000002cd51fbbd93393ab <|
  consChunk 288 0x80000000046e988d25029d7f8000000007406d3d5b26bf2880000000035bd08a783b8e1a <|
  consChunk 288 0x80000000046923f3ac6f15e280000000002ea7616e0f3b5a8000000006239c9c6b204c13 <|
  consChunk 288 0x800000000222cc9f030c4f338000000001f3f5d158c3ab248000000001219bf512bf07a0 <|
  consChunk 288 0x8000000000390432782707268000000002befd95466ece4880000000005dde9a167fa11a <|
  consChunk 288 0x8000000000000001065f925580000000000d0618e5a8db7a8000000001472c617519b4b1 <|
  0x80000000000a3f64ea8d82e780000000000a3e3d029c78ee800000000000000006b204b2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4493` pass. -/
theorem node4493_first : firstCheck 4493 node4493 = true := by
  cega

/-- The fields `13` to `24` of the node `4493` pass. -/
theorem node4493_second : fieldsCheck 13 12 4493 node4493 = true := by
  cega

/-- The stored value of the node `4494`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4494 : ℕ :=
  consChunk 288 0x80000000000001bc9591199a80000000000002b8765ed0597ffffffffffffc7548ff7526 <|
  consChunk 288 0x800000000000011a2e0023c77ffffffffffffeb79e8510717ffffffffffffead42ec030c <|
  consChunk 288 0x7fffffffffffff8e984dfb388000000000000036632eab927fffffffffffff54fa8fa354 <|
  consChunk 288 0x8000000000000036708cc3fa7fffffffffffff96c5f1948e8000000000000069a93fcbfa <|
  consChunk 288 0x7fffffffffffffd45e1824f27fffffffffffffd8e4471f51800000000000004b4fd8caf5 <|
  consChunk 288 0x7ffffffffffffffd96058fb5800000000000002d223cafa6800000000000000f728aa224 <|
  consChunk 288 0x8000000000000003d00cd4e08000000000000023cdca81ae7fffffffffffffd73f77a873 <|
  consChunk 288 0x7fffffffffffffe7b674dce7800000000000000ca449abeb7fffffffffffffd8ca112359 <|
  consChunk 288 0x80000003de6b591c05b9393b80000004b2ed5becc91c0acf80000000000000016d902aae <|
  consChunk 288 0x800000009b72d24a136726e9800000011cdc4b198c71a4e9800000024f3ce6071f1ce27f <|
  consChunk 288 0x80000000073d67ff3ed0f67a8000000040e0833482ed9c408000000066fa3c3c52ab8d13 <|
  consChunk 288 0x800000000c2b3eafb59adb8980000000182fb7105f5ff572800000002ca810583058f64c <|
  consChunk 288 0x8000000004692bf116174f59800000000739ff37d82ee014800000000358451adff6c172 <|
  consChunk 288 0x800000000465b40a1f59ff8080000000002eaaa5e56ebb39800000000620d74451512eb6 <|
  consChunk 288 0x80000000021f5d108d9ff2808000000001f3398b25b6fdac80000000011f990695edf144 <|
  consChunk 288 0x800000000038148f1f63d8e68000000002bb278677b33bfd80000000005e768221486436 <|
  consChunk 288 0x80000000000000010b31904c80000000000cc4b1c402abc180000000014515c9801ef8fe <|
  0x80000000000a3e9eeffd24f680000000000a3d6c65c8cac2800000000000000006c3b93d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4494` pass. -/
theorem node4494_first : firstCheck 4494 node4494 = true := by
  cega

/-- The fields `13` to `24` of the node `4494` pass. -/
theorem node4494_second : fieldsCheck 13 12 4494 node4494 = true := by
  cega

/-- The stored value of the node `4495`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4495 : ℕ :=
  consChunk 288 0x80000000000001ac5ededcc180000000000002a51e390dea7ffffffffffffc87763329a2 <|
  consChunk 288 0x8000000000000113d6c0eaad7ffffffffffffebe8ddbe0287ffffffffffffeb78e1bae52 <|
  consChunk 288 0x7fffffffffffff92fe2d932a80000000000000347113ddfc7fffffffffffff5ad88d2932 <|
  consChunk 288 0x800000000000003552cac0707fffffffffffff987361d3b3800000000000006742d7e6dc <|
  consChunk 288 0x7fffffffffffffd68436dea27fffffffffffffda3110e97c80000000000000492b07e65c <|
  consChunk 288 0x7ffffffffffffffe0df5fa9a800000000000002be23afad4800000000000000fadf3b1d3 <|
  consChunk 288 0x8000000000000004947ec97e8000000000000023845093007fffffffffffffd82dd61416 <|
  consChunk 288 0x7fffffffffffffe8b996ffd7800000000000000cbfc2b76f7fffffffffffffd9ca2d6386 <|
  consChunk 288 0x80000003d9a6eb2dfb4c349680000004ad4103ace1cb57f28000000000000001f295ff8d <|
  consChunk 288 0x800000009aca4e24b3e19895800000011bc95dc3cb898d9f800000024cbd1ad954b26d22 <|
  consChunk 288 0x8000000007369f3c3dd919178000000040aac92d96329b6080000000668f0c6c739ddcd9 <|
  consChunk 288 0x800000000c1be421a7d1f6568000000018107128e981a1da800000002c7b8af146ca4782 <|
  consChunk 288 0x800000000463d12799ddd58c800000000733bcbb7369cb0a800000000354cbb077f940d8 <|
  consChunk 288 0x80000000046248c32ceee9a280000000002eac6b3f5b9a4680000000061e3488ae1823a4 <|
  consChunk 288 0x80000000021bfb65a9304ec98000000001f2810996967a6f80000000011d8ad9a230f90f <|
  consChunk 288 0x8000000000371b9b009c87858000000002b7570aca2fad8480000000005f0a2832e3007a <|
  consChunk 288 0x8000000000000001101b14e380000000000c8e0514ad812d800000000143181916dac7f1 <|
  0x80000000000a3dbc438969a780000000000a3c7ef51113d7800000000000000006d58dea

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4495` pass. -/
theorem node4495_first : firstCheck 4495 node4495 = true := by
  cega

/-- The fields `13` to `24` of the node `4495` pass. -/
theorem node4495_second : fieldsCheck 13 12 4495 node4495 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
