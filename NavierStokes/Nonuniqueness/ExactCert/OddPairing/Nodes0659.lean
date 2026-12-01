/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0647
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5272` to `5279` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5272` to `5279`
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

* `node5272` to `node5279`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5272_first`, `_second` to `node5279_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5272`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5272 : ℕ :=
  consChunk 288 0x800000000000000c8d7f68568000000000000038797540097fffffffffffff99f8c0c41a <|
  consChunk 288 0x8000000000000008d10057097ffffffffffffff2d8e0f34f7fffffffffffffef90b7d0e9 <|
  consChunk 288 0x7ffffffffffffffafcc3c8518000000000000005dc866a9b7ffffffffffffff8d156c32f <|
  consChunk 288 0x800000000000000299ae48377ffffffffffffffd7744861e80000000000000053f967bdb <|
  consChunk 288 0x7ffffffffffffffdfd207c667ffffffffffffffe08d0012d80000000000000028ba4a874 <|
  consChunk 288 0x7fffffffffffffff62df4cc58000000000000002596f5baa800000000000000001c92f7a <|
  consChunk 288 0x7fffffffffffffffa91b9b9080000000000000016213bd9c7ffffffffffffffed9328c66 <|
  consChunk 288 0x7ffffffffffffffeff9146b17fffffffffffffffb4277c547ffffffffffffffe839bd1a3 <|
  consChunk 288 0x80000000000bdd33a8ebe0da800000000190c73227ed42257ffffffffffffffff101e788 <|
  consChunk 288 0x8000000000000768c627dce780000000000073b920cf008c8000000000003b8c818240cc <|
  consChunk 288 0x8000000000001bbcddf8ea6b800000000000055dfa42a8578000000000001b91162c5114 <|
  consChunk 288 0x80000000000003ae3ac8b3d580000000000000c0b0e4513b8000000000000ceb123be612 <|
  consChunk 288 0x800000000000005bf070d14b800000000000004ffc21bec4800000000000001ae2768c12 <|
  consChunk 288 0x800000000000003c4ed69ef68000000000000002d944099180000000000000fc80cbe0fa <|
  consChunk 288 0x8000000000000034c6d3c70d8000000000000075add0b16f800000000000000a3e31d022 <|
  consChunk 288 0x800000000000000a3d32c50280000000000000201af1366f8000000000000010655a4d89 <|
  consChunk 288 0x8000000000000006a0693b2b8000000000000004c8e35f84800000000000003e290c6f06 <|
  0x800000000000c11a0b8ff6b0800000000000543fb03226e080000000000000004111bccb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5272` pass. -/
theorem node5272_first : firstCheck 5272 node5272 = true := by
  cega

/-- The fields `13` to `24` of the node `5272` pass. -/
theorem node5272_second : fieldsCheck 13 12 5272 node5272 = true := by
  cega

/-- The stored value of the node `5273`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5273 : ℕ :=
  consChunk 288 0x800000000000000c5ad4755e80000000000000377a1a3a0a7fffffffffffff9b74f99899 <|
  consChunk 288 0x8000000000000008ab5c8aa97ffffffffffffff310301ffa7fffffffffffffefd862844b <|
  consChunk 288 0x7ffffffffffffffb11e976d08000000000000005c47d2eab7ffffffffffffff8efa65d37 <|
  consChunk 288 0x80000000000000028ed5dace7ffffffffffffffd81af97bf800000000000000529c7fa0b <|
  consChunk 288 0x7ffffffffffffffe055f50a77ffffffffffffffe11714cb380000000000000028138f5c1 <|
  consChunk 288 0x7fffffffffffffff651d876f80000000000000024f7ede1980000000000000000187d78b <|
  consChunk 288 0x7fffffffffffffffaac143d980000000000000015c6dbc887ffffffffffffffede4ffc63 <|
  consChunk 288 0x7fffffffffffffff03e2274d7fffffffffffffffb5b77d507ffffffffffffffe89e04888 <|
  consChunk 288 0x80000000000bc19f26433b3680000000018e1d016e30ee947ffffffffffffffff10c24ec <|
  consChunk 288 0x8000000000000755aecaaacd800000000000722b69e3397a8000000000003b5c3ea842f2 <|
  consChunk 288 0x8000000000001b9b4b613d62800000000000054162976ae88000000000001b1e7867b684 <|
  consChunk 288 0x800000000000039e70f5a47680000000000000bc827f17038000000000000cb8e323f9c3 <|
  consChunk 288 0x800000000000005a0faab592800000000000004dd3c16732800000000000001a2985364b <|
  consChunk 288 0x800000000000003acba980ee8000000000000002d4b597fa80000000000000f769c68acc <|
  consChunk 288 0x800000000000003380d1b4b38000000000000073dcb7b7fc8000000000000009f35e4a69 <|
  consChunk 288 0x800000000000000a26efbd22800000000000001f4e8537dd8000000000000010531daa78 <|
  consChunk 288 0x8000000000000006834ceba58000000000000004c1e18003800000000000003d13d8a33a <|
  0x800000000000c0be7230150e80000000000053e0142922ea800000000000000040c39f69

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5273` pass. -/
theorem node5273_first : firstCheck 5273 node5273 = true := by
  cega

/-- The fields `13` to `24` of the node `5273` pass. -/
theorem node5273_second : fieldsCheck 13 12 5273 node5273 = true := by
  cega

/-- The stored value of the node `5274`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5274 : ℕ :=
  consChunk 288 0x800000000000000c29b81b7f80000000000000368061f4847fffffffffffff9cea7ce6a9 <|
  consChunk 288 0x800000000000000886f254097ffffffffffffff345edb7d27ffffffffffffff01e18638a <|
  consChunk 288 0x7ffffffffffffffb263bce418000000000000005ad0bfc407ffffffffffffff90ceef60c <|
  consChunk 288 0x80000000000000028460a84e7ffffffffffffffd8b9a7fbe800000000000000514c23f72 <|
  consChunk 288 0x7ffffffffffffffe0d3de7de7ffffffffffffffe19eb9677800000000000000277422a81 <|
  consChunk 288 0x7fffffffffffffff6726853e800000000000000245dd6aba8000000000000000012e7c32 <|
  consChunk 288 0x7fffffffffffffffac75ab3580000000000000015709b7727ffffffffffffffee356cfc8 <|
  consChunk 288 0x7fffffffffffffff081436d67fffffffffffffffb7565b597ffffffffffffffe8ff1444b <|
  consChunk 288 0x80000000000ba63919b0160180000000018b7876c4ba2a6e7ffffffffffffffff103880c <|
  consChunk 288 0x800000000000074226cc62b4800000000000709ce79488918000000000003b2c47bb945d <|
  consChunk 288 0x8000000000001b7a4988be458000000000000523fcbe0aeb8000000000001aaa93b05c40 <|
  consChunk 288 0x800000000000038e329ae95f80000000000000b8114691a18000000000000c85bb1c5bbb <|
  consChunk 288 0x80000000000000583bd77a19800000000000004b8495b297800000000000001961a4639f <|
  consChunk 288 0x80000000000000393cbbd6348000000000000002d17909c280000000000000f21ff3cd07 <|
  consChunk 288 0x8000000000000032287619ae800000000000007216538aab80000000000000099ec69bac <|
  consChunk 288 0x800000000000000a15d30199800000000000001e7cdca69280000000000000103f310049 <|
  consChunk 288 0x800000000000000666bd06d48000000000000004bd73678d800000000000003bfd440d75 <|
  0x800000000000c0630177b400800000000000538103930df0800000000000000040761a2d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5274` pass. -/
theorem node5274_first : firstCheck 5274 node5274 = true := by
  cega

/-- The fields `13` to `24` of the node `5274` pass. -/
theorem node5274_second : fieldsCheck 13 12 5274 node5274 = true := by
  cega

/-- The stored value of the node `5275`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5275 : ℕ :=
  consChunk 288 0x800000000000000bf9a2ffe780000000000000358bad2a4d7fffffffffffff9e59e3e9ab <|
  consChunk 288 0x80000000000000086356a0027ffffffffffffff37a8c796c7ffffffffffffff06255d757 <|
  consChunk 288 0x7ffffffffffffffb3a138d128000000000000005961081b57ffffffffffffff9298f3eeb <|
  consChunk 288 0x80000000000000027a2734ee7ffffffffffffffd9544625880000000000000050037a1c1 <|
  consChunk 288 0x7ffffffffffffffe14ea336f7ffffffffffffffe223d7c3780000000000000026d8b2126 <|
  consChunk 288 0x7fffffffffffffff691c31aa80000000000000023c71558f800000000000000000d1e234 <|
  consChunk 288 0x7fffffffffffffffae26a40d800000000000000151c87ab77ffffffffffffffee845858c <|
  consChunk 288 0x7fffffffffffffff0c2f65507fffffffffffffffb8f1f8c07ffffffffffffffe95e02610 <|
  consChunk 288 0x80000000000b8b1433edc6ab800000000188d9353ed3a4797ffffffffffffffff0f73b9c <|
  consChunk 288 0x800000000000072e766a85098000000000006f114b8bba508000000000003afc26abca7b <|
  consChunk 288 0x8000000000001b5993a2725280000000000005067695682b8000000000001a3717e92cc5 <|
  consChunk 288 0x800000000000037de43d147d80000000000000b386939f8a8000000000000c528ebf26df <|
  consChunk 288 0x80000000000000567382f542800000000000004927ee93ad800000000000001894032c6b <|
  consChunk 288 0x8000000000000037ab77f03b8000000000000002cfdac89780000000000000eccb1cfa5d <|
  consChunk 288 0x8000000000000030ca919e92800000000000007059b279838000000000000009470cb11a <|
  consChunk 288 0x800000000000000a0816c743800000000000001daa73011480000000000000102b575847 <|
  consChunk 288 0x80000000000000064ab69c798000000000000004baa74cde800000000000003ae868fdee <|
  0x800000000000c007a8ce273e80000000000053226ef09f748000000000000000402936de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5275` pass. -/
theorem node5275_first : firstCheck 5275 node5275 = true := by
  cega

/-- The fields `13` to `24` of the node `5275` pass. -/
theorem node5275_second : fieldsCheck 13 12 5275 node5275 = true := by
  cega

/-- The stored value of the node `5276`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5276 : ℕ :=
  consChunk 288 0x800000000000000bca09f97480000000000000349b57e6997fffffffffffff9fc3cae47e <|
  consChunk 288 0x8000000000000008401b3e5e7ffffffffffffff3ae8279397ffffffffffffff0a59b46b6 <|
  consChunk 288 0x7ffffffffffffffb4dcbbf7d80000000000000057f6749157ffffffffffffff945e8da0f <|
  consChunk 288 0x800000000000000270012ab57ffffffffffffffd9eee08fe8000000000000004ebd7ef67 <|
  consChunk 288 0x7ffffffffffffffe1c9360ce7ffffffffffffffe2a659405800000000000000263dce2c0 <|
  consChunk 288 0x7fffffffffffffff6b217b1f8000000000000002332033f2800000000000000000872bf3 <|
  consChunk 288 0x7fffffffffffffffafc19ea280000000000000014c89de417ffffffffffffffeed1a9b74 <|
  consChunk 288 0x7fffffffffffffff103bf3f47fffffffffffffffba77c6657ffffffffffffffe9bbed92a <|
  consChunk 288 0x80000000000b70455da3eea58000000001863ed3df4930997ffffffffffffffff0f6ca59 <|
  consChunk 288 0x800000000000071afd8b82058000000000006d8ccebc6b928000000000003acb8732bd98 <|
  consChunk 288 0x8000000000001b38d9cb45f380000000000004e9963d281880000000000019c5f2edfcd2 <|
  consChunk 288 0x800000000000036df5073d4180000000000000af0fa3be488000000000000c2071214a36 <|
  consChunk 288 0x8000000000000054b4f9980d8000000000000046d8dcbb138000000000000017ca25a39b <|
  consChunk 288 0x800000000000003622d84fb98000000000000002cf4eb21b80000000000000e797103445 <|
  consChunk 288 0x800000000000002f7518fc79800000000000006ea596a7568000000000000008f2471701 <|
  consChunk 288 0x8000000000000009fae7559b800000000000001cdc9e229d800000000000001018e18fc4 <|
  consChunk 288 0x80000000000000062f36cddd8000000000000004b7ed90b58000000000000039d8fe350b <|
  0x800000000000bfac6544325b80000000000052c45120ae6c80000000000000003fdcf697

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5276` pass. -/
theorem node5276_first : firstCheck 5276 node5276 = true := by
  cega

/-- The fields `13` to `24` of the node `5276` pass. -/
theorem node5276_second : fieldsCheck 13 12 5276 node5276 = true := by
  cega

/-- The stored value of the node `5277`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5277 : ℕ :=
  consChunk 288 0x800000000000000b9a7afeec8000000000000033aed71b947fffffffffffffa128b58e69 <|
  consChunk 288 0x80000000000000081ce5c8007ffffffffffffff3e230df7b7ffffffffffffff0e85301e1 <|
  consChunk 288 0x7ffffffffffffffb61ae9fa3800000000000000568f2e2637ffffffffffffff9624bfccc <|
  consChunk 288 0x800000000000000265cdca177ffffffffffffffda8cc2c1d8000000000000004d7613e05 <|
  consChunk 288 0x7ffffffffffffffe245fe0567ffffffffffffffe3262e94a80000000000000025a0a44e1 <|
  consChunk 288 0x7fffffffffffffff6d52da19800000000000000229d4558d8000000000000000005f4e16 <|
  consChunk 288 0x7fffffffffffffffb137af1f8000000000000001473392667ffffffffffffffef1d4fd32 <|
  consChunk 288 0x7fffffffffffffff1440c5f37fffffffffffffffbbd8ca867ffffffffffffffea19c19b4 <|
  consChunk 288 0x80000000000b55df0c5f8e2a800000000183a8f20cc222737ffffffffffffffff10ec776 <|
  consChunk 288 0x800000000000070826f7b3128000000000006c134d745d328000000000003a9a562f6c8a <|
  consChunk 288 0x8000000000001b17d320aba680000000000004ce13e146ec8000000000001958eb2f17de <|
  consChunk 288 0x800000000000035ec884d66d80000000000000aad6bfe31f8000000000000bf05bf74c33 <|
  consChunk 288 0x8000000000000052fea7ea1c8000000000000044af9ec02c80000000000000170c89d218 <|
  consChunk 288 0x8000000000000034ad7199958000000000000002ceaee00a80000000000000e2ab1ac5de <|
  consChunk 288 0x800000000000002e34975276800000000000006cf8c5dea38000000000000008a5235593 <|
  consChunk 288 0x8000000000000009eb181468800000000000001c18a942ef8000000000000010087cf8f6 <|
  consChunk 288 0x8000000000000006143acd618000000000000004b3808e3c8000000000000038d2aa69f7 <|
  0x800000000000bf514557a7ad8000000000005266b3e2db3f80000000000000003f914f18

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5277` pass. -/
theorem node5277_first : firstCheck 5277 node5277 = true := by
  cega

/-- The fields `13` to `24` of the node `5277` pass. -/
theorem node5277_second : fieldsCheck 13 12 5277 node5277 = true := by
  cega

/-- The stored value of the node `5278`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5278 : ℕ :=
  consChunk 288 0x800000000000000b6ab455838000000000000032c5d09ffb7fffffffffffffa288f900e8 <|
  consChunk 288 0x8000000000000007f981fe117ffffffffffffff415d06e807ffffffffffffff12abc38f3 <|
  consChunk 288 0x7ffffffffffffffb75e64f8f800000000000000552a1aedb7ffffffffffffff97ee70fda <|
  consChunk 288 0x80000000000000025b7a9eef7ffffffffffffffdb2fc80e88000000000000004c2ad7308 <|
  consChunk 288 0x7ffffffffffffffe2c656ca17ffffffffffffffe3a355dc380000000000000024ff94778 <|
  consChunk 288 0x7fffffffffffffff6fc053c880000000000000022081283180000000000000000063793a <|
  consChunk 288 0x7fffffffffffffffb280bda1800000000000000141b6959a7ffffffffffffffef67459bb <|
  consChunk 288 0x7fffffffffffffff1842014a7fffffffffffffffbd0cd5337ffffffffffffffea7807613 <|
  consChunk 288 0x80000000000b3bed300b76b4800000000181174a0a6950147ffffffffffffffff146252d <|
  consChunk 288 0x80000000000006f65a088bf88000000000006aa77acb91ef8000000000003a68cfc2ce12 <|
  consChunk 288 0x8000000000001af64e7b718c80000000000004b4791fe80780000000000018f1467dd92b <|
  consChunk 288 0x8000000000000350a51beb0e80000000000000a6ff667c988000000000000bc300d0faf1 <|
  consChunk 288 0x80000000000000514f5beaba8000000000000042bf0e21b7800000000000001662376a0f <|
  consChunk 288 0x80000000000000335399d8c88000000000000002ccf2f3ce80000000000000de239fb85f <|
  consChunk 288 0x800000000000002d126a81ab800000000000006b5239f18f8000000000000008631557e0 <|
  consChunk 288 0x8000000000000009d631bcb5800000000000001b62d4a204800000000000000ffa6e3e4c <|
  consChunk 288 0x8000000000000005f9bfde0d8000000000000004ac09021a8000000000000037d83643c9 <|
  0x800000000000bef66065654f8000000000005209ab9e7dce80000000000000003f462e2a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5278` pass. -/
theorem node5278_first : firstCheck 5278 node5278 = true := by
  cega

/-- The fields `13` to `24` of the node `5278` pass. -/
theorem node5278_second : fieldsCheck 13 12 5278 node5278 = true := by
  cega

/-- The stored value of the node `5279`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5279 : ℕ :=
  consChunk 288 0x800000000000000b3ab1164f8000000000000031e0287af37fffffffffffffa3e4afd348 <|
  consChunk 288 0x8000000000000007d5ebbd2e7ffffffffffffff44966f2037ffffffffffffff16cdf74d9 <|
  consChunk 288 0x7ffffffffffffffb8a74a96380000000000000053c7111d77ffffffffffffff99bbdc695 <|
  consChunk 288 0x800000000000000251070e7f7ffffffffffffffdbd7fdcb68000000000000004adb9a767 <|
  consChunk 288 0x7ffffffffffffffe34a4c2cd7ffffffffffffffe41ddda0e800000000000000245a835ee <|
  consChunk 288 0x7fffffffffffffff726a3d76800000000000000217259869800000000000000000933ad4 <|
  consChunk 288 0x7fffffffffffffffb39d33a580000000000000013c122aae7ffffffffffffffefaf94cdb <|
  consChunk 288 0x7fffffffffffffff1c404a3c7fffffffffffffffbe1434997ffffffffffffffead6cadce <|
  consChunk 288 0x80000000000b22728b02531480000000017e89bd6f747f7b7ffffffffffffffff19cc9de <|
  consChunk 288 0x80000000000006e5e6755c39800000000000694a4e66ab668000000000003a3770283f71 <|
  consChunk 288 0x8000000000001ad43d70a249800000000000049d071c56f5800000000000188f889ce28c <|
  consChunk 288 0x8000000000000343a7e9427c80000000000000a3a1f450758000000000000b98a7b5bcf8 <|
  consChunk 288 0x800000000000004fa66189e18000000000000041126e8dd78000000000000015d02d5698 <|
  consChunk 288 0x800000000000003219b469948000000000000002c9d505d780000000000000da0d84ce0e <|
  consChunk 288 0x800000000000002c13690dd88000000000000069b131183b80000000000000082e908216 <|
  consChunk 288 0x8000000000000009bb508fa6800000000000001abd51b1e9800000000000000feedca3d1 <|
  consChunk 288 0x8000000000000005dfc3531e8000000000000004a12442eb8000000000000036eaccab69 <|
  0x800000000000be9bd8b602e380000000000051ad4ffb790c80000000000000003efb7f19

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5279` pass. -/
theorem node5279_first : firstCheck 5279 node5279 = true := by
  cega

/-- The fields `13` to `24` of the node `5279` pass. -/
theorem node5279_second : fieldsCheck 13 12 5279 node5279 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
