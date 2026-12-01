/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `40` to `47` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `40` to `47`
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

* `node0040` to `node0047`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0040_first`, `_second` to `node0047_first`, `_second`: the two tests of a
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

/-- The stored value of the node `40`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0040 : ℕ :=
  consChunk 288 0x80000000000000060617dffb800000000000000639c3b3917ffffffffffffffa4c7fe3fd <|
  consChunk 288 0x8000000000000005076b76867ffffffffffffffac98ef1677ffffffffffffffa76be3410 <|
  consChunk 288 0x7ffffffffffffffb76ca0bad800000000000000191da32e57ffffffffffffffb5819c018 <|
  consChunk 288 0x8000000000000002b4edd7157ffffffffffffffc7d8310f28000000000000004453e19b3 <|
  consChunk 288 0x7ffffffffffffffd46b3ab0480000000000000037448cc698000000000000003284112ff <|
  consChunk 288 0x7ffffffffffffffc69e1b3558000000000000000306fbca77ffffffffffffffd17e74a93 <|
  consChunk 288 0x800000000000000331d9fc7680000000000000024f58b2488000000000000001acd1bd56 <|
  consChunk 288 0x7fffffffffffffff5c0de8138000000000000002ddccc2d57fffffffffffffff3884d5c3 <|
  consChunk 288 0x800000000047776ddb04aad780000000003bf9c318caf5547ffffffffffffffd7e6ff35a <|
  consChunk 288 0x80000000003316b31fd2999a8000000000398567c0fecbb3800000000044532af10e6108 <|
  consChunk 288 0x800000000004a07f42a93f0b800000000028dc191c38c47580000000002fa04bbee2f471 <|
  consChunk 288 0x8000000000175a39e3dc25f180000000002276f6953ee090800000000026d82580856c60 <|
  consChunk 288 0x800000000016a71bed0ee5c5800000000012fd9213102c2880000000000ddf44cdce8e0e <|
  consChunk 288 0x80000000000049f5eaa277bd80000000001000804e20bcac80000000000e3ca17b8cb810 <|
  consChunk 288 0x80000000000a922164bf463c80000000000555fdc7d1daea800000000018846d68392ab1 <|
  consChunk 288 0x80000000000fc4530cfb33a7800000000001a6c42412ad3080000000001362280ae7cd84 <|
  consChunk 288 0x8000000000000000021dd8ab80000000000c2553bfc7ec778000000000014fa7cadda101 <|
  0x80000000000011685e71596a80000000000011a16184dc708000000000000000005f2f84

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `40` pass. -/
theorem node0040_first : firstCheck 40 node0040 = true := by
  cega

/-- The fields `13` to `24` of the node `40` pass. -/
theorem node0040_second : fieldsCheck 13 12 40 node0040 = true := by
  cega

/-- The stored value of the node `41`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0041 : ℕ :=
  consChunk 288 0x80000000000000064e9e95eb800000000000000685cda3f37ffffffffffffffa0656049c <|
  consChunk 288 0x80000000000000053fb480f57ffffffffffffffa8d74b00d7ffffffffffffffa355cc66b <|
  consChunk 288 0x7ffffffffffffffb48243d528000000000000001a26c4f877ffffffffffffffb25d6e462 <|
  consChunk 288 0x8000000000000002cd8bf6c57ffffffffffffffc5da46ad980000000000000046ece3ac1 <|
  consChunk 288 0x7ffffffffffffffd32ba90b4800000000000000398c4cf92800000000000000341b4d3bf <|
  consChunk 288 0x7ffffffffffffffc4f6d7d3680000000000000002c9b7b1f7ffffffffffffffcff8f65cd <|
  consChunk 288 0x80000000000000034821daae80000000000000025a3395fe8000000000000001bb0f8ec5 <|
  consChunk 288 0x7fffffffffffffff5e98ad9e8000000000000002ecb5bdc27fffffffffffffff3a029e9b <|
  consChunk 288 0x80000000004ad839c3e1c39c80000000003edaaffb78c8b37ffffffffffffffd741e6c88 <|
  consChunk 288 0x8000000000353ac3e41c3d3280000000003c0ec3525db907800000000047762f9e686810 <|
  consChunk 288 0x800000000004c92295bc37f880000000002a56aba6d3d2bf8000000000317f0d9c059d04 <|
  consChunk 288 0x800000000017e5659bab8beb8000000000236ee39bf5fb23800000000028190b1268b2a2 <|
  consChunk 288 0x8000000000177166b7e9017c8000000000134b6a572c8a1580000000000e323abe55baf1 <|
  consChunk 288 0x8000000000004e1175b1820f800000000010495002d2c9b080000000000e65cc14730c26 <|
  consChunk 288 0x80000000000a86e04f26a7058000000000057030b5a8637b800000000018c866b1bd1656 <|
  consChunk 288 0x80000000000fb0f146fb45b8800000000001a5e077c5a8a68000000000138685a2debf2d <|
  consChunk 288 0x80000000000000000237e27180000000000c0081aae2db74800000000001525afebe7dac <|
  0x80000000000011e34f4112e1800000000000121db4c6a2a4800000000000000000618b77

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `41` pass. -/
theorem node0041_first : firstCheck 41 node0041 = true := by
  cega

/-- The fields `13` to `24` of the node `41` pass. -/
theorem node0041_second : fieldsCheck 13 12 41 node0041 = true := by
  cega

/-- The stored value of the node `42`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0042 : ℕ :=
  consChunk 288 0x8000000000000006984500b78000000000000006d321a0bc7ffffffffffffff9beefc8bd <|
  consChunk 288 0x8000000000000005787392cb7ffffffffffffffa50adbb757ffffffffffffff9f317412a <|
  consChunk 288 0x7ffffffffffffffb198714fa8000000000000001b3067cb17ffffffffffffffaf35a72fa <|
  consChunk 288 0x8000000000000002e5d12eee7ffffffffffffffc3e3f8d08800000000000000498164b5f <|
  consChunk 288 0x7ffffffffffffffd1f9d0c868000000000000003bd6d9bf980000000000000035a656dd0 <|
  consChunk 288 0x7ffffffffffffffc3607fac380000000000000002825335f7ffffffffffffffce7c639be <|
  consChunk 288 0x80000000000000035d602254800000000000000263bdfe8d8000000000000001c903e5df <|
  consChunk 288 0x7fffffffffffffff6202b49c8000000000000002fa30a1ed7fffffffffffffff3c738f24 <|
  consChunk 288 0x80000000004e464bf2ad6d03800000000041c7f9dcd5a8277ffffffffffffffd6b4b933b <|
  consChunk 288 0x800000000037609bbfa930b480000000003e9d92e7c57cfb80000000004aa327005a67e5 <|
  consChunk 288 0x800000000004f10b84c65b9580000000002bccb7836fbfc08000000000335c2c1f2abd10 <|
  consChunk 288 0x8000000000186785f47cc06a8000000000245cbc829508368000000000295210f4df10ca <|
  consChunk 288 0x80000000001839411e719d118000000000138f9a8b0e23a980000000000e7fdfaaee10f9 <|
  consChunk 288 0x800000000000535b950b766c8000000000108a5028b44ff480000000000e86f548323702 <|
  consChunk 288 0x80000000000a74a87c8def6080000000000587f779a8a2de800000000018fe0f71979299 <|
  consChunk 288 0x80000000000f91999574ae8c800000000001a5b55530698b8000000000139e86aa94d057 <|
  consChunk 288 0x80000000000000000252717b80000000000bd21a1510e34f8000000000015628552e85aa <|
  0x8000000000001257cfd0f9e080000000000012939700cf6380000000000000000063e720

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `42` pass. -/
theorem node0042_first : firstCheck 42 node0042 = true := by
  cega

/-- The fields `13` to `24` of the node `42` pass. -/
theorem node0042_second : fieldsCheck 13 12 42 node0042 = true := by
  cega

/-- The stored value of the node `43`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0043 : ℕ :=
  consChunk 288 0x8000000000000006e2f58e32800000000000000721aaa11c7ffffffffffffff976608370 <|
  consChunk 288 0x8000000000000005b19338997ffffffffffffffa134ec5887ffffffffffffff9b00248ca <|
  consChunk 288 0x7ffffffffffffffaeb0957f78000000000000001c3a0fc887ffffffffffffffac0b9bccb <|
  consChunk 288 0x8000000000000002fdae52e87ffffffffffffffc1f6977338000000000000004c0ff1e4e <|
  consChunk 288 0x7ffffffffffffffd0d6ec2cc8000000000000003e239a9ba8000000000000003723da185 <|
  consChunk 288 0x7ffffffffffffffc1dc760da8000000000000000230528497ffffffffffffffcd09b3aff <|
  consChunk 288 0x8000000000000003718261c880000000000000026be4d4e08000000000000001d6a732ff <|
  consChunk 288 0x7fffffffffffffff6652db9a8000000000000003062a42f47fffffffffffffff3fe14c05 <|
  consChunk 288 0x800000000051c029912fc1f5800000000044c05bb12f9eff7ffffffffffffffd64087d4d <|
  consChunk 288 0x80000000003987231d9475e6800000000041309b9084f8f580000000004dd898d32334da <|
  consChunk 288 0x80000000000518233357228e80000000002d3d6d3746483e80000000003536a7cb890d29 <|
  consChunk 288 0x800000000018e062c1217bb080000000002540008dd3277480000000002a82861b49bc46 <|
  consChunk 288 0x800000000018fe58007bbc71800000000013ca2b63a849d080000000000ec80db2c971b4 <|
  consChunk 288 0x8000000000005a1cd809051a800000000010c3538c6c0eef80000000000ea05018283c5b <|
  consChunk 288 0x80000000000a5c182a5982158000000000059d3ef12bf123800000000019257a230581c0 <|
  consChunk 288 0x80000000000f66bdfc80f028800000000001a6b1890b4ae8800000000013aa36f9063ac0 <|
  consChunk 288 0x8000000000000000026d83ff80000000000b9aae53187dec8000000000015b616cbf77d4 <|
  0x80000000000012c470023e628000000000001301980f327080000000000000000066427f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `43` pass. -/
theorem node0043_first : firstCheck 43 node0043 = true := by
  cega

/-- The fields `13` to `24` of the node `43` pass. -/
theorem node0043_second : fieldsCheck 13 12 43 node0043 = true := by
  cega

/-- The stored value of the node `44`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0044 : ℕ :=
  consChunk 288 0x80000000000000072ea43bcb8000000000000007715d8b2c7ffffffffffffff92cb1fa8f <|
  consChunk 288 0x8000000000000005eb04da5a7ffffffffffffff9d565065a7ffffffffffffff96c2a33dd <|
  consChunk 288 0x7ffffffffffffffabcbc5e438000000000000001d43625637ffffffffffffffa8e04292e <|
  consChunk 288 0x80000000000000031516a2707ffffffffffffffc0133560e8000000000000004e976444b <|
  consChunk 288 0x7ffffffffffffffcfc404a568000000000000004071f43038000000000000003892b90df <|
  consChunk 288 0x7ffffffffffffffc06bf7bce80000000000000001d35961e7ffffffffffffffcba1caafd <|
  consChunk 288 0x800000000000000384778f97800000000000000272979fec8000000000000001e3f1b847 <|
  consChunk 288 0x7fffffffffffffff6b8e6ff98000000000000003109135547fffffffffffffff44538a57 <|
  consChunk 288 0x800000000055456cac5778eb800000000047c387d9fe1cd47ffffffffffffffd5e6481ef <|
  consChunk 288 0x80000000003bade54cf9f63b800000000043c769cacff02c800000000051160efead10ac <|
  consChunk 288 0x8000000000053e5e6567706e80000000002ea862d0346f438000000000370e0a040ec1b7 <|
  consChunk 288 0x8000000000194fe574bdef1d800000000026186a8a6fa4af80000000002baa0b91aad7ca <|
  consChunk 288 0x800000000019c05b3c94e2e9800000000013fb39413ec28780000000000f0aaf9c87ed2c <|
  consChunk 288 0x8000000000006293ae9f0304800000000010f43acb32b78a80000000000eb21963ca53ea <|
  consChunk 288 0x80000000000a3dcd5c136346800000000005aff6a1bc70708000000000193ecd251e8496 <|
  consChunk 288 0x80000000000f30df9c608cb9800000000001a93a7463c37f800000000013a9b44bb5c395 <|
  consChunk 288 0x80000000000000000289183280000000000b5adb466af6ee80000000000162523e8073ac <|
  0x800000000000132973e611128000000000001367fbfe1680800000000000000000689d94

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `44` pass. -/
theorem node0044_first : firstCheck 44 node0044 = true := by
  cega

/-- The fields `13` to `24` of the node `44` pass. -/
theorem node0044_second : fieldsCheck 13 12 44 node0044 = true := by
  cega

/-- The stored value of the node `45`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0045 : ℕ :=
  consChunk 288 0x80000000000000077b502ef18000000000000007c23af07c7ffffffffffffff8e1e2afe3 <|
  consChunk 288 0x800000000000000624c1a5d37ffffffffffffff996f526867ffffffffffffff92791bf28 <|
  consChunk 288 0x7ffffffffffffffa8eab79a48000000000000001e4c2a03b7ffffffffffffffa5b427d8a <|
  consChunk 288 0x80000000000000032bfffdaf7ffffffffffffffbe3aa29da8000000000000005116e8459 <|
  consChunk 288 0x7ffffffffffffffcec1ee82080000000000000042c145ad680000000000000039f210721 <|
  consChunk 288 0x7ffffffffffffffbf10191bb800000000000000016b2f5367ffffffffffffffca4579e7d <|
  consChunk 288 0x8000000000000003963000e2800000000000000277c8bb0c8000000000000001f0db5a17 <|
  consChunk 288 0x7fffffffffffffff71b8f1a780000000000000031955cd257fffffffffffffff49cfce0c <|
  consChunk 288 0x800000000058d6ee1ef42d5880000000004ad25056dd82e67ffffffffffffffd5a6d3823 <|
  consChunk 288 0x80000000003dd51b5bc49f5f80000000004662660e17fe198000000000545c37ed4dc0c0 <|
  consChunk 288 0x80000000000563bc91713c6c8000000000300d8faeb2d952800000000038e267c166f870 <|
  consChunk 288 0x800000000019b60afb56e9e9800000000026e5e1fe6b2c6780000000002cc889bb2cb659 <|
  consChunk 288 0x80000000001a7efd7701464980000000001422e3fd322d9c80000000000f47ba1f471047 <|
  consChunk 288 0x8000000000006cedcde0106d8000000000111cf08f0610e480000000000ebc88a7c34c21 <|
  consChunk 288 0x80000000000a1a56a99ea9ea800000000005c010b680f9e48000000000194a35fb6a4128 <|
  consChunk 288 0x80000000000ef086a9f611db800000000001ada4c065f46a8000000000139d28d5cef62a <|
  consChunk 288 0x800000000000000002a52c4a80000000000b13423a34ab248000000000016b3d5a2f6723 <|
  0x8000000000001388ad4eea4a80000000000013c8949b86738000000000000000006af860

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `45` pass. -/
theorem node0045_first : firstCheck 45 node0045 = true := by
  cega

/-- The fields `13` to `24` of the node `45` pass. -/
theorem node0045_second : fieldsCheck 13 12 45 node0045 = true := by
  cega

/-- The stored value of the node `46`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0046 : ℕ :=
  consChunk 288 0x8000000000000007c902d68d8000000000000008144e387d7ffffffffffffff895e6a4d1 <|
  consChunk 288 0x80000000000000065ec9be1a7ffffffffffffff957fc108e7ffffffffffffff8e232e260 <|
  consChunk 288 0x7ffffffffffffffa60dcb1df8000000000000001f54522f87ffffffffffffffa28779e8a <|
  consChunk 288 0x800000000000000342628bf17ffffffffffffffbc6d7518b800000000000000538df30b8 <|
  consChunk 288 0x7ffffffffffffffcdd14f1948000000000000004510e794b8000000000000003b41300d4 <|
  consChunk 288 0x7ffffffffffffffbdc9cb2d380000000000000000f7bcf1f7ffffffffffffffc8f5837f2 <|
  consChunk 288 0x8000000000000003a69d373080000000000000027b6d18da8000000000000001fd5b8a28 <|
  consChunk 288 0x7fffffffffffffff78d40f6480000000000000032069effa7fffffffffffffff50597c31 <|
  consChunk 288 0x80000000005c764519b66c8180000000004dee343d4c37977ffffffffffffffd582e9a13 <|
  consChunk 288 0x80000000003ffd5854e2a279800000000049027321ad4345800000000057ac6c2fe6a0f0 <|
  consChunk 288 0x8000000000058840597835f18000000000316d1043f0de6c80000000003ab41650ab37d6 <|
  consChunk 288 0x80000000001a12c5736ac7c0800000000027a84e5e2e9a0a80000000002dddf9a637e56e <|
  consChunk 288 0x80000000001b39f3b2da2bd58000000000144136a8aa80d680000000000f7f1ec7b244e4 <|
  consChunk 288 0x8000000000007942a2f4172d8000000000113d64584d6e7380000000000ebfbd0b764a07 <|
  consChunk 288 0x800000000009f226f7a6c440800000000005cd81b48071af80000000001947db705ca716 <|
  consChunk 288 0x80000000000ea63c123ba108800000000001b42f97d2480980000000001384c5cada1f16 <|
  consChunk 288 0x800000000000000002c1be7d80000000000ac483b1e6afee800000000001765978794be1 <|
  0x80000000000013e5084106b680000000000014264de7af068000000000000000006d52e3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `46` pass. -/
theorem node0046_first : firstCheck 46 node0046 = true := by
  cega

/-- The fields `13` to `24` of the node `46` pass. -/
theorem node0046_second : fieldsCheck 13 12 46 node0046 = true := by
  cega

/-- The stored value of the node `47`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0047 : ℕ :=
  consChunk 288 0x800000000000000817cc9d0f800000000000000867aa3bef7ffffffffffffff848aa97d2 <|
  consChunk 288 0x80000000000000069921c2507ffffffffffffff918719a397ffffffffffffff89c01ba28 <|
  consChunk 288 0x7ffffffffffffffa3352c0ee800000000000000205bdade67ffffffffffffff9f5a2b795 <|
  consChunk 288 0x80000000000000035837e1317ffffffffffffffbaac1e86180000000000000055fc26d75 <|
  consChunk 288 0x7ffffffffffffffccf2ac7eb80000000000000047602c4378000000000000003c7f884cc <|
  consChunk 288 0x7ffffffffffffffbc99e69f68000000000000000079029677ffffffffffffffc7b2a09e8 <|
  consChunk 288 0x8000000000000003b5b190f880000000000000027d7b9b6a80000000000000020969550c <|
  consChunk 288 0x7fffffffffffffff80dfdf1d800000000000000325c0c4897fffffffffffffff57f240f8 <|
  consChunk 288 0x80000000006024f52ea08a0080000000005118a2bf8ce6dd7ffffffffffffffd57b344a8 <|
  consChunk 288 0x800000000042270d3ea5994680000000004ba85740cf1cc580000000005b07eaf03dced7 <|
  consChunk 288 0x800000000005abe605b84ee8800000000032c6d693ff226180000000003c8341a2486198 <|
  consChunk 288 0x80000000001a65de963e2dd18000000000285f65c63bb28680000000002eea22c5b3bf50 <|
  consChunk 288 0x80000000001bf0f4f8d21d42800000000014561430bb730f80000000000fb0bf5929fbba <|
  consChunk 288 0x80000000000087924be97f8f8000000000115585f145c2a180000000000ebbb0aff53f7a <|
  consChunk 288 0x800000000009c591c35109c7800000000005d8401e2befdd80000000001937d4b4385d8e <|
  consChunk 288 0x80000000000e5286edf7dfbb800000000001bd04af313d0b80000000001360bfd4c636f1 <|
  consChunk 288 0x800000000000000002decd0280000000000a6f3db84136a480000000000183d15ae46261 <|
  0x8000000000001441e663cd2a80000000000014848986170a8000000000000000006fad1e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `47` pass. -/
theorem node0047_first : firstCheck 47 node0047 = true := by
  cega

/-- The fields `13` to `24` of the node `47` pass. -/
theorem node0047_second : fieldsCheck 13 12 47 node0047 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
