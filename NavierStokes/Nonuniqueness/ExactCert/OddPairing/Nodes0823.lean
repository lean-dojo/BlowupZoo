/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0811
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6584` to `6591` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6584` to `6591`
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

* `node6584` to `node6591`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6584_first`, `_second` to `node6591_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6584`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6584 : ℕ :=
  consChunk 288 0x7ffffffffffffff0a4e44bbd7fffffffffffffe321c77818800000000000000594aaf8fd <|
  consChunk 288 0x7ffffffffffffff7a062f39e8000000000000008db3948cd800000000000000d05e752e1 <|
  consChunk 288 0x800000000000000507ee6b917ffffffffffffffd4619bbc58000000000000005311baf8b <|
  consChunk 288 0x7ffffffffffffffeb9c7376c800000000000000307f2e5c17ffffffffffffffcb2a2f81f <|
  consChunk 288 0x80000000000000020ebce832800000000000000170bb99487ffffffffffffffe322a169f <|
  consChunk 288 0x80000000000000008e160a747ffffffffffffffe855665407fffffffffffffffc2ca8a8e <|
  consChunk 288 0x80000000000000004ce9c5b27ffffffffffffffecac11a8380000000000000010d9379b3 <|
  consChunk 288 0x8000000000000000e48581b1800000000000000026df5b4e80000000000000010bb435f5 <|
  consChunk 288 0x800000000034e34d870c52ce80000000000395725d0c09417ffffffffffffffffa37690c <|
  consChunk 288 0x800000000004d2b72b01280180000000000a13a5491b2c0880000000000dab750e088c94 <|
  consChunk 288 0x800000000000707472b08c20800000000001ae02cd3b9e64800000000004125a899766d6 <|
  consChunk 288 0x8000000000008662cf6a8cf6800000000000ade417cb272d80000000000178d133ac53d9 <|
  consChunk 288 0x8000000000002002166418518000000000003565a5b66eef800000000000194c8e0fd02a <|
  consChunk 288 0x80000000000022cb58e4a7f480000000000000e12c6d99b98000000000003d38a4c04657 <|
  consChunk 288 0x800000000000151c89a1a694800000000000111cba06f55b80000000000005581be3ffda <|
  consChunk 288 0x8000000000000062af613b3780000000000011892f695c288000000000000140c1111cd9 <|
  consChunk 288 0x8000000000000000547957ab80000000000000061d3da0f48000000000000bbe3c88094b <|
  0x8000000000007d4fd36d15fc8000000000001c02b17fa8f2800000000000000029eeea93

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6584` pass. -/
theorem node6584_first : firstCheck 6584 node6584 = true := by
  cega

/-- The fields `13` to `24` of the node `6584` pass. -/
theorem node6584_second : fieldsCheck 13 12 6584 node6584 = true := by
  cega

/-- The stored value of the node `6585`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6585 : ℕ :=
  consChunk 288 0x7ffffffffffffff06e8dd4e17fffffffffffffe2baf2eee78000000000000005aa7ad3a4 <|
  consChunk 288 0x7ffffffffffffff7825417dd8000000000000008faa19302800000000000000d34745990 <|
  consChunk 288 0x80000000000000051a045afd7ffffffffffffffd3c09fb5a800000000000000543788c11 <|
  consChunk 288 0x7ffffffffffffffeb50e60dc800000000000000312e2ef087ffffffffffffffca6d6d8c0 <|
  consChunk 288 0x800000000000000216400d16800000000000000175d105ba7ffffffffffffffe2bcb2260 <|
  consChunk 288 0x8000000000000000900b50137ffffffffffffffe801235877fffffffffffffffc20a762f <|
  consChunk 288 0x80000000000000004df6bce17ffffffffffffffec64cfff4800000000000000111429611 <|
  consChunk 288 0x8000000000000000e7bd59708000000000000000275a7c2780000000000000010f640a27 <|
  consChunk 288 0x8000000000359caceaf86d4b800000000003a3e489048aaf7ffffffffffffffffa350e6e <|
  consChunk 288 0x800000000004e3cd0c0bc45c80000000000a373aaf4b51ee80000000000ddba278bc2b3b <|
  consChunk 288 0x800000000000720e3641657a800000000001b3fddbcfe31e80000000000420d276e9889f <|
  consChunk 288 0x800000000000884610cc7da9800000000000b0558689fa618000000000017e144d5d05bf <|
  consChunk 288 0x80000000000020712aebaccb8000000000003626fd3945e580000000000019aa12194a57 <|
  consChunk 288 0x80000000000023474de45ee880000000000000e3df29bcaa8000000000003e16abab7f1c <|
  consChunk 288 0x8000000000001569eed7625d8000000000001157e2ca7adc800000000000056c72f419d3 <|
  consChunk 288 0x8000000000000063c801b23a80000000000011c77af538b18000000000000144d3207ede <|
  consChunk 288 0x800000000000000055be854e8000000000000006346cc7248000000000000be7e6b3cc07 <|
  0x8000000000007dbf171bf5fd8000000000001c3487d0d88d800000000000000029f53b05

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6585` pass. -/
theorem node6585_first : firstCheck 6585 node6585 = true := by
  cega

/-- The fields `13` to `24` of the node `6585` pass. -/
theorem node6585_second : fieldsCheck 13 12 6585 node6585 = true := by
  cega

/-- The stored value of the node `6586`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6586 : ℕ :=
  consChunk 288 0x7ffffffffffffff037488a4a7fffffffffffffe252875ada8000000000000005c0d15691 <|
  consChunk 288 0x7ffffffffffffff763b0663680000000000000091aa3783a800000000000000d63d3e6ec <|
  consChunk 288 0x80000000000000052c7ebb407ffffffffffffffd31c7fc928000000000000005563b7e5f <|
  consChunk 288 0x7ffffffffffffffeb0337cf280000000000000031e142f597ffffffffffffffc9ac0dec0 <|
  consChunk 288 0x80000000000000021df1a34e80000000000000017af6520b7ffffffffffffffe253f9355 <|
  consChunk 288 0x80000000000000009216386b7ffffffffffffffe7ab15d1b7fffffffffffffffc151a2c1 <|
  consChunk 288 0x80000000000000004efef9227ffffffffffffffec1bb4f84800000000000000114fce300 <|
  consChunk 288 0x8000000000000000eb03b29b800000000000000027ceb87f8000000000000001132774cd <|
  consChunk 288 0x80000000003659430d466e58800000000003b2ba867a6e217ffffffffffffffffa39dfa6 <|
  consChunk 288 0x800000000004f550ad487b9780000000000a5b9838b45cf880000000000e0cd93cbd8326 <|
  consChunk 288 0x80000000000073b214b4977e800000000001ba2755e743f88000000000042fa88fa15757 <|
  consChunk 288 0x8000000000008a3984237457800000000000b2dd180ffe6e80000000000183801ee7fc20 <|
  consChunk 288 0x80000000000020e17d6cf49180000000000036f0430fdfad8000000000001a0b79a26b9a <|
  consChunk 288 0x80000000000023c6e1f025a080000000000000e654fdcff88000000000003efc7480b4dc <|
  consChunk 288 0x80000000000015ba49ee42888000000000001193b1458e2b80000000000005822cfbed7b <|
  consChunk 288 0x8000000000000064bb4a9c8680000000000012078d6a12278000000000000148ac8df0ad <|
  consChunk 288 0x800000000000000057088bbf800000000000000645d44be08000000000000c127a2412a5 <|
  0x8000000000007e2e9d0b28208000000000001c66a7b3cce7800000000000000029fba259

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6586` pass. -/
theorem node6586_first : firstCheck 6586 node6586 = true := by
  cega

/-- The fields `13` to `24` of the node `6586` pass. -/
theorem node6586_second : fieldsCheck 13 12 6586 node6586 = true := by
  cega

/-- The stored value of the node `6587`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6587 : ℕ :=
  consChunk 288 0x7fffffffffffffefff330b497fffffffffffffe1e8a1d5178000000000000005d7902494 <|
  consChunk 288 0x7ffffffffffffff744909f7d80000000000000093b24d142800000000000000d93ea5668 <|
  consChunk 288 0x80000000000000053f489def7ffffffffffffffd275b5d4a8000000000000005694e350f <|
  consChunk 288 0x7ffffffffffffffeab3ffa4d80000000000000032977a8387ffffffffffffffc8e73a18e <|
  consChunk 288 0x800000000000000225c6b9848000000000000001802c37dd7ffffffffffffffe1e945a07 <|
  consChunk 288 0x8000000000000000942e51ee7ffffffffffffffe7539cd6b7fffffffffffffffc09ae425 <|
  consChunk 288 0x8000000000000000500712627ffffffffffffffebd138c7c800000000000000118c2f1c7 <|
  consChunk 288 0x8000000000000000ee56b1ca80000000000000002840ac8f800000000000000116fa7236 <|
  consChunk 288 0x80000000003718a57b295836800000000003c1d7b055c5827ffffffffffffffffa421ac9 <|
  consChunk 288 0x8000000000050726594cc54180000000000a809337cdd4e180000000000e3ee1f126335a <|
  consChunk 288 0x800000000000755da2969358800000000001c071672793068000000000043ec4c9903422 <|
  consChunk 288 0x8000000000008c37ffe2b93f800000000000b5737fe6574e80000000000189088afec7df <|
  consChunk 288 0x800000000000215327cf2b6480000000000037bea94699878000000000001a6f6109968e <|
  consChunk 288 0x80000000000024490880f11a80000000000000e8b2f172938000000000003fe777013b35 <|
  consChunk 288 0x800000000000160c970cf70780000000000011d034c93daa8000000000000598b8079886 <|
  consChunk 288 0x80000000000000659f244acc8000000000001248e60e7ed1800000000000014c73678f26 <|
  consChunk 288 0x800000000000000058577e1b800000000000000654faef3e8000000000000c3dc5373551 <|
  0x8000000000007e9e5ea548f98000000000001c990ea2874e80000000000000002a0224f8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6587` pass. -/
theorem node6587_first : firstCheck 6587 node6587 = true := by
  cega

/-- The fields `13` to `24` of the node `6587` pass. -/
theorem node6587_second : fieldsCheck 13 12 6587 node6587 = true := by
  cega

/-- The stored value of the node `6588`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6588 : ℕ :=
  consChunk 288 0x7fffffffffffffefc6729ab47fffffffffffffe17d664ea68000000000000005ee92a9d7 <|
  consChunk 288 0x7ffffffffffffff72512d69e80000000000000095c05dad2800000000000000dc495f737 <|
  consChunk 288 0x80000000000000055248a04f7ffffffffffffffd1ccd645f80000000000000057c959fc8 <|
  consChunk 288 0x7ffffffffffffffea63f3f83800000000000000334fb281f7ffffffffffffffc8205a7f1 <|
  consChunk 288 0x80000000000000022db20a8e8000000000000001857392ca7ffffffffffffffe17d9226b <|
  consChunk 288 0x8000000000000000964966267ffffffffffffffe6fb2bb5b7fffffffffffffffbfdffbd5 <|
  consChunk 288 0x80000000000000005114959a7ffffffffffffffeb85ed08680000000000000011c957104 <|
  consChunk 288 0x8000000000000000f1b419dc800000000000000028b5e9ab80000000000000011ad8237e <|
  consChunk 288 0x800000000037da501f7dee7e800000000003d11acf8fb4d77ffffffffffffffffa4931b6 <|
  consChunk 288 0x800000000005192bfe806efb80000000000aa5f7247112ea80000000000e71786ccd9a78 <|
  consChunk 288 0x800000000000770dea512799800000000001c6cb0b09448e8000000000044e099c7d5661 <|
  consChunk 288 0x8000000000008e3b2c092256800000000000b80fc510a8248000000000018e9eb02336f9 <|
  consChunk 288 0x80000000000021c648e4a3c4800000000000388ebb47f2bc8000000000001ad414d39b03 <|
  consChunk 288 0x80000000000024cc77858ee180000000000000eb25be94e980000000000040d497c206ab <|
  consChunk 288 0x800000000000165f97c1c026800000000000120d7f9765ff80000000000005af5f259226 <|
  consChunk 288 0x80000000000000668dd1250c800000000000128ae66ea5aa800000000000015055695c24 <|
  consChunk 288 0x800000000000000059ab6fd6800000000000000665eacd298000000000000c698b461eac <|
  0x8000000000007f0e5c8ecdb68000000000001ccbbd75137980000000000000002a08c255

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6588` pass. -/
theorem node6588_first : firstCheck 6588 node6588 = true := by
  cega

/-- The fields `13` to `24` of the node `6588` pass. -/
theorem node6588_second : fieldsCheck 13 12 6588 node6588 = true := by
  cega

/-- The stored value of the node `6589`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6589 : ℕ :=
  consChunk 288 0x7fffffffffffffef8d2a8e7b7fffffffffffffe110f6ccb5800000000000000605b6452c <|
  consChunk 288 0x7ffffffffffffff70553a29780000000000000097d285fda800000000000000df5b6ca74 <|
  consChunk 288 0x80000000000000056566978e7ffffffffffffffd1226e38a80000000000000058ff7f598 <|
  consChunk 288 0x7ffffffffffffffea13c25e48000000000000003408d56597ffffffffffffffc758c6b32 <|
  consChunk 288 0x800000000000000235a6f0d380000000000000018acd3ced7ffffffffffffffe111ce111 <|
  consChunk 288 0x8000000000000000985db3c87ffffffffffffffe6a2303387fffffffffffffffbf1af217 <|
  consChunk 288 0x8000000000000000522cd3be7ffffffffffffffeb3a5c701800000000000000120750f4d <|
  consChunk 288 0x8000000000000000f519d07580000000000000002933c28680000000000000011ebbe4d7 <|
  consChunk 288 0x8000000000389dc3600942ca800000000003e0656524373e7ffffffffffffffffa4ac723 <|
  consChunk 288 0x8000000000052b40a8709b0e80000000000acb913a71684080000000000ea45adb79bd8f <|
  consChunk 288 0x80000000000078c0135817f2800000000001cd23c1ecac6a8000000000045d5a7d46e296 <|
  consChunk 288 0x800000000000903ce37cc87f800000000000baa934b552c98000000000019434277bcffb <|
  consChunk 288 0x800000000000223afe9da3a4800000000000395d1d54b4818000000000001b37eff18920 <|
  consChunk 288 0x800000000000254fef46fb7480000000000000edd80b609f80000000000041c0d51819d1 <|
  consChunk 288 0x80000000000016b2180f4a0f800000000000124ba3538c6880000000000005c5713a3e2d <|
  consChunk 288 0x8000000000000067a02a225480000000000012ccf4cb668780000000000001547e0adf89 <|
  consChunk 288 0x80000000000000005b0474c080000000000000067c43caac8000000000000c9591ee98f4 <|
  0x8000000000007f7ea03a269b8000000000001cfeb80e7ff080000000000000002a0f755d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6589` pass. -/
theorem node6589_first : firstCheck 6589 node6589 = true := by
  cega

/-- The fields `13` to `24` of the node `6589` pass. -/
theorem node6589_second : fieldsCheck 13 12 6589 node6589 = true := by
  cega

/-- The stored value of the node `6590`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6590 : ℕ :=
  consChunk 288 0x7fffffffffffffef53740b757fffffffffffffe0a36aee5280000000000000061ce22196 <|
  consChunk 288 0x7ffffffffffffff6e5678aa080000000000000099e76a6d1800000000000000e2735ff1d <|
  consChunk 288 0x800000000000000578910d457ffffffffffffffd076e2b078000000000000005a3628962 <|
  consChunk 288 0x7ffffffffffffffe9c3e8a1a80000000000000034c219e1e7ffffffffffffffc69178366 <|
  consChunk 288 0x80000000000000023d9c417880000000000000019039eb627ffffffffffffffe0a6a7c3a <|
  consChunk 288 0x80000000000000009a6417067ffffffffffffffe648f9a587fffffffffffffffbe47646d <|
  consChunk 288 0x80000000000000005353b9b07ffffffffffffffeaeeeb932800000000000000124625d80 <|
  consChunk 288 0x8000000000000000f8865cc7800000000000000029be20e8800000000000000122a25ad7 <|
  consChunk 288 0x80000000003962a1c1eeed76800000000003efa287f9323a7ffffffffffffffffa43a47b <|
  consChunk 288 0x8000000000053d4be1bf7dba80000000000af13bed9334f680000000000ed75898ddb87e <|
  consChunk 288 0x8000000000007a720660511c800000000001d36f3ec501008000000000046ca243b1b54c <|
  consChunk 288 0x800000000000923892e5cef5800000000000bd39520d795d80000000000199be3bc97811 <|
  consChunk 288 0x80000000000022b1605cd7ce8000000000003a274be8db028000000000001b99b99c675c <|
  consChunk 288 0x80000000000025d281a6311e80000000000000f0e95b09a380000000000042a9f2c28438 <|
  consChunk 288 0x800000000000170333110a57800000000000128aad8d679180000000000005da68a0d48d <|
  consChunk 288 0x8000000000000068e865c502800000000000130e9e46e83680000000000001590d377f5c <|
  consChunk 288 0x80000000000000005c62a10080000000000000069a980ed58000000000000cc1ae2189ef <|
  0x8000000000007fef400d73f98000000000001d320abc00b080000000000000002a162d0d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6590` pass. -/
theorem node6590_first : firstCheck 6590 node6590 = true := by
  cega

/-- The fields `13` to `24` of the node `6590` pass. -/
theorem node6590_second : fieldsCheck 13 12 6590 node6590 = true := by
  cega

/-- The stored value of the node `6591`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6591 : ℕ :=
  consChunk 288 0x7fffffffffffffef1957de837fffffffffffffe034c998538000000000000006340d0656 <|
  consChunk 288 0x7ffffffffffffff6c5561e858000000000000009bfe89c45800000000000000e590b86e7 <|
  consChunk 288 0x80000000000000058bc157ba7ffffffffffffffcfca582468000000000000005b6ce2469 <|
  consChunk 288 0x7ffffffffffffffe97497bb1800000000000000357b31c777ffffffffffffffc5cad0c4c <|
  consChunk 288 0x8000000000000002458e6eb1800000000000000195ba12897ffffffffffffffe03c64c8f <|
  consChunk 288 0x80000000000000009c59a6be7ffffffffffffffe5efa65c27fffffffffffffffbd637fc8 <|
  consChunk 288 0x8000000000000000548af22f7ffffffffffffffeaa3c191e8000000000000001285db741 <|
  consChunk 288 0x8000000000000000fbf944cf80000000000000002a56a66d8000000000000001268a3b96 <|
  consChunk 288 0x80000000003a28c699a4de94800000000003fecbd8afd16f7ffffffffffffffffa32728f <|
  consChunk 288 0x8000000000054f4360899a3380000000000b16e7b14a67d280000000000f0a5d92cab104 <|
  consChunk 288 0x8000000000007c22ea72f477800000000001d9a83ddc023b8000000000047bd8131e2cda <|
  consChunk 288 0x800000000000942c4716ad85800000000000bfbd558adcb98000000000019f3862a7c3a5 <|
  consChunk 288 0x80000000000023297ab9e3ec8000000000003aec304983678000000000001bf8edc53a31 <|
  consChunk 288 0x8000000000002653c919b39780000000000000f467782849800000000000438efe21d865 <|
  consChunk 288 0x800000000000175287eba4ce80000000000012caa53b3f9980000000000005ee0a72c72a <|
  consChunk 288 0x800000000000006a6e5ff63b800000000000134fb16888d4800000000000015e108b38c9 <|
  consChunk 288 0x80000000000000005dc609148000000000000006c2166f4c8000000000000cedce35b485 <|
  0x80000000000080604b1c6d6d8000000000001d65bd3b06a180000000000000002a1cdf69

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6591` pass. -/
theorem node6591_first : firstCheck 6591 node6591 = true := by
  cega

/-- The fields `13` to `24` of the node `6591` pass. -/
theorem node6591_second : fieldsCheck 13 12 6591 node6591 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
