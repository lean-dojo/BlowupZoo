/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0417
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3432` to `3439` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3432` to `3439`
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

* `node3432` to `node3439`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3432_first`, `_second` to `node3439_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3432`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3432 : ℕ :=
  consChunk 288 0x80000000000008b0f0b8f2c68000000000000df03f6195907ffffffffffff1702b9cb8cd <|
  consChunk 288 0x80000000000004233db232137ffffffffffffc550e9f5d0c7ffffffffffffbac00b92672 <|
  consChunk 288 0x7ffffffffffffe5fc95254ea800000000000010a8270be5a7ffffffffffffd124f6d3d25 <|
  consChunk 288 0x80000000000000bccb38a3f87ffffffffffffe7363204285800000000000016634c36a32 <|
  consChunk 288 0x7fffffffffffff7e38d6b2057fffffffffffff5c3ec276438000000000000111dd930f7b <|
  consChunk 288 0x7fffffffffffffd3a929b27180000000000000a9883d082d800000000000002ce55759fc <|
  consChunk 288 0x800000000000000e6715cd9a80000000000000b2629f38527fffffffffffff75a339d134 <|
  consChunk 288 0x7fffffffffffffc1e7ad77f37ffffffffffffff1fd3a7e657fffffffffffff7de9d46c6d <|
  consChunk 288 0x800000045779eeb9f74edc9a80000005081012d612463b40800000000000002d6347c483 <|
  consChunk 288 0x8000000086ef9dde4141281980000000ee412ea062ecbd2180000002493d495321aafaac <|
  consChunk 288 0x8000000006bf0af81ca48c2b8000000043a075bc960f6036800000006e6badd394a5676c <|
  consChunk 288 0x800000000d964dccc8d5679c8000000013ee70fb6111f65280000000243ede4caf532849 <|
  consChunk 288 0x80000000047a6b4a0c544d86800000000826f7a102605bf88000000003f920873b9fb371 <|
  consChunk 288 0x800000000343840b8a9f1fc6800000000012e6112ce0690980000000050b70b9082f454e <|
  consChunk 288 0x800000000291d02a30e9ac91800000000238185bf2817be58000000000b199f9b56edf37 <|
  consChunk 288 0x80000000000ffc211a73b3e28000000002ebfafc01f426b280000000003f35010f5a980f <|
  consChunk 288 0x800000000000000766751cb080000000000d970fa8c0383c8000000000c77efc2356cc55 <|
  0x80000000000c3777bf52ba7280000000000c4233a64916438000000000000000149499e0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3432` pass. -/
theorem node3432_first : firstCheck 3432 node3432 = true := by
  cega

/-- The fields `13` to `24` of the node `3432` pass. -/
theorem node3432_second : fieldsCheck 13 12 3432 node3432 = true := by
  cega

/-- The stored value of the node `3433`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3433 : ℕ :=
  consChunk 288 0x80000000000008b27dd802908000000000000de48d84e04d7ffffffffffff17b05d4621d <|
  consChunk 288 0x800000000000041fdf76a32a7ffffffffffffc55c8cf14467ffffffffffffba64685c64b <|
  consChunk 288 0x7ffffffffffffe5c8dcc8716800000000000010b195c157e7ffffffffffffd0ffe240c8f <|
  consChunk 288 0x80000000000000bd053727147ffffffffffffe75ae6e959c8000000000000164301e50bd <|
  consChunk 288 0x7fffffffffffff7bf8aea6397fffffffffffff5c2bfb91838000000000000114195451ae <|
  consChunk 288 0x7fffffffffffffd57cec542c80000000000000a86fda0cd2800000000000002c613339ca <|
  consChunk 288 0x800000000000000e390f4b4980000000000000b0c03827f67fffffffffffff7553e1a249 <|
  consChunk 288 0x7fffffffffffffc17a4542297ffffffffffffff3e35bd3c97fffffffffffff7bf9b43ce1 <|
  consChunk 288 0x800000045c8788914ca51770800000050cd126452d019bfb800000000000002ca8d7055e <|
  consChunk 288 0x8000000087c5349df1120e6c80000000f02676eacf300122800000024d689b68933debf2 <|
  consChunk 288 0x8000000006ce89e716cb07cf8000000044238fd536ab216e800000006ef05f415af212e9 <|
  consChunk 288 0x800000000d9f679b616deaf68000000014066e9d4dbff0168000000024932b3fa0df4989 <|
  consChunk 288 0x8000000004819414521c236880000000083c4161a235c6c98000000003ffc28e143839b5 <|
  consChunk 288 0x800000000347637e46a69b6f800000000012f9e7524e477f80000000051a9932c5a6fcee <|
  consChunk 288 0x800000000290b4154a07f3918000000002395c6d29f99e5b8000000000b185bb5f1a97d0 <|
  consChunk 288 0x80000000001027b3ee3e97f18000000002f62f21f4b68aa080000000003f6bc366f02401 <|
  consChunk 288 0x80000000000000074303116280000000000d5d60acd7a6718000000000ca800410164d1e <|
  0x80000000000c3af773021cdc80000000000c459876a7923e8000000000000000145fdb40

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3433` pass. -/
theorem node3433_first : firstCheck 3433 node3433 = true := by
  cega

/-- The fields `13` to `24` of the node `3433` pass. -/
theorem node3433_second : fieldsCheck 13 12 3433 node3433 = true := by
  cega

/-- The stored value of the node `3434`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3434 : ℕ :=
  consChunk 288 0x80000000000008b3f7f178768000000000000dd8f27b1b4c7ffffffffffff185dac908f2 <|
  consChunk 288 0x800000000000041c8204cb8c7ffffffffffffc5674b48d857ffffffffffffba09b0c9c72 <|
  consChunk 288 0x7ffffffffffffe594eb0b499800000000000010babac64217ffffffffffffd0dc534937c <|
  consChunk 288 0x80000000000000bd2fe067e37ffffffffffffe78014f942a8000000000000162421128fe <|
  consChunk 288 0x7fffffffffffff79aebe72407fffffffffffff5c19f5424980000000000001163fa8d9b6 <|
  consChunk 288 0x7fffffffffffffd73dc6741280000000000000a7682763c4800000000000002bd2f8c10f <|
  consChunk 288 0x800000000000000dfabf96d380000000000000af0d5f1d677fffffffffffff7508b12112 <|
  consChunk 288 0x7fffffffffffffc0f95f73b17ffffffffffffff5c1a1ecbf7fffffffffffff7a1b2e63c8 <|
  consChunk 288 0x800000046193df518f48b1e580000005118d899a8f6f42a6800000000000002bdc95a707 <|
  consChunk 288 0x80000000889ba4b4dbb6fc1580000000f20e0632302fd5c4800000025195aba054a5d1c4 <|
  consChunk 288 0x8000000006de14798122ae1a8000000044a686442ed559eb800000006f7481d2fdc773dc <|
  consChunk 288 0x800000000da832c5e10e060480000000141eccbd2f25c7f18000000024e82372818fe444 <|
  consChunk 288 0x800000000488bee972f8f8bd8000000008517e6a8e2e62d9800000000406426e754e6097 <|
  consChunk 288 0x80000000034b6c122e234ae68000000000130ce1ad729513800000000529f8b7ced1e8d0 <|
  consChunk 288 0x80000000028f5ec7f3d152a980000000023a9d8373ec576b8000000000b185548faf26e1 <|
  consChunk 288 0x8000000000105aad1ca61126800000000300547ac35f5e7b80000000003fa418a285c5f2 <|
  consChunk 288 0x80000000000000072042ec4380000000000d1db05d92faf48000000000cda2231897c00c <|
  0x80000000000c3e6eabb3acc580000000000c48f50a8755d98000000000000000142b89f1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3434` pass. -/
theorem node3434_first : firstCheck 3434 node3434 = true := by
  cega

/-- The fields `13` to `24` of the node `3434` pass. -/
theorem node3434_second : fieldsCheck 13 12 3434 node3434 = true := by
  cega

/-- The stored value of the node `3435`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3435 : ℕ :=
  consChunk 288 0x80000000000008b55e3d4d348000000000000dcd6cc375737ffffffffffff190ab836025 <|
  consChunk 288 0x80000000000004192505f51a7ffffffffffffc5713465d937ffffffffffffb9aff1d957a <|
  consChunk 288 0x7ffffffffffffe560d120847800000000000010c39230c427ffffffffffffd0ba4e81b4b <|
  consChunk 288 0x80000000000000bd4b5ba1517ffffffffffffe7a5b58888f80000000000001606a284e20 <|
  consChunk 288 0x7fffffffffffff775c354c877fffffffffffff5c08a27d45800000000000011850141e65 <|
  consChunk 288 0x7fffffffffffffd8eb71637280000000000000a670f06961800000000000002b3b17f81d <|
  consChunk 288 0x800000000000000dac59cf1c80000000000000ad4b1db5ac7fffffffffffff74c1a975cd <|
  consChunk 288 0x7fffffffffffffc065e644fd7ffffffffffffff7971d52407fffffffffffff784ee596a7 <|
  consChunk 288 0x80000004669e9eb6d1c586eb800000051644f0d3e0d84474800000000000002aff446c15 <|
  consChunk 288 0x800000008972e30523077a7e80000000f3f7c967153cde398000000255c446c24d4efb83 <|
  consChunk 288 0x8000000006eda92eea627a438000000045294b9079c916e2800000006ff80a5dbc8dd007 <|
  consChunk 288 0x800000000db0af3dbfaa7e2b8000000014378a57c70554c780000000253dc24a29722ad5 <|
  consChunk 288 0x80000000048febe05cfcce86800000000866a9a685815a5a80000000040c9eb2e50bd570 <|
  consChunk 288 0x80000000034f9dec22e106f08000000000131efecf92188b8000000005398ea2f0f15965 <|
  consChunk 288 0x80000000028dd20e30a6fca380000000023bdb9cc5c246968000000000b198cbe4189d63 <|
  consChunk 288 0x80000000001095436e19886880000000030a67738dea91f180000000003fde0c63a4ea5a <|
  consChunk 288 0x8000000000000006fe30db8f80000000000cd83dd86641838000000000d0e5bedc99a691 <|
  0x80000000000c41dd18af896080000000000c4c491094f93a800000000000000013f7a56d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3435` pass. -/
theorem node3435_first : firstCheck 3435 node3435 = true := by
  cega

/-- The fields `13` to `24` of the node `3435` pass. -/
theorem node3435_second : fieldsCheck 13 12 3435 node3435 = true := by
  cega

/-- The stored value of the node `3436`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3436 : ℕ :=
  consChunk 288 0x80000000000008b6afc080fe8000000000000dc1faaa01957ffffffffffff19b793a23cd <|
  consChunk 288 0x8000000000000415c7fe19757ffffffffffffc57a5a1b5d97ffffffffffffb9573b40f92 <|
  consChunk 288 0x7ffffffffffffe52ca1cb54d800000000000010cc178b0697ffffffffffffd099da57850 <|
  consChunk 288 0x80000000000000bd57c601fb7ffffffffffffe7cbc3360f9800000000000015ea7d38f2d <|
  consChunk 288 0x7fffffffffffff75024e5a427fffffffffffff5bf7f88bdf800000000000011a4a11f013 <|
  consChunk 288 0x7fffffffffffffda85b9df5b80000000000000a589f1938d800000000000002a9a070efb <|
  consChunk 288 0x800000000000000d4e15227080000000000000ab7a7491bb7fffffffffffff747ecce378 <|
  consChunk 288 0x7fffffffffffffbfc0cedb627ffffffffffffff962e2ff4f7fffffffffffff7695762516 <|
  consChunk 288 0x800000046ba77c3c33a7ae3f800000051af71a9109ead55c800000000000002a11ae6a54 <|
  consChunk 288 0x800000008a4ae5fa900539d680000000f5e3af5137b545ba8000000259f43e9fdba55047 <|
  consChunk 288 0x8000000006fd46a6285261598000000045abd351a66cc1e180000000707aef72cdb56046 <|
  consChunk 288 0x800000000db8dd6d44e59e52800000001450a6c8f3d2228980000000259403b014231fad <|
  consChunk 288 0x8000000004971b0f31d1163880000000087bbe2fc5f7d46d800000000412d60d08e0da78 <|
  consChunk 288 0x800000000353f93904774d5e800000000013304369ba75188000000005495a536f33a65c <|
  consChunk 288 0x80000000028c0fed1515d2d980000000023d16b5b4eb855d8000000000b1c01f6fc29cfe <|
  consChunk 288 0x800000000010d79f8e025b9e800000000314647882d4ddf780000000004019ae57c36baa <|
  consChunk 288 0x8000000000000006dcc9251a80000000000c8d54505628818000000000d44b3edb243443 <|
  0x80000000000c4542772b2bb280000000000c4f94456ba009800000000000000013c42d2d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3436` pass. -/
theorem node3436_first : firstCheck 3436 node3436 = true := by
  cega

/-- The fields `13` to `24` of the node `3436` pass. -/
theorem node3436_second : fieldsCheck 13 12 3436 node3436 = true := by
  cega

/-- The stored value of the node `3437`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3437 : ℕ :=
  consChunk 288 0x80000000000008b7eb79df3f8000000000000db69a7605857ffffffffffff1a645273e30 <|
  consChunk 288 0x80000000000004126a6d81727ffffffffffffc582ce646707ffffffffffffb8ff9cf2e5a <|
  consChunk 288 0x7ffffffffffffe4f86faddd1800000000000010d44676e1f7ffffffffffffd07afd38848 <|
  consChunk 288 0x80000000000000bd553e95097ffffffffffffe7f238c296c800000000000015cfa7e3649 <|
  consChunk 288 0x7fffffffffffff72a24293507fffffffffffff5be7eeac0a800000000000011c2d266b56 <|
  consChunk 288 0x7fffffffffffffdc0c76232d80000000000000a4b2e0b6438000000000000029f03ca8de <|
  consChunk 288 0x800000000000000ce031225880000000000000a99c6455457fffffffffffff74401e6b9b <|
  consChunk 288 0x7fffffffffffffbf0b1543cd7ffffffffffffffb241198867fffffffffffff74ef705016 <|
  consChunk 288 0x8000000470ae3eb0b23f1259800000051fa3d7a494b93483800000000000002914a49615 <|
  consChunk 288 0x800000008b23a750cd35645780000000f7d1ab0f911135de800000025e256f064ed312f6 <|
  consChunk 288 0x80000000070cebc0e0f0dc5080000000462e135fc7d407a88000000070fd2b11de118949 <|
  consChunk 288 0x800000000dc0be8f4af67a0e80000000146a22423350c1078000000025eae4cc0ecc7596 <|
  consChunk 288 0x80000000049e4c89d2a624a8800000000890b7930e8159a4800000000418e773cb063599 <|
  consChunk 288 0x8000000003587e3cce7162b880000000001340b95c3f5acd8000000005595b4e73a4a801 <|
  consChunk 288 0x80000000028a1ab35204e98d80000000023e4ec8c5a0b43e8000000000b1fb4c37e88551 <|
  consChunk 288 0x80000000001121dc0db4390880000000031e48033a8dc6758000000000405710f976e3d9 <|
  consChunk 288 0x8000000000000006bc0825b080000000000c3d49a7a0b73f8000000000d7d30d5e9ccd90 <|
  0x80000000000c489e9e37f97a80000000000c52d67f83928f8000000000000000139120a6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3437` pass. -/
theorem node3437_first : firstCheck 3437 node3437 = true := by
  cega

/-- The fields `13` to `24` of the node `3437` pass. -/
theorem node3437_second : fieldsCheck 13 12 3437 node3437 = true := by
  cega

/-- The stored value of the node `3438`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3438 : ℕ :=
  consChunk 288 0x80000000000008b9109014588000000000000dab4a99de537ffffffffffff1b1105be8d6 <|
  consChunk 288 0x800000000000040f0bf2c8867ffffffffffffc58aa117b5b7ffffffffffffb8a92493a54 <|
  consChunk 288 0x7ffffffffffffe4c44b970c2800000000000010dc1b5166c7ffffffffffffd05dbbb7992 <|
  consChunk 288 0x80000000000000bd43f2144f7ffffffffffffe8190fea4a2800000000000015b61a6fa02 <|
  consChunk 288 0x7fffffffffffff703d3ab2467fffffffffffff5bd87d5da5800000000000011df8edb596 <|
  consChunk 288 0x7fffffffffffffdd7f7c3b3480000000000000a3eb756b4b80000000000000293e2a8622 <|
  consChunk 288 0x800000000000000c62f9ba6680000000000000a7b1f6a0df7fffffffffffff7405a12420 <|
  consChunk 288 0x7fffffffffffffbe45b826507ffffffffffffffcd9d652537fffffffffffff735d5271d8 <|
  consChunk 288 0x8000000475b2c21dba6014f480000005244b0ec75bfde806800000000000002808f98ea6 <|
  consChunk 288 0x800000008bfd2526237dbdc280000000f9c1b5a958517c88800000026257c08bad455ff4 <|
  consChunk 288 0x80000000071c97b84aeb08038000000046b0048803ec2fb480000000717ebba2e3118759 <|
  consChunk 288 0x800000000dc854deb401d881800000001483fe1186cbdfa88000000026426475f4293b46 <|
  consChunk 288 0x8000000004a5806126b065358000000008a591f8222bd5fd80000000041ed235abf15156 <|
  consChunk 288 0x80000000035d2d5b66292098800000000013506ebd05dd498000000005699155228669f1 <|
  consChunk 288 0x800000000287f50086b97b2180000000023f83ce385da5008000000000b24a52e7b92cc8 <|
  consChunk 288 0x8000000000117405a93b99ce8000000003280ea4d967d3e48000000000409648956d1719 <|
  consChunk 288 0x80000000000000069bea507c80000000000be87d9e212ae98000000000db7d97a6488b98 <|
  0x80000000000c4bf183c5e4f380000000000c560fb434e1988000000000000000135e7f4b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3438` pass. -/
theorem node3438_first : firstCheck 3438 node3438 = true := by
  cega

/-- The fields `13` to `24` of the node `3438` pass. -/
theorem node3438_second : fieldsCheck 13 12 3438 node3438 = true := by
  cega

/-- The stored value of the node `3439`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3439 : ℕ :=
  consChunk 288 0x80000000000008ba1e77400b8000000000000da009da3e677ffffffffffff1bbdb9d3626 <|
  consChunk 288 0x800000000000040bac6600407ffffffffffffc591de0f0357ffffffffffffb853db6b9f0 <|
  consChunk 288 0x7ffffffffffffe490432c767800000000000010e393b2cf47ffffffffffffd0421713539 <|
  consChunk 288 0x80000000000000bd24241be87ffffffffffffe840407fa978000000000000159dcf2c2eb <|
  consChunk 288 0x7fffffffffffff6dd444201c7fffffffffffff5bc99d837b800000000000011fad281e72 <|
  consChunk 288 0x7fffffffffffffdede9aa3fc80000000000000a3336fda8380000000000000288439a6d3 <|
  consChunk 288 0x800000000000000bd6c9e06680000000000000a5bc44fe4a7fffffffffffff73cf576858 <|
  consChunk 288 0x7fffffffffffffbd71b4f8b27ffffffffffffffe83708c5b7fffffffffffff71df843831 <|
  consChunk 288 0x800000047ab4f71764b457428000000528ecbb9284f59b988000000000000026ef7e744b <|
  consChunk 288 0x800000008cd7621b4e3c953e80000000fbb3ce51a544bce180000002668b288d8754e66e <|
  consChunk 288 0x80000000072c4a1e46548002800000004731a29b8e6dfd208000000071ffa3fde4411c0b <|
  consChunk 288 0x800000000dcfa392a31de06480000000149e3ca8a4285d1b80000000269a83443ccb53da <|
  consChunk 288 0x8000000004acb6a3457c14f98000000008ba4a26900acfe180000000042495fb15129ccd <|
  consChunk 288 0x800000000362071922da46028000000000135f75064eba3f800000000579fc69a0a89280 <|
  consChunk 288 0x800000000285a1c13077b6cb800000000240b5bc665598638000000000b2ad3900554442 <|
  consChunk 288 0x800000000011ce1ba4b05a50800000000331b50a40b7b584800000000040d76add91d8b1 <|
  consChunk 288 0x80000000000000067c6c2e7080000000000b8f599ebe32e88000000000df4b4cddf24491 <|
  0x80000000000c4f3b3c05a36c80000000000c593ff7199e848000000000000000132c488d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3439` pass. -/
theorem node3439_first : firstCheck 3439 node3439 = true := by
  cega

/-- The fields `13` to `24` of the node `3439` pass. -/
theorem node3439_second : fieldsCheck 13 12 3439 node3439 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
