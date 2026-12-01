/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0632
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5152` to `5159` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5152` to `5159`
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

* `node5152` to `node5159`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5152_first`, `_second` to `node5159_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5152`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5152 : ℕ :=
  consChunk 288 0x8000000000000096a1e956e6800000000000026c0a08851d7ffffffffffffcc035d4b94e <|
  consChunk 288 0x800000000000004f3b584f847fffffffffffff616980bbdc7fffffffffffff5ca930c0a9 <|
  consChunk 288 0x7fffffffffffffd4d206f5bd8000000000000026f3d52bcb7fffffffffffff9b54fad9ae <|
  consChunk 288 0x800000000000001f642a30db7ffffffffffffff718746f458000000000000048c3d849f8 <|
  consChunk 288 0x7fffffffffffffff2a129b397fffffffffffffe86dbd4353800000000000002d84a0af00 <|
  consChunk 288 0x7fffffffffffffeda5208d4c800000000000002429ca89147ffffffffffffffe330d5191 <|
  consChunk 288 0x80000000000000044b8bbe447ffffffffffffffe1a74fb537ffffffffffffff0739fdd7c <|
  consChunk 288 0x7fffffffffffffff432a07067ffffffffffffffbb695315f7fffffffffffffe423c0a04b <|
  consChunk 288 0x8000000000240eec4856858b800000000383ad57c501489480000000000000056665ea65 <|
  consChunk 288 0x80000000000100a235c07975800000000002281829ee5691800000000002211a754065cb <|
  consChunk 288 0x8000000000008875ac0907b3800000000000f9e064c03a0f800000000000a8ff827c3f4a <|
  consChunk 288 0x8000000000003886d74c1fca8000000000006a4d1fe642f88000000000004365e9e72e60 <|
  consChunk 288 0x8000000000000890edc4dd07800000000000653094f0478c80000000000015112a325c03 <|
  consChunk 288 0x80000000000026896a872e3e80000000000002e54d31659e8000000000004de74f577718 <|
  consChunk 288 0x8000000000003b54454fbf4980000000000007641c4f6bf68000000000002ab684d8153e <|
  consChunk 288 0x800000000000023d301e052f8000000000002aa7a02d73b68000000000000c47d7c8d6c4 <|
  consChunk 288 0x8000000000000047f7fa87d58000000000000fa155ce16d180000000000016312bde5d93 <|
  0x800000000000f7756f837cb7800000000000a1c612bd5f6a80000000000000007c0b19d2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5152` pass. -/
theorem node5152_first : firstCheck 5152 node5152 = true := by
  cega

/-- The fields `13` to `24` of the node `5152` pass. -/
theorem node5152_second : fieldsCheck 13 12 5152 node5152 = true := by
  cega

/-- The stored value of the node `5153`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5153 : ℕ :=
  consChunk 288 0x8000000000000092fb428a8e800000000000025dbd213c677ffffffffffffcd186ca9a06 <|
  consChunk 288 0x800000000000004d8db27ca47fffffffffffff653a1d3b857fffffffffffff6047db2793 <|
  consChunk 288 0x7fffffffffffffd5b6b7f52d80000000000000263aa066c27fffffffffffff9dd7407473 <|
  consChunk 288 0x800000000000001ead9ed6387ffffffffffffff72b0f9d178000000000000046f6de7f93 <|
  consChunk 288 0x7fffffffffffffff0bd7fdb77fffffffffffffe8fb663b79800000000000002c54aca519 <|
  consChunk 288 0x7fffffffffffffee2a51e469800000000000002347937cf07ffffffffffffffe3785af40 <|
  consChunk 288 0x80000000000000042dcad4a17ffffffffffffffe409863b97ffffffffffffff0d41e970b <|
  consChunk 288 0x7fffffffffffffff38a4b3eb7ffffffffffffffbcbc5afce7fffffffffffffe4d935bb1b <|
  consChunk 288 0x800000000023c00a0a838f8480000000037de1602297d81e80000000000000053de80a3b <|
  consChunk 288 0x800000000000f6ba78899113800000000002216fb446d3608000000000020d1aaf38fb22 <|
  consChunk 288 0x80000000000085178f703956800000000000f0d2cbca9477800000000000a676dc869610 <|
  consChunk 288 0x80000000000036a9d310d63a800000000000660132c3a56880000000000042755ecee3a4 <|
  consChunk 288 0x8000000000000850eeef71ed800000000000612a8b98434e80000000000014048c49d952 <|
  consChunk 288 0x800000000000252d277f4b2880000000000002bc97d8c1268000000000004b0ff892d40c <|
  consChunk 288 0x8000000000003926842907b7800000000000073343163bf280000000000028ed1ea50b1a <|
  consChunk 288 0x800000000000021d21638edb800000000000291e54a9f0148000000000000be8484ecdf9 <|
  consChunk 288 0x80000000000000464e85dbc78000000000000ef6ae1b82f3800000000000156543b5112d <|
  0x800000000000f6ec8fdb8049800000000000a0b565b6371380000000000000007b3e84af

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5153` pass. -/
theorem node5153_first : firstCheck 5153 node5153 = true := by
  cega

/-- The fields `13` to `24` of the node `5153` pass. -/
theorem node5153_second : fieldsCheck 13 12 5153 node5153 = true := by
  cega

/-- The stored value of the node `5154`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5154 : ℕ :=
  consChunk 288 0x800000000000008f6dd91091800000000000024fd425fa147ffffffffffffce26ce31589 <|
  consChunk 288 0x800000000000004bec74c6ab7fffffffffffff68f0632b467fffffffffffff63ccbd4df4 <|
  consChunk 288 0x7fffffffffffffd694720df28000000000000025868ae28c7fffffffffffffa048275088 <|
  consChunk 288 0x800000000000001dfb43697e7ffffffffffffff73be6ea5e80000000000000453627e17c <|
  consChunk 288 0x7ffffffffffffffeed58f2aa7fffffffffffffe98587b8b5800000000000002b2cec9aaf <|
  consChunk 288 0x7fffffffffffffeeabb892d980000000000000226ad547407ffffffffffffffe3c59bb13 <|
  consChunk 288 0x800000000000000410573d877ffffffffffffffe667e63da7ffffffffffffff1321d9a29 <|
  consChunk 288 0x7fffffffffffffff2de8b9767ffffffffffffffbe0e45bdd7fffffffffffffe58a3dcc0f <|
  consChunk 288 0x800000000023716f825446ef8000000003781e5ea3d998de800000000000000516393dd2 <|
  consChunk 288 0x800000000000ed1c1212c38e8000000000021aca9bff9f64800000000001f9bcfffb4808 <|
  consChunk 288 0x80000000000081d22608deef800000000000e80407f38799800000000000a3f269c053b7 <|
  consChunk 288 0x80000000000034dbf753db5580000000000061d3ad6c61fb800000000000418608e18e07 <|
  consChunk 288 0x8000000000000812abd7047f8000000000005d4325fa8e0d800000000000130167a1cdd2 <|
  consChunk 288 0x80000000000023d8845554128000000000000295a908faeb800000000000484e5b1b3c40 <|
  consChunk 288 0x8000000000003708dbfab51e80000000000007039a0f3c9a8000000000002732d821fa38 <|
  consChunk 288 0x80000000000001ff0bd7f4ea800000000000279edcf2df498000000000000b89d0e70f8f <|
  consChunk 288 0x8000000000000044b04b7aeb8000000000000e52c11e8a9d800000000000149eb787a7a4 <|
  0x800000000000f66345bb1f7c8000000000009fa76750d01480000000000000007a742e5e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5154` pass. -/
theorem node5154_first : firstCheck 5154 node5154 = true := by
  cega

/-- The fields `13` to `24` of the node `5154` pass. -/
theorem node5154_second : fieldsCheck 13 12 5154 node5154 = true := by
  cega

/-- The stored value of the node `5155`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5155 : ℕ :=
  consChunk 288 0x800000000000008bf7c368a880000000000002424ae142577ffffffffffffcf2ec36e859 <|
  consChunk 288 0x800000000000004a5652fe607fffffffffffff6c8e12a5f57fffffffffffff6739a7253c <|
  consChunk 288 0x7fffffffffffffd76c3400258000000000000024d723a58a7fffffffffffffa2a8fef8f0 <|
  consChunk 288 0x800000000000001d4ca97d1f7ffffffffffffff74b9fd4a0800000000000004380b3ca1d <|
  consChunk 288 0x7ffffffffffffffecf05b52c7fffffffffffffea0c35f1a6800000000000002a0cb0e09d <|
  consChunk 288 0x7fffffffffffffef29bc1887800000000000002193335e1f7ffffffffffffffe41b19310 <|
  consChunk 288 0x8000000000000003f3094f337ffffffffffffffe8bdf313c7ffffffffffffff18dab1201 <|
  consChunk 288 0x7fffffffffffffff230b54237ffffffffffffffbf5c5b8cc7fffffffffffffe6371db35c <|
  consChunk 288 0x800000000023234a8ff7ae12800000000372638c3fbf9ab88000000000000004ef75c832 <|
  consChunk 288 0x800000000000e3d0c635420d8000000000021431c5b3beb0800000000001e710313faab8 <|
  consChunk 288 0x8000000000007ea334e4587b800000000000df7bff041196800000000000a174c9c8af8b <|
  consChunk 288 0x800000000000331b0f2bded28000000000005dc933b1835c8000000000004098c7a05619 <|
  consChunk 288 0x80000000000007d6113da063800000000000597ca313e5e2800000000000120884ff01ce <|
  consChunk 288 0x800000000000228c7140dcce80000000000002708ee016c180000000000045a039eed89b <|
  consChunk 288 0x80000000000034f9f1f09e3e80000000000006d513347abe8000000000002588496cd8b5 <|
  consChunk 288 0x80000000000001e2bcc9f2dd8000000000002629add941ff8000000000000b2cc4c7516a <|
  consChunk 288 0x80000000000000431cf554b78000000000000db518416ab880000000000013dd48e642e4 <|
  0x800000000000f5d9fdcd90c58000000000009e9bf89910ef800000000000000079ac1e85

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5155` pass. -/
theorem node5155_first : firstCheck 5155 node5155 = true := by
  cega

/-- The fields `13` to `24` of the node `5155` pass. -/
theorem node5155_second : fieldsCheck 13 12 5155 node5155 = true := by
  cega

/-- The stored value of the node `5156`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5156 : ℕ :=
  consChunk 288 0x800000000000008897404e5980000000000002351d4dee647ffffffffffffd0308a2330a <|
  consChunk 288 0x8000000000000048ca1ba81a7fffffffffffff7014cb1ef07fffffffffffff6a904aa193 <|
  consChunk 288 0x7fffffffffffffd83ee506d680000000000000242c0052ba7fffffffffffffa4fafe3eef <|
  consChunk 288 0x800000000000001ca16d94127ffffffffffffff75acfdf468000000000000041d5942194 <|
  consChunk 288 0x7ffffffffffffffeb14424407fffffffffffffea8f84a7ab8000000000000028f356a138 <|
  consChunk 288 0x7fffffffffffffefa4badfba8000000000000020c058aa647ffffffffffffffe47afadf7 <|
  consChunk 288 0x8000000000000003d5be8c1b7ffffffffffffffeb078c5d67ffffffffffffff1e6d4b191 <|
  consChunk 288 0x7fffffffffffffff1820c4237ffffffffffffffc0a430b3f7fffffffffffffe6e014a771 <|
  consChunk 288 0x800000000022d5cc498414f880000000036cb01fb4fd50438000000000000004c9b7395b <|
  consChunk 288 0x800000000000dae2142e751b8000000000020dafab6927a9800000000001d522efe0d53e <|
  consChunk 288 0x8000000000007b88b7f46205800000000000d74238c20d6e8000000000009f01a0651e15 <|
  consChunk 288 0x800000000000316559dc550480000000000059e624667fce8000000000003faf04ab87c4 <|
  consChunk 288 0x800000000000079b0a82fe8680000000000055d9181790fa800000000000111a9ff20e00 <|
  consChunk 288 0x8000000000002149ce8bbf37800000000000024d54c4bf138000000000004303a6dd6991 <|
  consChunk 288 0x80000000000032f893eb4e1580000000000006a7a02b407280000000000023edfd6642a2 <|
  consChunk 288 0x80000000000001c8020c039b80000000000024bf31759f7d8000000000000ad17321e9cb <|
  consChunk 288 0x800000000000004194303dbb8000000000000d1d442768588000000000001320c2f110c8 <|
  0x800000000000f5519049e7f48000000000009d93c17a5aed800000000000000078e5c485

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5156` pass. -/
theorem node5156_first : firstCheck 5156 node5156 = true := by
  cega

/-- The fields `13` to `24` of the node `5156` pass. -/
theorem node5156_second : fieldsCheck 13 12 5156 node5156 = true := by
  cega

/-- The stored value of the node `5157`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5157 : ℕ :=
  consChunk 288 0x80000000000000854aefd0de800000000000022847d0da857ffffffffffffd12c58ec41f <|
  consChunk 288 0x800000000000004746e4e8937fffffffffffff7385db60897fffffffffffff6dd2089a4b <|
  consChunk 288 0x7fffffffffffffd90d2f3df5800000000000002384cbcf6f7fffffffffffffa73f1b263f <|
  consChunk 288 0x800000000000001bf94779de7ffffffffffffff769e13d6b8000000000000040340e5e06 <|
  consChunk 288 0x7ffffffffffffffe945be8537fffffffffffffeb0f8838768000000000000027e05ea2a7 <|
  consChunk 288 0x7ffffffffffffff01cfba97c800000000000001ff2025eb77ffffffffffffffe4e67f4e9 <|
  consChunk 288 0x8000000000000003b8618ec37ffffffffffffffed41c4bec7ffffffffffffff23da8bac8 <|
  consChunk 288 0x7fffffffffffffff0d3939087ffffffffffffffc1e423cc27fffffffffffffe78554ae1d <|
  consChunk 288 0x800000000022891e6280346f8000000003670377ea09f0928000000000000004a50de9ec <|
  consChunk 288 0x800000000000d256a6e1c044800000000002074e080e4e88800000000001c3ff6b8c6c3d <|
  consChunk 288 0x80000000000078812c01009b800000000000cf5bd8cb41418000000000009c9cbbbbe78c <|
  consChunk 288 0x8000000000002fb9d62a1280800000000000562d79c5a8238000000000003eca5efaccc2 <|
  consChunk 288 0x8000000000000761842de7978000000000005259cbfe334f80000000000010382e9615ab <|
  consChunk 288 0x800000000000201136bff6a4800000000000022bfcae611a800000000000407752b9d548 <|
  consChunk 288 0x8000000000003103e8c5569e800000000000067b33fbac0d800000000000226439b177c9 <|
  consChunk 288 0x80000000000001aeaf1f32ac800000000000235fa66b65588000000000000a78175354fd <|
  consChunk 288 0x800000000000004015abd3f18000000000000c8ae8103d568000000000001269011f57d4 <|
  0x800000000000f4c977556ba88000000000009c8def922e9d80000000000000007821b23a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5157` pass. -/
theorem node5157_first : firstCheck 5157 node5157 = true := by
  cega

/-- The fields `13` to `24` of the node `5157` pass. -/
theorem node5157_second : fieldsCheck 13 12 5157 node5157 = true := by
  cega

/-- The stored value of the node `5158`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5158 : ℕ :=
  consChunk 288 0x800000000000008211f82831800000000000021bc760a4767ffffffffffffd2225d27714 <|
  consChunk 288 0x8000000000000045cc2a3a637fffffffffffff76e2220fcd7fffffffffffff70ffce4651 <|
  consChunk 288 0x7fffffffffffffd9d76732168000000000000022e15072067fffffffffffffa975f05460 <|
  consChunk 288 0x800000000000001b5414b3967ffffffffffffff77900ed96800000000000003e9bb1a459 <|
  consChunk 288 0x7ffffffffffffffe7869369a7fffffffffffffeb8c565ded8000000000000026d37c8025 <|
  consChunk 288 0x7ffffffffffffff092a41420800000000000001f2806f8077ffffffffffffffe55da271d <|
  consChunk 288 0x80000000000000039aef058c7ffffffffffffffef6b755d37ffffffffffffff29236c201 <|
  consChunk 288 0x7fffffffffffffff025e91db7ffffffffffffffc31baf1be7fffffffffffffe826fdd701 <|
  consChunk 288 0x8000000000223d5a328b9b2b8000000003615d3d39b061f98000000000000004817c8529 <|
  consChunk 288 0x800000000000ca30819537498000000000020113ab02c30e800000000001b3a826c38418 <|
  consChunk 288 0x800000000000758bbbcf9229800000000000c7ca366f7eb18000000000009a492ef1c3b1 <|
  consChunk 288 0x8000000000002e185ece35de80000000000052a007380fd18000000000003dec48e702c2 <|
  consChunk 288 0x80000000000007296e155c5c8000000000004efec98939158000000000000f613c1e0651 <|
  consChunk 288 0x8000000000001ee2da1c04cd800000000000020c7b5df3fb8000000000003dfab72450f9 <|
  consChunk 288 0x8000000000002f1b8b3415d7800000000000064fc45b9c4e80000000000020ead97ba81f <|
  consChunk 288 0x8000000000000196a19c0409800000000000220b09eeeeb88000000000000a20ce421b96 <|
  consChunk 288 0x800000000000003ea11a64298000000000000bfdc14e233080000000000011b5f1f0ea41 <|
  0x800000000000f44124c7ca5a8000000000009b8a696d03468000000000000000775febf8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5158` pass. -/
theorem node5158_first : firstCheck 5158 node5158 = true := by
  cega

/-- The fields `13` to `24` of the node `5158` pass. -/
theorem node5158_second : fieldsCheck 13 12 5158 node5158 = true := by
  cega

/-- The stored value of the node `5159`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5159 : ℕ :=
  consChunk 288 0x800000000000007eec0ea539800000000000020f9992f88f7ffffffffffffd312ba8b938 <|
  consChunk 288 0x800000000000004459d4bf6b7fffffffffffff7a2a0544e87fffffffffffff741a0a8f2a <|
  consChunk 288 0x7fffffffffffffda9d85a8398000000000000022417b98ff7fffffffffffffab9fb58e96 <|
  consChunk 288 0x800000000000001ab1dae2ae7ffffffffffffff78819f9e4800000000000003d0c5d697c <|
  consChunk 288 0x7ffffffffffffffe5d58f0d47fffffffffffffec060675cc8000000000000025cc9b2b6a <|
  consChunk 288 0x7ffffffffffffff105b63312800000000000001e6257f3d07ffffffffffffffe5df0adde <|
  consChunk 288 0x80000000000000037d76b81b7fffffffffffffff1856f5107ffffffffffffff2e4900632 <|
  consChunk 288 0x7ffffffffffffffef7936c3c7ffffffffffffffc44b7c6347fffffffffffffe8c51d336c <|
  consChunk 288 0x800000000021f2834cc260eb80000000035bbd7290f266de80000000000000045ef69092 <|
  consChunk 288 0x800000000000c26c3f437a80800000000001fb02eb46ad08800000000001a41692e947a5 <|
  consChunk 288 0x80000000000072a84722caf3800000000000c08a53836fab800000000000980890cc1438 <|
  consChunk 288 0x8000000000002c81922351338000000000004f3c355fa6ff8000000000003d15ab9579c4 <|
  consChunk 288 0x80000000000006f2bcc835c38000000000004bc6ba73b15b8000000000000e955c25a2e5 <|
  consChunk 288 0x8000000000001dbe72298db180000000000001eeb7c0a3f28000000000003b8e11821c29 <|
  consChunk 288 0x8000000000002d3f89d935c280000000000006254a63d27b8000000000001f8141016730 <|
  consChunk 288 0x800000000000017fc381fd8d80000000000020c110cb0b0a80000000000009cb92a010d3 <|
  consChunk 288 0x800000000000003d3630d0828000000000000b75a917799b80000000000011079543e6d2 <|
  0x800000000000f3b8f152a7ca8000000000009a894d0ce85c800000000000000076a04bca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5159` pass. -/
theorem node5159_first : firstCheck 5159 node5159 = true := by
  cega

/-- The fields `13` to `24` of the node `5159` pass. -/
theorem node5159_second : fieldsCheck 13 12 5159 node5159 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
