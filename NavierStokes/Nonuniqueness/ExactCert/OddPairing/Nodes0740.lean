/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0728
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5920` to `5927` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5920` to `5927`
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

* `node5920` to `node5927`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5920_first`, `_second` to `node5927_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5920`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5920 : ℕ :=
  consChunk 288 0x80000000000000000001b18380000000000000000002ec8c7ffffffffffffffffff26742 <|
  consChunk 288 0x8000000000000000000111027ffffffffffffffffffe850d7ffffffffffffffffffe8b0d <|
  consChunk 288 0x7fffffffffffffffffff4a7a80000000000000000000a1687fffffffffffffffffff05ff <|
  consChunk 288 0x800000000000000000005ee67fffffffffffffffffff805d80000000000000000000c1bc <|
  consChunk 288 0x7fffffffffffffffffff9f107fffffffffffffffffffe6d7800000000000000000007796 <|
  consChunk 288 0x7fffffffffffffffffffc4cb8000000000000000000046957fffffffffffffffffffe35e <|
  consChunk 288 0x8000000000000000000013528000000000000000000045907ffffffffffffffffffff32c <|
  consChunk 288 0x7fffffffffffffffffffe6828000000000000000000019b87fffffffffffffffffffd2f2 <|
  consChunk 288 0x8000000000000ba7415b12cd8000000000022a6715c4f6477fffffffffffffffffffea07 <|
  consChunk 288 0x8000000000000016f0cbaa8e80000000000000372e22e40e80000000000000b0a514376d <|
  consChunk 288 0x800000000000003136bde28f80000000000000002572be568000000000000006eb4efb75 <|
  consChunk 288 0x8000000000000000ead95704800000000000000178df4f3a800000000000000488c42f9b <|
  consChunk 288 0x80000000000000000073c5a780000000000000001fd4f5ca80000000000000001a37ecf9 <|
  consChunk 288 0x800000000000000008381daf800000000000000009d86ed3800000000000000012d383f6 <|
  consChunk 288 0x80000000000000000149cc0f80000000000000001e2e12008000000000000000026d5185 <|
  consChunk 288 0x80000000000000000874081b800000000000000003e598ca800000000000000026c6d54f <|
  consChunk 288 0x800000000000000000006046800000000000000005a278d280000000000000000a2f3ae5 <|
  0x8000000000002e5362c8086c80000000000004338cdc0911800000000000000001327af8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5920` pass. -/
theorem node5920_first : firstCheck 5920 node5920 = true := by
  cega

/-- The fields `13` to `24` of the node `5920` pass. -/
theorem node5920_second : fieldsCheck 13 12 5920 node5920 = true := by
  cega

/-- The stored value of the node `5921`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5921 : ℕ :=
  consChunk 288 0x80000000000000000000dfd380000000000000000001fdbc7ffffffffffffffffff3b5dd <|
  consChunk 288 0x800000000000000000006df27fffffffffffffffffff35a27fffffffffffffffffff48f5 <|
  consChunk 288 0x7fffffffffffffffffffcfe8800000000000000000006aa47fffffffffffffffffff9696 <|
  consChunk 288 0x8000000000000000000022b47fffffffffffffffffffdee4800000000000000000004a9a <|
  consChunk 288 0x7fffffffffffffffffffe43d7fffffffffffffffffffe57b80000000000000000000262f <|
  consChunk 288 0x7ffffffffffffffffffff853800000000000000000001f97800000000000000000000239 <|
  consChunk 288 0x7ffffffffffffffffffff86c8000000000000000000016157ffffffffffffffffffff1a0 <|
  consChunk 288 0x7ffffffffffffffffffff3517ffffffffffffffffffffe697fffffffffffffffffffed24 <|
  consChunk 288 0x8000000000000b6bf70ef01c8000000000021f9c8aa3f86a800000000000000000000084 <|
  consChunk 288 0x800000000000001685fa10f98000000000000035ed388d6080000000000000ad637b5b71 <|
  consChunk 288 0x800000000000003049400aa880000000000000001b8959628000000000000006b479dc16 <|
  consChunk 288 0x8000000000000000e0b2e6c580000000000000016f935c1480000000000000046490b659 <|
  consChunk 288 0x8000000000000000006ffb7580000000000000001d4bbcd5800000000000000018cf15cd <|
  consChunk 288 0x800000000000000007a18dea80000000000000000920029f8000000000000000102c4897 <|
  consChunk 288 0x800000000000000000686a9680000000000000001d98bc8e8000000000000000016c2d8e <|
  consChunk 288 0x8000000000000000081dcfdc8000000000000000039dcdfc800000000000000025770c8f <|
  consChunk 288 0x800000000000000000005ac68000000000000000056717fe800000000000000009d77b50 <|
  0x8000000000002e18f6338c458000000000000428ea6bcfe88000000000000000012cc814

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5921` pass. -/
theorem node5921_first : firstCheck 5921 node5921 = true := by
  cega

/-- The fields `13` to `24` of the node `5921` pass. -/
theorem node5921_second : fieldsCheck 13 12 5921 node5921 = true := by
  cega

/-- The stored value of the node `5922`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5922 : ℕ :=
  consChunk 288 0x800000000000000000001f1d8000000000000000000121697ffffffffffffffffff4eead <|
  consChunk 288 0x7fffffffffffffffffffd82a7fffffffffffffffffffd8007ffffffffffffffffffff794 <|
  consChunk 288 0x800000000000000000004a5680000000000000000000382d800000000000000000001b6f <|
  consChunk 288 0x7fffffffffffffffffffeb7a8000000000000000000035a47fffffffffffffffffffdd2d <|
  consChunk 288 0x8000000000000000000023bd7fffffffffffffffffffe4487fffffffffffffffffffdb6f <|
  consChunk 288 0x8000000000000000000027977ffffffffffffffffffffbc6800000000000000000001e7b <|
  consChunk 288 0x7fffffffffffffffffffdfca7fffffffffffffffffffea7b7ffffffffffffffffffff03e <|
  consChunk 288 0x7fffffffffffffffffffff187fffffffffffffffffffe562800000000000000000000537 <|
  consChunk 288 0x8000000000000b316976875480000000000214e6a81ef8f8800000000000000000001523 <|
  consChunk 288 0x80000000000000163dd828198000000000000034db838ed080000000000000aa5ccaeac2 <|
  consChunk 288 0x800000000000002f5fbca394800000000000000027ebe5ee80000000000000069c54a8c5 <|
  consChunk 288 0x8000000000000000df86d5548000000000000001740a54f9800000000000000453959ef6 <|
  consChunk 288 0x8000000000000000008a7e07800000000000000021057c7d80000000000000001ac1bb52 <|
  consChunk 288 0x800000000000000008cea94b800000000000000009263f86800000000000000012393c40 <|
  consChunk 288 0x800000000000000001bed23680000000000000001d2d777c800000000000000002bf81d6 <|
  consChunk 288 0x8000000000000000085983af8000000000000000044f442a800000000000000024b894f8 <|
  consChunk 288 0x80000000000000000000558a8000000000000000058dade4800000000000000009eb17d2 <|
  0x8000000000002dde720c49af800000000000041e52300d73800000000000000001272118

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5922` pass. -/
theorem node5922_first : firstCheck 5922 node5922 = true := by
  cega

/-- The fields `13` to `24` of the node `5922` pass. -/
theorem node5922_second : fieldsCheck 13 12 5922 node5922 = true := by
  cega

/-- The stored value of the node `5923`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5923 : ℕ :=
  consChunk 288 0x7fffffffffffffffffff94e7800000000000000000007dce7ffffffffffffffffff5ee16 <|
  consChunk 288 0x7fffffffffffffffffff6d61800000000000000000004cc9800000000000000000007519 <|
  consChunk 288 0x80000000000000000000a10b800000000000000000001354800000000000000000007a2f <|
  consChunk 288 0x7fffffffffffffffffffc4438000000000000000000073027fffffffffffffffffff8f4a <|
  consChunk 288 0x8000000000000000000050b47fffffffffffffffffffe3d37fffffffffffffffffffa66a <|
  consChunk 288 0x8000000000000000000048df7fffffffffffffffffffe22d800000000000000000003241 <|
  consChunk 288 0x7fffffffffffffffffffce9f7fffffffffffffffffffcb927fffffffffffffffffffef7e <|
  consChunk 288 0x80000000000000000000078f7fffffffffffffffffffd3e0800000000000000000001666 <|
  consChunk 288 0x8000000000000af7b176893f8000000000020a4539b4738f80000000000000000000239d <|
  consChunk 288 0x8000000000000016011f79368000000000000033e75fa62080000000000000a763461100 <|
  consChunk 288 0x800000000000002e76f9bc1580000000000000003f31dbb6800000000000000694f0ea59 <|
  consChunk 288 0x8000000000000000e36b724f80000000000000017e90e05580000000000000044da45ec8 <|
  consChunk 288 0x800000000000000000ac35eb800000000000000027d1127080000000000000001e50d178 <|
  consChunk 288 0x80000000000000000abca72f800000000000000009a8adeb800000000000000016c4123b <|
  consChunk 288 0x80000000000000000432f40680000000000000001ccc009a800000000000000005551ca0 <|
  consChunk 288 0x800000000000000008e6d59c800000000000000005624fc880000000000000002463db3d <|
  consChunk 288 0x800000000000000000005090800000000000000005eb60eb80000000000000000a25d0cc <|
  0x8000000000002da38e8d20078000000000000413b77aaf73800000000000000001218953

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5923` pass. -/
theorem node5923_first : firstCheck 5923 node5923 = true := by
  cega

/-- The fields `13` to `24` of the node `5923` pass. -/
theorem node5923_second : fieldsCheck 13 12 5923 node5923 = true := by
  cega

/-- The stored value of the node `5924`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5924 : ℕ :=
  consChunk 288 0x7fffffffffffffffffff5907800000000000000000002b357ffffffffffffffffff69d74 <|
  consChunk 288 0x7fffffffffffffffffff407780000000000000000000800e80000000000000000000ac04 <|
  consChunk 288 0x80000000000000000000c45280000000000000000000020780000000000000000000a217 <|
  consChunk 288 0x7fffffffffffffffffffb40f800000000000000000008bcf7fffffffffffffffffff6ed3 <|
  consChunk 288 0x8000000000000000000062f97fffffffffffffffffffe47b7fffffffffffffffffff90b8 <|
  consChunk 288 0x8000000000000000000055ff7fffffffffffffffffffd7488000000000000000000039d0 <|
  consChunk 288 0x7fffffffffffffffffffc8367fffffffffffffffffffbef27fffffffffffffffffffefad <|
  consChunk 288 0x800000000000000000000b407fffffffffffffffffffcd33800000000000000000001dab <|
  consChunk 288 0x8000000000000abecb3e0bb0800000000001ffb9d9f13c33800000000000000000002937 <|
  consChunk 288 0x8000000000000015acebad7b8000000000000032edf3447b80000000000000a43a2a0558 <|
  consChunk 288 0x800000000000002d8b60c94480000000000000004d3e9f888000000000000006848589e2 <|
  consChunk 288 0x8000000000000000e4af6cb3800000000000000181fb9d58800000000000000442ba6aed <|
  consChunk 288 0x800000000000000000b81fb780000000000000002be10ace80000000000000002058733a <|
  consChunk 288 0x80000000000000000bc49d1880000000000000000a0569418000000000000000199e42f7 <|
  consChunk 288 0x800000000000000005c0598680000000000000001c4cb1d28000000000000000070f30e2 <|
  consChunk 288 0x8000000000000000093e23f4800000000000000005ecbb8680000000000000002405f9d9 <|
  consChunk 288 0x800000000000000000004bd58000000000000000062571e980000000000000000a26623e <|
  0x8000000000002d682ff3a4378000000000000409150f29158000000000000000011c0264

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5924` pass. -/
theorem node5924_first : firstCheck 5924 node5924 = true := by
  cega

/-- The fields `13` to `24` of the node `5924` pass. -/
theorem node5924_second : fieldsCheck 13 12 5924 node5924 = true := by
  cega

/-- The stored value of the node `5925`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5925 : ℕ :=
  consChunk 288 0x7fffffffffffffffffff714d800000000000000000002f8a7ffffffffffffffffff6f748 <|
  consChunk 288 0x7fffffffffffffffffff5607800000000000000000006cf1800000000000000000009712 <|
  consChunk 288 0x80000000000000000000b05b8000000000000000000005b9800000000000000000008f10 <|
  consChunk 288 0x7fffffffffffffffffffbc8e800000000000000000007d507fffffffffffffffffff7f2c <|
  consChunk 288 0x80000000000000000000588e7fffffffffffffffffffe6567fffffffffffffffffff9cb1 <|
  consChunk 288 0x800000000000000000004d747fffffffffffffffffffdc2d800000000000000000003442 <|
  consChunk 288 0x7fffffffffffffffffffcd5a7fffffffffffffffffffc5fa7ffffffffffffffffffff0dd <|
  consChunk 288 0x8000000000000000000009d17fffffffffffffffffffd22b800000000000000000001a48 <|
  consChunk 288 0x8000000000000a86b9cb8f72800000000001f547b0e2f79d800000000000000000002548 <|
  consChunk 288 0x80000000000000152dd8d8f98000000000000031daea371c80000000000000a0c27d6682 <|
  consChunk 288 0x800000000000002c9b4703f2800000000000000045efec4c80000000000000065b98358d <|
  consChunk 288 0x8000000000000000de60c02c80000000000000017635a915800000000000000428ccc7d0 <|
  consChunk 288 0x800000000000000000a30f5b80000000000000002985a14980000000000000001edc3acc <|
  consChunk 288 0x80000000000000000af4b915800000000000000009c436aa8000000000000000181d4015 <|
  consChunk 288 0x800000000000000005214b2d80000000000000001ba0c8868000000000000000068113bf <|
  consChunk 288 0x800000000000000008fd506f8000000000000000057130a280000000000000002345ffa2 <|
  consChunk 288 0x800000000000000000004756800000000000000005fa37f0800000000000000009c06f40 <|
  0x8000000000002d2c43c36f0680000000000003fe68b3d6f4800000000000000001168ccc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5925` pass. -/
theorem node5925_first : firstCheck 5925 node5925 = true := by
  cega

/-- The fields `13` to `24` of the node `5925` pass. -/
theorem node5925_second : fieldsCheck 13 12 5925 node5925 = true := by
  cega

/-- The stored value of the node `5926`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5926 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffd144800000000000000000007e1b7ffffffffffffffffff70781 <|
  consChunk 288 0x7fffffffffffffffffffa436800000000000000000001dd9800000000000000000004174 <|
  consChunk 288 0x800000000000000000006d5b800000000000000000001b568000000000000000000049d3 <|
  consChunk 288 0x7fffffffffffffffffffda11800000000000000000004d5e7fffffffffffffffffffb91a <|
  consChunk 288 0x8000000000000000000035b47fffffffffffffffffffe9357fffffffffffffffffffc558 <|
  consChunk 288 0x8000000000000000000032787fffffffffffffffffffee87800000000000000000002390 <|
  consChunk 288 0x7fffffffffffffffffffdc507fffffffffffffffffffddbf7ffffffffffffffffffff2e7 <|
  consChunk 288 0x8000000000000000000004037fffffffffffffffffffe108800000000000000000000dd0 <|
  consChunk 288 0x8000000000000a4f994cefcf800000000001eaf2ccaeeae780000000000000000000193b <|
  consChunk 288 0x80000000000000148f6d59258000000000000030ba7e6319800000000000009d1317fc3f <|
  consChunk 288 0x800000000000002ba82f8f9780000000000000002f23a784800000000000000622160c03 <|
  consChunk 288 0x8000000000000000d270e01c80000000000000015ecc845a800000000000000404492308 <|
  consChunk 288 0x8000000000000000007ccc988000000000000000223013c680000000000000001aa62bc1 <|
  consChunk 288 0x800000000000000008d631ce800000000000000008faedb98000000000000000134feddc <|
  consChunk 288 0x800000000000000002da8e5c80000000000000001ade69b68000000000000000041aafce <|
  consChunk 288 0x800000000000000008373e9f80000000000000000445caec800000000000000022310721 <|
  consChunk 288 0x80000000000000000000431080000000000000000576653e80000000000000000921db31 <|
  0x8000000000002cefcafad79f80000000000003f3b24c6d20800000000000000001112833

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5926` pass. -/
theorem node5926_first : firstCheck 5926 node5926 = true := by
  cega

/-- The fields `13` to `24` of the node `5926` pass. -/
theorem node5926_second : fieldsCheck 13 12 5926 node5926 = true := by
  cega

/-- The stored value of the node `5927`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5927 : ℕ :=
  consChunk 288 0x800000000000000000005de880000000000000000000fb5a7ffffffffffffffffff6e7f2 <|
  consChunk 288 0x8000000000000000000015a77fffffffffffffffffffa9597fffffffffffffffffffc37c <|
  consChunk 288 0x800000000000000000000d20800000000000000000003c2b7fffffffffffffffffffe551 <|
  consChunk 288 0x8000000000000000000004a38000000000000000000008a0800000000000000000000cec <|
  consChunk 288 0x8000000000000000000003aa7fffffffffffffffffffecb07fffffffffffffffffffffd7 <|
  consChunk 288 0x800000000000000000000c07800000000000000000000940800000000000000000000bf7 <|
  consChunk 288 0x7ffffffffffffffffffff15b7fffffffffffffffffffffee7ffffffffffffffffffff573 <|
  consChunk 288 0x7ffffffffffffffffffffb7b7ffffffffffffffffffff6097ffffffffffffffffffffbb0 <|
  consChunk 288 0x8000000000000a198cdf6a12800000000001e0bf2c632bc7800000000000000000000823 <|
  consChunk 288 0x8000000000000013f3378869800000000000002faeb4badd8000000000000099685970ec <|
  consChunk 288 0x800000000000002ab601ae7c80000000000000001bd28c7c8000000000000005f0818ad0 <|
  consChunk 288 0x8000000000000000c80998bd8000000000000001481a23e68000000000000003e4400bac <|
  consChunk 288 0x800000000000000000630ec180000000000000001b450c27800000000000000016a31e02 <|
  consChunk 288 0x800000000000000006fd246e8000000000000000083a35bd80000000000000000f1afd02 <|
  consChunk 288 0x800000000000000000cd4bf980000000000000001a2e872e800000000000000001cc29c5 <|
  consChunk 288 0x80000000000000000764baec8000000000000000034d81d18000000000000000212ddffd <|
  consChunk 288 0x800000000000000000003f01800000000000000004ead943800000000000000008acaa91 <|
  0x8000000000002cb38b6b0c2280000000000003e9143add148000000000000000010bcbca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5927` pass. -/
theorem node5927_first : firstCheck 5927 node5927 = true := by
  cega

/-- The fields `13` to `24` of the node `5927` pass. -/
theorem node5927_second : fieldsCheck 13 12 5927 node5927 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
