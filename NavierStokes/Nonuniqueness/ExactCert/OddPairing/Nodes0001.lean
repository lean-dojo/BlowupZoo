/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `8` to `15` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `8` to `15`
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

* `node0008` to `node0015`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0008_first`, `_second` to `node0015_first`, `_second`: the two tests of a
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

/-- The stored value of the node `8`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0008 : ℕ :=
  consChunk 288 0x80000000000000004232485c80000000000000004396adad7fffffffffffffffc281bf29 <|
  consChunk 288 0x80000000000000003a93b7a87fffffffffffffffc4aaec767fffffffffffffffc22f80c7 <|
  consChunk 288 0x7fffffffffffffffc7d7a1708000000000000000131491ec7fffffffffffffffc84abef4 <|
  consChunk 288 0x8000000000000000243f5a337fffffffffffffffd1026d1c800000000000000036d4314c <|
  consChunk 288 0x7fffffffffffffffd759787680000000000000002a17bcdf80000000000000002d0db080 <|
  consChunk 288 0x7fffffffffffffffca69e84c8000000000000000075972267fffffffffffffffd733ee9d <|
  consChunk 288 0x80000000000000003109d24a800000000000000028163a158000000000000000174f271e <|
  consChunk 288 0x7fffffffffffffffef723bb3800000000000000030b121b77fffffffffffffffeda898f1 <|
  consChunk 288 0x80000000000344444f45f644800000000002b987c0fa4d3e7fffffffffffffffd2c08914 <|
  consChunk 288 0x80000000000283d409b20134800000000002be9cab73e8f48000000000032f6117e4f306 <|
  consChunk 288 0x800000000000419fa30dfd1680000000000230834ea7e898800000000002701949c324b6 <|
  consChunk 288 0x80000000000189793fb0667e80000000000218dd26e71ae28000000000023697aee922a1 <|
  consChunk 288 0x800000000001371920a4bfa3800000000001684c2d126f86800000000000e891c8b9c7c2 <|
  consChunk 288 0x8000000000000b02463dd2bb800000000001243fc13b96c98000000000012511f06da33b <|
  consChunk 288 0x8000000000011b55755bc8da8000000000005f8c27572d8f800000000001f8feaa6f6d03 <|
  consChunk 288 0x800000000001a01a793497ec8000000000003bd6c54976f0800000000001a5fa8707d65f <|
  consChunk 288 0x80000000000000000016d1d0800000000001672e87de9ced8000000000003072858a2dc2 <|
  0x800000000000045fde961bc7800000000000046b66c865ac800000000000000000132156

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `8` pass. -/
theorem node0008_first : firstCheck 8 node0008 = true := by
  cega

/-- The fields `13` to `24` of the node `8` pass. -/
theorem node0008_second : fieldsCheck 13 12 8 node0008 = true := by
  cega

/-- The stored value of the node `9`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0009 : ℕ :=
  consChunk 288 0x800000000000000053bdaf068000000000000000558364577fffffffffffffffb2314127 <|
  consChunk 288 0x80000000000000004a0d95727fffffffffffffffb4f8fd487fffffffffffffffb1d11f63 <|
  consChunk 288 0x7fffffffffffffffb90dd1ec8000000000000000181c405c7fffffffffffffffb99874a9 <|
  consChunk 288 0x80000000000000002dc0643d7fffffffffffffffc4af5d778000000000000000453d493c <|
  consChunk 288 0x7fffffffffffffffccbe72ba8000000000000000352b3591800000000000000038d53d4f <|
  consChunk 288 0x7fffffffffffffffbc715c528000000000000000093821a57fffffffffffffffcc894986 <|
  consChunk 288 0x80000000000000003dcd8b4480000000000000003279357580000000000000001d674ca6 <|
  consChunk 288 0x7fffffffffffffffeb381af280000000000000003d4f966f7fffffffffffffffe8f4f6ee <|
  consChunk 288 0x800000000004176d807034af80000000000368e0047649457fffffffffffffffc70e8f18 <|
  consChunk 288 0x8000000000032820e4661757800000000003714b8890f838800000000003fdbb5a665366 <|
  consChunk 288 0x800000000000526c7ddb56ba800000000002c05dbe8312cf8000000000030fd044d2b705 <|
  consChunk 288 0x800000000001ee70f466572d800000000002a2e02659b0e4800000000002c8294b5b16bf <|
  consChunk 288 0x8000000000018867835301ad800000000001c471ab6503db8000000000012478cf58a66e <|
  consChunk 288 0x8000000000000d74035abfeb8000000000016f9908a493ff8000000000016fc32566889e <|
  consChunk 288 0x80000000000162de8a442b0c800000000000782b5365e26c8000000000027a5183e1b3ee <|
  consChunk 288 0x800000000002098ce188f35d8000000000004a8b4935666880000000000211dd4fa35bd5 <|
  consChunk 288 0x8000000000000000001cdcd9800000000001c1b9d49bc2d68000000000003c4e9343fe1f <|
  0x800000000000051b6067f69a80000000000005285778b5cf80000000000000000015851e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `9` pass. -/
theorem node0009_first : firstCheck 9 node0009 = true := by
  cega

/-- The fields `13` to `24` of the node `9` pass. -/
theorem node0009_second : fieldsCheck 13 12 9 node0009 = true := by
  cega

/-- The stored value of the node `10`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0010 : ℕ :=
  consChunk 288 0x80000000000000006755f1ab80000000000000006989cace7fffffffffffffff9ff65fcf <|
  consChunk 288 0x80000000000000005b4fd1787fffffffffffffffa375a07d7fffffffffffffff9f8b0f95 <|
  consChunk 288 0x7fffffffffffffffa8964dfa80000000000000001db6d2817fffffffffffffffa937a5e2 <|
  consChunk 288 0x80000000000000003850346c7fffffffffffffffb6fca7bb800000000000000055457779 <|
  consChunk 288 0x7fffffffffffffffc0fc00238000000000000000417eec30800000000000000045e8222a <|
  consChunk 288 0x7fffffffffffffffacf50e5b80000000000000000b44fcd97fffffffffffffffc0b2d662 <|
  consChunk 288 0x80000000000000004bf0cd0a80000000000000003df44a4b8000000000000000242a9a33 <|
  consChunk 288 0x7fffffffffffffffe693d57780000000000000004b4280ff7fffffffffffffffe3c8ec73 <|
  consChunk 288 0x800000000004f53b451205a88000000000041fdaf447fbb07fffffffffffffffba25084e <|
  consChunk 288 0x800000000003d7e4300ec8928000000000042f44ed1f7530800000000004d7673f804cef <|
  consChunk 288 0x8000000000006490803eb99e8000000000035bff964a7865800000000003bb9d4f6f35b8 <|
  consChunk 288 0x8000000000025c9282dac25b800000000003394be5c8a746800000000003664545480cf8 <|
  consChunk 288 0x800000000001e298b599e17680000000000228fe4686792880000000000166225c0ca4a2 <|
  consChunk 288 0x8000000000000fb1c6c79e50800000000001c2a4285c237e800000000001c1292b8b5033 <|
  consChunk 288 0x800000000001b0bac5a6aa368000000000009348006415cc8000000000030844ec36ad34 <|
  consChunk 288 0x8000000000027ce1f38942c88000000000005a3d379e7ee6800000000002885a55816ccd <|
  consChunk 288 0x800000000000000000239b95800000000002248727c920a780000000000048fdf38bb2ab <|
  0x80000000000005ae719e03b880000000000005bcd6c1e37d80000000000000000017e8c8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `10` pass. -/
theorem node0010_first : firstCheck 10 node0010 = true := by
  cega

/-- The fields `13` to `24` of the node `10` pass. -/
theorem node0010_second : fieldsCheck 13 12 10 node0010 = true := by
  cega

/-- The stored value of the node `11`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0011 : ℕ :=
  consChunk 288 0x80000000000000007cf83ec880000000000000007fa786967fffffffffffffff8bd2f20e <|
  consChunk 288 0x80000000000000006e55cf177fffffffffffffff9024aeb27fffffffffffffff8b609702 <|
  consChunk 288 0x7fffffffffffffff9677762b800000000000000023e24ffc7fffffffffffffff972d948f <|
  consChunk 288 0x800000000000000043e926df7fffffffffffffffa7f198e7800000000000000066e56c16 <|
  consChunk 288 0x7fffffffffffffffb41aa09080000000000000004f0e6d498000000000000000543dec87 <|
  consChunk 288 0x7fffffffffffffff9c004cae80000000000000000d7c61487fffffffffffffffb3b7f1e0 <|
  consChunk 288 0x80000000000000005b688d0280000000000000004a7c5cc580000000000000002b94ed44 <|
  consChunk 288 0x7fffffffffffffffe18c576280000000000000005a7cafdc7fffffffffffffffde2b8f28 <|
  consChunk 288 0x800000000005e4df6995b85a800000000004e5210aebec057fffffffffffffffac116c63 <|
  consChunk 288 0x80000000000496b4a037a577800000000004fd34d83757e9800000000005c2d662018573 <|
  consChunk 288 0x80000000000078463f3b163480000000000405505f5e7681800000000004765442897fd1 <|
  consChunk 288 0x800000000002d43c9a9758b3800000000003dcf0ed7e3029800000000004124cda704868 <|
  consChunk 288 0x800000000002457bf95fd06b80000000000296048bbc67d5800000000001ad9ad951fc1b <|
  consChunk 288 0x80000000000011e1d672cd248000000000021d0eab23e2bb800000000002193dd4c769d7 <|
  consChunk 288 0x800000000002048ae17d44de800000000000b0cbe0ed8795800000000003a244b894ca9d <|
  consChunk 288 0x800000000002f9554b5289d28000000000006ade9744041980000000000308ce27921396 <|
  consChunk 288 0x8000000000000000002b0d438000000000028ed9de277e84800000000000566b39b59192 <|
  0x800000000000061b1c98f84f800000000000062aeeef322e8000000000000000001a4c52

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `11` pass. -/
theorem node0011_first : firstCheck 11 node0011 = true := by
  cega

/-- The fields `13` to `24` of the node `11` pass. -/
theorem node0011_second : fieldsCheck 13 12 11 node0011 = true := by
  cega

/-- The stored value of the node `12`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0012 : ℕ :=
  consChunk 288 0x800000000000000094a003d0800000000000000097d87f897fffffffffffffff75ca7268 <|
  consChunk 288 0x8000000000000000831962247fffffffffffffff7b0b92477fffffffffffffff75569a97 <|
  consChunk 288 0x7fffffffffffffff82b92f7280000000000000002a9c37877fffffffffffffff8380fe1c <|
  consChunk 288 0x80000000000000005084a85e7fffffffffffffff9796d1c980000000000000007a14596b <|
  consChunk 288 0x7fffffffffffffffa624177880000000000000005dd4da92800000000000000063ccd2fc <|
  consChunk 288 0x7fffffffffffffff899fcb0b80000000000000000fda105c7fffffffffffffffa5a0db8d <|
  consChunk 288 0x80000000000000006c288fb080000000000000005804f760800000000000000033a1c31f <|
  consChunk 288 0x7fffffffffffffffdc29484080000000000000006aef8f267fffffffffffffffd824cbcc <|
  consChunk 288 0x800000000006ef104c36d818800000000005c0c4384d262a7fffffffffffffff9ce29117 <|
  consChunk 288 0x80000000000568e2e99c3fa4800000000005e0bcf59b600f800000000006c7d259f1be9f <|
  consChunk 288 0x8000000000008dd414d3a272800000000004be9904e8ba2f800000000005435a042b2066 <|
  consChunk 288 0x80000000000355e66121ad2e8000000000048ecd5cc6663f800000000004cde94362bcfa <|
  consChunk 288 0x800000000002b0dccbfb61b38000000000030ba3d5e193af800000000001faf4c683e5a3 <|
  consChunk 288 0x8000000000001435860564dc8000000000027e7d7e7ab61c8000000000027803f9605185 <|
  consChunk 288 0x8000000000025deda46c1869800000000000d09fe15fe6f280000000000447b1456c7e4e <|
  consChunk 288 0x8000000000037e1267892a208000000000007c6609008f45800000000003928664e58f38 <|
  consChunk 288 0x80000000000000000033310f800000000002ffe6bebac0608000000000006482fa5b1a34 <|
  0x800000000000066790b4deb98000000000000678cf4944908000000000000000001cafb9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `12` pass. -/
theorem node0012_first : firstCheck 12 node0012 = true := by
  cega

/-- The fields `13` to `24` of the node `12` pass. -/
theorem node0012_second : fieldsCheck 13 12 12 node0012 = true := by
  cega

/-- The stored value of the node `13`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0013 : ℕ :=
  consChunk 288 0x8000000000000000ae46ed728000000000000000b216dae37fffffffffffffff5de20829 <|
  consChunk 288 0x80000000000000009992e0077fffffffffffffff64313b327fffffffffffffff5d7397ae <|
  consChunk 288 0x7fffffffffffffff6d64cba7800000000000000031e186ad7fffffffffffffff6e3a075b <|
  consChunk 288 0x80000000000000005e1b464a7fffffffffffffff85f6307180000000000000008ec80ce1 <|
  consChunk 288 0x7fffffffffffffff9723586e80000000000000006dccf68680000000000000007489cbcc <|
  consChunk 288 0x7fffffffffffffff75e18b258000000000000000125934a77fffffffffffffff9676a362 <|
  consChunk 288 0x80000000000000007e237f1c800000000000000066805d6380000000000000003c4c457e <|
  consChunk 288 0x7fffffffffffffffd673084b80000000000000007c8b40e37fffffffffffffffd1bd6062 <|
  consChunk 288 0x800000000008185fc89b37fb800000000006b70afbdbcdde7fffffffffffffff8ca89325 <|
  consChunk 288 0x800000000006507e0d11def4800000000006dcabf94b7f61800000000007ea5d469dc55d <|
  consChunk 288 0x800000000000a555455d053180000000000588c1da3ab9bc8000000000062432dfa8d732 <|
  consChunk 288 0x800000000003e17f0dca56218000000000054f064097bb8480000000000599a01a75bb88 <|
  consChunk 288 0x800000000003247f69780f4d800000000003899958f6360c8000000000024e0c45aaa4ce <|
  consChunk 288 0x80000000000016c3c0da6717800000000002e684975a7701800000000002dd3484924c5a <|
  consChunk 288 0x800000000002bc5abb5ff134800000000000f2a71b3515b8800000000004f7bd86eadb5c <|
  consChunk 288 0x8000000000040a309582c3498000000000008eb980b2cac380000000000424bd55a09f6f <|
  consChunk 288 0x8000000000000000003c061680000000000376d23ce7085a800000000000732933cd75a9 <|
  0x800000000000069cf5bdcbdc80000000000006af9f8aaadd8000000000000000001f12f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `13` pass. -/
theorem node0013_first : firstCheck 13 node0013 = true := by
  cega

/-- The fields `13` to `24` of the node `13` pass. -/
theorem node0013_second : fieldsCheck 13 12 13 node0013 = true := by
  cega

/-- The stored value of the node `14`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0014 : ℕ :=
  consChunk 288 0x8000000000000000c9e552548000000000000000ce5b63a37fffffffffffffff44202694 <|
  consChunk 288 0x8000000000000000b1b97f327fffffffffffffff4b9dbe1c7fffffffffffffff43bf3ffe <|
  consChunk 288 0x7fffffffffffffff5684b381800000000000000039aed9727fffffffffffffff5761e476 <|
  consChunk 288 0x80000000000000006ca4d99d7fffffffffffffff731a8e7d8000000000000000a4f53e11 <|
  consChunk 288 0x7fffffffffffffff872453ee80000000000000007ef12e9b80000000000000008668c828 <|
  consChunk 288 0x7fffffffffffffff60d4ae5e800000000000000014f47a7c7fffffffffffffff86430b03 <|
  consChunk 288 0x8000000000000000914b0be2800000000000000075dfb39e8000000000000000458f552d <|
  consChunk 288 0x7fffffffffffffffd072a4a780000000000000008f3ec08b7fffffffffffffffcafec7e7 <|
  consChunk 288 0x8000000000095f51a162fa56800000000007c6aaa8dd7da37fffffffffffffff7b74b5bb <|
  consChunk 288 0x8000000000074c61b93d81df800000000007efc2e27bbe8980000000000928fdc8c89404 <|
  consChunk 288 0x800000000000bea9f289823c80000000000662cd6cdcf4ab80000000000717c27f53b663 <|
  consChunk 288 0x800000000004764449cb967c8000000000061ca08a6f10f5800000000006746c29130086 <|
  consChunk 288 0x800000000003a01fa198b8838000000000040f2523977e50800000000002a6786b76595c <|
  consChunk 288 0x800000000000197d65419ab680000000000354a7483bd989800000000003482a3bf1f2a7 <|
  consChunk 288 0x8000000000031f1b4da32c4180000000000116bced061534800000000005b16ab7a37f1e <|
  consChunk 288 0x8000000000049cb577e57a5d800000000000a1a7f9f5047a800000000004be9be8b022d5 <|
  consChunk 288 0x800000000000000000458b62800000000003f2b31644b1ff8000000000008235ef3d27b4 <|
  0x80000000000006c5fe4cc6b280000000000006da123c719480000000000000000021760e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `14` pass. -/
theorem node0014_first : firstCheck 14 node0014 = true := by
  cega

/-- The fields `13` to `24` of the node `14` pass. -/
theorem node0014_second : fieldsCheck 13 12 14 node0014 = true := by
  cega

/-- The stored value of the node `15`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0015 : ℕ :=
  consChunk 288 0x8000000000000000e773006e8000000000000000ec9e5a1d7fffffffffffffff288bc72b <|
  consChunk 288 0x8000000000000000cb83f9e37fffffffffffffff3159a8a77fffffffffffffff2841c15b <|
  consChunk 288 0x7fffffffffffffff3e23dda0800000000000000042009ddc7fffffffffffffff3f0247f6 <|
  consChunk 288 0x80000000000000007c18c6ce7fffffffffffffff5f0f5dac8000000000000000bc900911 <|
  consChunk 288 0x7fffffffffffffff7633ab6f8000000000000000913ba13f8000000000000000995d0ba3 <|
  consChunk 288 0x7fffffffffffffff4a89378e800000000000000017a639847fffffffffffffff75106020 <|
  consChunk 288 0x8000000000000000a59013b3800000000000000086133ac380000000000000004f658f88 <|
  consChunk 288 0x7fffffffffffffffca31c1b98000000000000000a2f80ce87fffffffffffffffc3f31867 <|
  consChunk 288 0x80000000000abea7c43544dc800000000008eadfc5e708907fffffffffffffff69593c84 <|
  consChunk 288 0x8000000000085982c4a74cff800000000009164f4c2446ac80000000000a7edcf95b6957 <|
  consChunk 288 0x800000000000d990c983b3418000000000074aa93a4442e68000000000081b647bc715ef <|
  consChunk 288 0x80000000000513150ee5e038800000000006f6048a2aeeb98000000000075c6c5200b501 <|
  consChunk 288 0x80000000000423726a27c7618000000000049b4633371b9080000000000303ac0d276c40 <|
  consChunk 288 0x8000000000001c3dcd7f7531800000000003c8608969f8b9800000000003b80ebea03468 <|
  consChunk 288 0x8000000000038561002f1cfa8000000000013cb6da3caa8280000000000673a11ab83cd1 <|
  consChunk 288 0x800000000005349d31f48167800000000000b4f3a53fce7b8000000000055f41329acde7 <|
  consChunk 288 0x8000000000000000004fbfec80000000000472988af22e56800000000000917a2352bb09 <|
  0x80000000000006fd25ffe0e38000000000000712c8204dff80000000000000000023d8f5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `15` pass. -/
theorem node0015_first : firstCheck 15 node0015 = true := by
  cega

/-- The fields `13` to `24` of the node `15` pass. -/
theorem node0015_second : fieldsCheck 13 12 15 node0015 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
