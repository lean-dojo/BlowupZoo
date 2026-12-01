/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0627
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5112` to `5119` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5112` to `5119`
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

* `node5112` to `node5119`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5112_first`, `_second` to `node5119_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5112`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5112 : ℕ :=
  consChunk 288 0x80000000000001aa299fe5d380000000000006b8c5051e7e7ffffffffffff7eef65d6efe <|
  consChunk 288 0x80000000000000d30b69c0b27ffffffffffffe412f7a319c7ffffffffffffe4516b220e6 <|
  consChunk 288 0x7fffffffffffff8c98cb9171800000000000005e88f19d1c7ffffffffffffedeb0bdda31 <|
  consChunk 288 0x800000000000004ed58707c67fffffffffffffe8eeddcf1980000000000000cdd819a160 <|
  consChunk 288 0x80000000000000005c14b54e7fffffffffffffc02d52a20180000000000000859e93b69b <|
  consChunk 288 0x7fffffffffffffc68fd3b2208000000000000061b00452468000000000000000fdb32f8a <|
  consChunk 288 0x800000000000000899ea11b87ffffffffffffff8d47846937fffffffffffffd458dadaaf <|
  consChunk 288 0x7ffffffffffffffded8c1dc07ffffffffffffff84957f9dd7fffffffffffffb2e41967b0 <|
  consChunk 288 0x800000000031a8a4a2136b31800000000486032e938b94c8800000000000000f6851e025 <|
  consChunk 288 0x80000000000468ff8701de0f8000000000037872a58596fb8000000000095788a7e03146 <|
  consChunk 288 0x80000000000189367955c3d7800000000003e60e4a9f80c880000000000143386806449b <|
  consChunk 288 0x800000000000c755e23cd1a8800000000001ce7232fcf2b18000000000007e5366285572 <|
  consChunk 288 0x80000000000019f69e364ffc800000000001b624412afba580000000000075ee5cfc8ab4 <|
  consChunk 288 0x8000000000007d44ae9734bc800000000000169022c1f4658000000000011ab106c985b6 <|
  consChunk 288 0x800000000000d1e8278d8887800000000000142fc4217ae5800000000000c6c3356fceb9 <|
  consChunk 288 0x8000000000001757d23291f480000000000092222077e0f98000000000001f2d5f83e516 <|
  consChunk 288 0x80000000000000c5837bb2678000000000004fecc079dc2680000000000049deea5883af <|
  0x8000000000010da04179d501800000000000d8a0cc1e41d38000000000000000a3eeef72

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5112` pass. -/
theorem node5112_first : firstCheck 5112 node5112 = true := by
  cega

/-- The fields `13` to `24` of the node `5112` pass. -/
theorem node5112_second : fieldsCheck 13 12 5112 node5112 = true := by
  cega

/-- The stored value of the node `5113`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5113 : ℕ :=
  consChunk 288 0x800000000000019e90a7056b8000000000000689a8a936207ffffffffffff8212ddcb27e <|
  consChunk 288 0x80000000000000cd5d6e4ef17ffffffffffffe4d560271ff7ffffffffffffe510bf0316a <|
  consChunk 288 0x7fffffffffffff8fc079408c800000000000005c265655f97ffffffffffffee698c75305 <|
  consChunk 288 0x800000000000004d05c519497fffffffffffffe9c28af7cf80000000000000c856d5e5b9 <|
  consChunk 288 0x800000000000000087229f657fffffffffffffc1d6e41bb58000000000000081fae7cec9 <|
  consChunk 288 0x7fffffffffffffc82ae4e3ae800000000000005f3fdf0e348000000000000000c11ecd66 <|
  consChunk 288 0x8000000000000008906883b77ffffffffffffff8de43e29d7fffffffffffffd58579066f <|
  consChunk 288 0x7ffffffffffffffe21d2f70f7ffffffffffffff85db261d07fffffffffffffb4d276a203 <|
  consChunk 288 0x8000000000314c7625b290bd80000000047ef931bde4805d800000000000000f0a20c767 <|
  consChunk 288 0x800000000004404d7447a6838000000000036dec37d9f429800000000008ffbc00dde6e0 <|
  consChunk 288 0x8000000000017e80b88c05b5800000000003c45db45bc00c8000000000013d7f87159d51 <|
  consChunk 288 0x800000000000c1a527a96a5c800000000001be8f35b7e1608000000000007c190ba9d3be <|
  consChunk 288 0x800000000000194b78d78d24800000000001a710ec4204c38000000000007178698dd421 <|
  consChunk 288 0x8000000000007a306fef1e9b80000000000015756fecf63480000000000112d8c6e7bdd2 <|
  consChunk 288 0x800000000000cc68dad4578a80000000000013b3f109ac73800000000000bfb2e8abab53 <|
  consChunk 288 0x8000000000001607c2b367248000000000008e59d88ea1298000000000001e9b2531e877 <|
  consChunk 288 0x80000000000000c032ff9f3c8000000000004cd511033aa7800000000000481d68d3a8b5 <|
  0x8000000000010d0ed457e8e4800000000000d6e096a69e3e8000000000000000a2b74b4f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5113` pass. -/
theorem node5113_first : firstCheck 5113 node5113 = true := by
  cega

/-- The fields `13` to `24` of the node `5113` pass. -/
theorem node5113_second : fieldsCheck 13 12 5113 node5113 = true := by
  cega

/-- The stored value of the node `5114`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5114 : ℕ :=
  consChunk 288 0x8000000000000193541ef20d800000000000065c0c8b64617ffffffffffff851f27857b2 <|
  consChunk 288 0x80000000000000c7df27aafa7ffffffffffffe591ba83b437ffffffffffffe5c9f006fda <|
  consChunk 288 0x7fffffffffffff92ccc17bc38000000000000059d7e762727ffffffffffffeee427bf989 <|
  consChunk 288 0x800000000000004b41a651bc7fffffffffffffea8b5d91e480000000000000c2ffe78457 <|
  consChunk 288 0x8000000000000000acb702cd7fffffffffffffc373e8c06c800000000000007e72f815c5 <|
  consChunk 288 0x7fffffffffffffc9b9fb8f81800000000000005ce09d9ee280000000000000008816d53d <|
  consChunk 288 0x800000000000000884c777027ffffffffffffff8eb5e1f6c7fffffffffffffd6a9243ea3 <|
  consChunk 288 0x7ffffffffffffffe51b773e17ffffffffffffff872a5fa4e7fffffffffffffb6b4171f66 <|
  consChunk 288 0x800000000030eff436e65eef800000000477f6fa5adad681800000000000000eadd0483a <|
  consChunk 288 0x80000000000418f0bdca047e80000000000363763d28aa8a800000000008aaf3efb1d282 <|
  consChunk 288 0x800000000001741f2a0e0fe2800000000003a3b9ccef711a80000000000137e68794b66e <|
  consChunk 288 0x800000000000bc1feb4280a6800000000001af21b40b181380000000000079ed6dd9eabf <|
  consChunk 288 0x80000000000018a46afd2c3e800000000001987692c081e38000000000006d2626a85af4 <|
  consChunk 288 0x80000000000077266dd8fcce8000000000001468a03aeb158000000000010b32f5044b19 <|
  consChunk 288 0x800000000000c7058ff8035b800000000000133afa3d4a2d800000000000b8dd45f7f015 <|
  consChunk 288 0x80000000000014ca8dac694f8000000000008aa10ce639ec8000000000001e09bf3cf5da <|
  consChunk 288 0x80000000000000bb0cca310b80000000000049dc8928699c80000000000046610328a6b5 <|
  0x8000000000010c7d832336d7800000000000d526cb7723f68000000000000000a182f671

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5114` pass. -/
theorem node5114_first : firstCheck 5114 node5114 = true := by
  cega

/-- The fields `13` to `24` of the node `5114` pass. -/
theorem node5114_second : fieldsCheck 13 12 5114 node5114 = true := by
  cega

/-- The stored value of the node `5115`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5115 : ℕ :=
  consChunk 288 0x80000000000001886f2846eb800000000000062fe160be577ffffffffffff8815252e16b <|
  consChunk 288 0x80000000000000c28da5c2a27ffffffffffffe64852906937ffffffffffffe67d4bea2bd <|
  consChunk 288 0x7fffffffffffff95bfaf79ee80000000000000579c7dc2217ffffffffffffef5b1177af2 <|
  consChunk 288 0x8000000000000049885f3c457fffffffffffffeb4a93400280000000000000bdd10176e5 <|
  consChunk 288 0x8000000000000000cda962107fffffffffffffc504c7c642800000000000007b0541b0e2 <|
  consChunk 288 0x7fffffffffffffcb3ddb0e22800000000000005a916ca31c800000000000000052b08db4 <|
  consChunk 288 0x800000000000000876f7f7687ffffffffffffff8fb33243e7fffffffffffffd7c4221993 <|
  consChunk 288 0x7ffffffffffffffe7d8bb0d37ffffffffffffff887ecfdbf7fffffffffffffb8898d39fc <|
  consChunk 288 0x8000000000309355ca8674f5800000000470fbc7667bc33e800000000000000e537f7e39 <|
  consChunk 288 0x800000000003f2f9efa1db64800000000003591609ec779680000000000859463feea550 <|
  consChunk 288 0x8000000000016a0bcec3bd77800000000003842f65573409800000000001326ac1159427 <|
  consChunk 288 0x800000000000b6be99fb9b97800000000001a0333a1dc5ab80000000000077cdd1d9e14d <|
  consChunk 288 0x80000000000018014b864f788000000000018a58743ebce780000000000068f8c9b75e17 <|
  consChunk 288 0x8000000000007428f432249680000000000013692736ec6180000000000103b9946e7577 <|
  consChunk 288 0x800000000000c1bb8489d80280000000000012c4c0838d28800000000000b242de954deb <|
  consChunk 288 0x800000000000139f15570d0680000000000086f92b63215e8000000000001d79ac94fa89 <|
  consChunk 288 0x80000000000000b60f5b85a980000000000047017ba6a90480000000000044a995b1b58b <|
  0x8000000000010bec4bfa80cf800000000000d3733e31ea308000000000000000a051ed79

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5115` pass. -/
theorem node5115_first : firstCheck 5115 node5115 = true := by
  cega

/-- The fields `13` to `24` of the node `5115` pass. -/
theorem node5115_second : fieldsCheck 13 12 5115 node5115 = true := by
  cega

/-- The stored value of the node `5116`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5116 : ℕ :=
  consChunk 288 0x800000000000017ddd505b118000000000000605189b1bee7ffffffffffff8af5ac00458 <|
  consChunk 288 0x80000000000000bd663db7d17ffffffffffffe6f96e6c4417ffffffffffffe72b1b03e29 <|
  consChunk 288 0x7fffffffffffff989b1487a280000000000000557307b68f7ffffffffffffefce794ee98 <|
  consChunk 288 0x8000000000000047d93dd0ea7fffffffffffffec01427db480000000000000b8c8058ae2 <|
  consChunk 288 0x8000000000000000eab74c467fffffffffffffc689e4b20c8000000000000077b060eb9d <|
  consChunk 288 0x7fffffffffffffccb7325ffe8000000000000058518b4a5c800000000000000020f6742d <|
  consChunk 288 0x800000000000000866f3b7e17ffffffffffffff90d3e7cd47fffffffffffffd8d6b5905b <|
  consChunk 288 0x7ffffffffffffffea59ccad57ffffffffffffff89d4c9e097fffffffffffffba535df074 <|
  consChunk 288 0x80000000003036d5f1014e3980000000046a06dc35545f50800000000000000dfb482048 <|
  consChunk 288 0x800000000003ce789377420e8000000000034ed3930f64f18000000000080ac7bd849d84 <|
  consChunk 288 0x80000000000160413ac9b33180000000000365ca3ceb7a108000000000012d0b5b3fb1df <|
  consChunk 288 0x800000000000b17a792fb2b380000000000191cca56c0cf480000000000075b86eb4b406 <|
  consChunk 288 0x8000000000001761ef11f9728000000000017cb96ca9fcc980000000000064f185eb3b25 <|
  consChunk 288 0x800000000000713a2b7c209d800000000000127683f16e6c800000000000fc673f581f81 <|
  consChunk 288 0x800000000000bc883b3a0fe08000000000001251253b34b6800000000000abe422eebc85 <|
  consChunk 288 0x8000000000001284476e95118000000000008363833ec5d48000000000001ceb68efff81 <|
  consChunk 288 0x80000000000000b1394314fb80000000000044424f47b98c80000000000042f7032023c0 <|
  0x8000000000010b5b221ed328800000000000d1c5ba1eb18b80000000000000009f243444

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5116` pass. -/
theorem node5116_first : firstCheck 5116 node5116 = true := by
  cega

/-- The fields `13` to `24` of the node `5116` pass. -/
theorem node5116_second : fieldsCheck 13 12 5116 node5116 = true := by
  cega

/-- The stored value of the node `5117`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5117 : ℕ :=
  consChunk 288 0x80000000000001739ad4e21280000000000005dba4a919f77ffffffffffff8dc18084818 <|
  consChunk 288 0x80000000000000b866bec56e7ffffffffffffe7a54aef2107ffffffffffffe7d39c8a7fe <|
  consChunk 288 0x7fffffffffffff9b605b831280000000000000535a9a7e187fffffffffffff03e87f3615 <|
  consChunk 288 0x800000000000004633bcbd767fffffffffffffecb039d8ff80000000000000b3e32b9ec5 <|
  consChunk 288 0x8000000000000001046c89457fffffffffffffc803a0d7fc8000000000000074732c3573 <|
  consChunk 288 0x7fffffffffffffce268af41d800000000000005620584b767ffffffffffffffff2dd73f7 <|
  consChunk 288 0x800000000000000854c6c33c7ffffffffffffff9211b19967fffffffffffffd9e1207bad <|
  consChunk 288 0x7ffffffffffffffeca2f88ec7ffffffffffffff8b29e52837fffffffffffffbc11f7c6e2 <|
  consChunk 288 0x80000000002fdaa8d036fa1f80000000046317aee91de90b800000000000000da536c8af <|
  consChunk 288 0x800000000003ab75009a9a6480000000000344b775023005800000000007bf813c0873cb <|
  consChunk 288 0x80000000000156bb24241ae9800000000003489057fcf21f80000000000127c91c327896 <|
  consChunk 288 0x800000000000ac4ed8c8e55a80000000000183f3615c350f80000000000073aca4f8dbdd <|
  consChunk 288 0x80000000000016c62d0f298a8000000000016f9a69dc690c80000000000061110519a3b9 <|
  consChunk 288 0x8000000000006e5ba37dd7a4800000000000119033c83dd3800000000000f538122698ff <|
  consChunk 288 0x800000000000b769f8855f0080000000000011e00d9a91e8800000000000a5c0d8b7957c <|
  consChunk 288 0x80000000000011792126e2858000000000007fe0fd961a6f8000000000001c5f4e3f473d <|
  consChunk 288 0x80000000000000ac891f01cf800000000000419d95645f8280000000000041494737ffcd <|
  0x8000000000010aca08a72f10800000000000d01e1f78d9dd80000000000000009df9bfa0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5117` pass. -/
theorem node5117_first : firstCheck 5117 node5117 = true := by
  cega

/-- The fields `13` to `24` of the node `5117` pass. -/
theorem node5117_second : fieldsCheck 13 12 5117 node5117 = true := by
  cega

/-- The stored value of the node `5118`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5118 : ℕ :=
  consChunk 288 0x8000000000000169a4c80e9280000000000005b3791cbb087ffffffffffff907954c9767 <|
  consChunk 288 0x80000000000000b38d9030167ffffffffffffe84c19ad8b07ffffffffffffe877045de98 <|
  consChunk 288 0x7fffffffffffff9e107086c48000000000000051527d3bc57fffffffffffff0ab5d5693f <|
  consChunk 288 0x8000000000000044978d8d8d7fffffffffffffed57edb8bc80000000000000af2118f555 <|
  consChunk 288 0x80000000000000011b1558be7fffffffffffffc9725c6d6a80000000000000714cc4337a <|
  consChunk 288 0x7fffffffffffffcf8c3f02128000000000000053fd58f7837fffffffffffffffc83f419b <|
  consChunk 288 0x80000000000000084094ac597ffffffffffffff9368d1ff17fffffffffffffdae3a4b268 <|
  consChunk 288 0x7ffffffffffffffeeb7e270b7ffffffffffffff8c7d4dc977fffffffffffffbdc5adf53b <|
  consChunk 288 0x80000000002f7ef1f7d00bb880000000045c2e0b645a916c800000000000000d51461bdc <|
  consChunk 288 0x80000000000389ec16eb6bc08000000000033ac8cc94f7ec8000000000077767e77634bc <|
  consChunk 288 0x8000000000014d76b4ec1f568000000000032c7ed88241d080000000000122a5d5180597 <|
  consChunk 288 0x800000000000a739c8cecb3180000000000176a787ae8ee580000000000071aaef5d9a22 <|
  consChunk 288 0x800000000000162de4062d1580000000000162f965d880d78000000000005d570617f1b9 <|
  consChunk 288 0x8000000000006b8e01cd34c280000000000010b5a861fa93800000000000ee2a3bde0005 <|
  consChunk 288 0x800000000000b260105003da800000000000117165001aef8000000000009fd7c030b3af <|
  consChunk 288 0x800000000000107cb36537458000000000007c71ed44c5298000000000001bd57f50878c <|
  consChunk 288 0x80000000000000a7fd9b73498000000000003f1218db7a078000000000003fa0821fafae <|
  0x8000000000010a39351cf71a800000000000ce7c7bd5890a80000000000000009cd262b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5118` pass. -/
theorem node5118_first : firstCheck 5118 node5118 = true := by
  cega

/-- The fields `13` to `24` of the node `5118` pass. -/
theorem node5118_second : fieldsCheck 13 12 5118 node5118 = true := by
  cega

/-- The stored value of the node `5119`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5119 : ℕ :=
  consChunk 288 0x800000000000015ff90db9f0800000000000058c8aaf50987ffffffffffff931dc905245 <|
  consChunk 288 0x80000000000000aed9b206107ffffffffffffe8ee00fa6eb7ffffffffffffe9157ad1a66 <|
  consChunk 288 0x7fffffffffffffa0abc1be6b800000000000004f5a2abb2d7fffffffffffff1151091e1c <|
  consChunk 288 0x80000000000000430497a68f7fffffffffffffedf878697480000000000000aa80e2b657 <|
  consChunk 288 0x80000000000000012ebd9cc97fffffffffffffcad676fb92800000000000006e3c958704 <|
  consChunk 288 0x7fffffffffffffd0e8796dc38000000000000051e838f5787fffffffffffffffa0daf42b <|
  consChunk 288 0x80000000000000082a98391b7ffffffffffffff94d8377a07fffffffffffffdbde8493a5 <|
  consChunk 288 0x7fffffffffffffff09b7c42f7ffffffffffffff8dcfc04377fffffffffffffbf6eb8dbb2 <|
  consChunk 288 0x80000000002f23be3a22b9d48000000004554a233f856e80800000000000000cff5dd719 <|
  consChunk 288 0x80000000000369cdb351e657800000000003310b604ddb51800000000007325a5871620d <|
  consChunk 288 0x800000000001447290e417df8000000000031188ef7a3fb18000000000011da390888312 <|
  consChunk 288 0x800000000000a23c2e593b8580000000000169e33d6c359b8000000000006fb49056ae81 <|
  consChunk 288 0x8000000000001598fc4c81ca80000000000156d11571a61780000000000059c233443189 <|
  consChunk 288 0x80000000000068d0e484f8098000000000000fe6427d4acd800000000000e73e16fe759c <|
  consChunk 288 0x800000000000ad6af504fa5680000000000011051dfa0cda8000000000009a2678bc989c <|
  consChunk 288 0x8000000000000f8e259aac688000000000007915ffbf73af8000000000001b4ddf7cf280 <|
  consChunk 288 0x80000000000000a39571f6698000000000003c9ee23bcdb28000000000003dfcfa46c6d8 <|
  0x80000000000109a89d999aa1800000000000cce0ae7197a980000000000000009bae14a3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5119` pass. -/
theorem node5119_first : firstCheck 5119 node5119 = true := by
  cega

/-- The fields `13` to `24` of the node `5119` pass. -/
theorem node5119_second : fieldsCheck 13 12 5119 node5119 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
