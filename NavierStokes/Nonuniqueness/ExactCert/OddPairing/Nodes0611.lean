/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0599
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4888` to `4895` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4888` to `4895`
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

* `node4888` to `node4895`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4888_first`, `_second` to `node4895_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4888`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4888 : ℕ :=
  consChunk 288 0x7ffffffffffb13f2ab9694457ffffffffff795fed2c9f1e3800000000005c4baa279e91b <|
  consChunk 288 0x7ffffffffffdecb4790a4c63800000000003176207ea52f7800000000003363466cf5658 <|
  consChunk 288 0x800000000001576ba8fe00a37fffffffffff5a23037ce2f5800000000001cc0be881cced <|
  consChunk 288 0x7fffffffffffaea9e6fc00e2800000000000d9453d1705617ffffffffffef2cea7f1c249 <|
  consChunk 288 0x8000000000008e10cfed5aaf80000000000069d7915804497fffffffffff6ac4f83f47eb <|
  consChunk 288 0x8000000000002487aa82fd837fffffffffff82f2a9fc7d517ffffffffffff26f408813e9 <|
  consChunk 288 0x8000000000000f95403e60897fffffffffffac5f0b51d400800000000000483b83f3a81b <|
  consChunk 288 0x80000000000038d9c134c4468000000000001171a2f91d408000000000005887c3f5ba9b <|
  consChunk 288 0x8000003b36f9a1bb90b95b40800000176dcf646bd41958e87ffffffffffffa3a8693b73c <|
  consChunk 288 0x8000000829017a720e5c0c4e800000099c71a7563dddbc188000001793417f3840a1ffd4 <|
  consChunk 288 0x800000008209b36a63f635088000000278547ac39825b2498000000489abc1443db2544c <|
  consChunk 288 0x800000008f371924eeb199b080000000f42ed7b3d5a1a05380000001da09ebd076e90ef9 <|
  consChunk 288 0x800000002e29717cdfe40b8f800000004dbc8c4d977223e68000000035e1310c656570fd <|
  consChunk 288 0x80000000406923dd718e2cb580000000002ce4d11425390a8000000036b7a26b28f4e022 <|
  consChunk 288 0x800000001227debcc05308fc800000001625deec5b71fd40800000000861fe3897a9ebbf <|
  consChunk 288 0x8000000000b23d06794ad72f800000001d5873aa16c67d0d8000000000a4a25898357db3 <|
  consChunk 288 0x8000000000001dd37e21cde880000000002ca6550ba55b2f800000000d6e559a9f7b988e <|
  0x800000000032fa71894f71068000000000312679e60b283980000000000000054321da77

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4888` pass. -/
theorem node4888_first : firstCheck 4888 node4888 = true := by
  cega

/-- The fields `13` to `24` of the node `4888` pass. -/
theorem node4888_second : fieldsCheck 13 12 4888 node4888 = true := by
  cega

/-- The stored value of the node `4889`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4889 : ℕ :=
  consChunk 288 0x7ffffffffffadece6ff5b95b7ffffffffff73e43cff94d65800000000005fe28f2a1e340 <|
  consChunk 288 0x7ffffffffffdd5e81cf9ddcd80000000000337c9146f7ed5800000000003583c7aa29d1a <|
  consChunk 288 0x80000000000166115c45518d7fffffffffff52a1e7b1dbee800000000001de3dc58e9c95 <|
  consChunk 288 0x7fffffffffffaac336537e2c800000000000e1e37805d9a07ffffffffffee7be83c7b3fb <|
  consChunk 288 0x80000000000093872f3c1c1f8000000000006e49386a70737fffffffffff6456025ce487 <|
  consChunk 288 0x800000000000265493e1f96a7fffffffffff7da236778cf67ffffffffffff1c80302783b <|
  consChunk 288 0x800000000000106cc4ca74cc7fffffffffffa8f0aad1845b8000000000004b2c3edb11a4 <|
  consChunk 288 0x8000000000003b5eb1368e09800000000000122534da247d8000000000005c1b01631445 <|
  consChunk 288 0x8000003dce6072dcad4230c08000001881eaa47cfac761987ffffffffffffa4398f22beb <|
  consChunk 288 0x800000088052b59640f3ea3280000009fbba373955066df08000001875c6b180a0759738 <|
  consChunk 288 0x80000000872f9a1efe0184108000000293192ca6a933e59180000004b3cd3967c711883f <|
  consChunk 288 0x8000000095b613e207a149ca80000000fd956c66f94bc9d280000001ec0e9df1a4c66344 <|
  consChunk 288 0x800000002fdeb59b87f290b580000000506bba93df702e95800000003777735667bb7969 <|
  consChunk 288 0x8000000042ec3bb790a6651c80000000002ec3f4564aa01280000000394eca3dabc5d472 <|
  consChunk 288 0x8000000012eaa950c454665b8000000016e3862154c8723580000000089756da373e2cd2 <|
  consChunk 288 0x8000000000ba1e0d62a67a62800000001ea907de87d8d3d78000000000ab74963fb089b4 <|
  consChunk 288 0x8000000000001eb70f186b7d80000000002e556af71bfd9b800000000dc665e6cb3dc872 <|
  0x8000000000344f73bce278c78000000000326ff847762e8d80000000000000055a6f4b06

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4889` pass. -/
theorem node4889_first : firstCheck 4889 node4889 = true := by
  cega

/-- The fields `13` to `24` of the node `4889` pass. -/
theorem node4889_second : fieldsCheck 13 12 4889 node4889 = true := by
  cega

/-- The stored value of the node `4890`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4890 : ℕ :=
  consChunk 288 0x7ffffffffffaa821f50d5c5e7ffffffffff6e392fa0d2dd180000000000639d03e634f05 <|
  consChunk 288 0x7ffffffffffdbe7a93eca728800000000003593bccf8739f8000000000037b44b3046ff1 <|
  consChunk 288 0x8000000000017525e6846b727fffffffffff4ae7da61b36e800000000001f106efc321b2 <|
  consChunk 288 0x7fffffffffffa6c7e4a1978d800000000000ead07a053d7f7ffffffffffedc5ccd6d9eeb <|
  consChunk 288 0x800000000000992ebcb7337580000000000072dae0ca27617fffffffffff5dba9f31c053 <|
  consChunk 288 0x800000000000282d279f03347fffffffffff782859ef85047ffffffffffff119f1f51e3a <|
  consChunk 288 0x800000000000114d80407e897fffffffffffa56848df5f6d8000000000004e3018b8f5c5 <|
  consChunk 288 0x8000000000003df1c4aa490280000000000012db4c4309d08000000000005fce0f397a0f <|
  consChunk 288 0x8000004074c28d66cc2bb940800000199f70b229806161a47ffffffffffffa4b1680f90a <|
  consChunk 288 0x80000008d94cf76959e162c88000000a5c55e71de7018740800000195aec1d5c86286270 <|
  consChunk 288 0x800000008c6013ce4bb123de80000002ae746d4348efe9f880000004de506578b1d02d6e <|
  consChunk 288 0x800000009c5d39bc970a058d800000010722f2be15113b7580000001fe46ed691de70c94 <|
  consChunk 288 0x800000003197cb15a8cd111e800000005323d8825c8061518000000039066dd4e5eae178 <|
  consChunk 288 0x800000004574ed45ee4f04a8800000000030c764c97d8a7f800000003bf9f3323b219ac7 <|
  consChunk 288 0x8000000013b3c75d2b724a1d8000000017a2217af9f60f928000000008cb68026d1c702f <|
  consChunk 288 0x8000000000c24f736f20b565800000001ffe826ff92176d18000000000b292b30f2b1ce0 <|
  consChunk 288 0x8000000000001fa210febb4480000000003003fc207ab956800000000e1ed65a1104d16a <|
  0x800000000035a24fa58336ab800000000033b67fa2706e06800000000000000571cfc668

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4890` pass. -/
theorem node4890_first : firstCheck 4890 node4890 = true := by
  cega

/-- The fields `13` to `24` of the node `4890` pass. -/
theorem node4890_second : fieldsCheck 13 12 4890 node4890 = true := by
  cega

/-- The stored value of the node `4891`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4891 : ℕ :=
  consChunk 288 0x7ffffffffffa7005f7ad7bf97ffffffffff6860edb1391d380000000000677a11bbe05d5 <|
  consChunk 288 0x7ffffffffffda67730ecfc078000000000037bace0f58d798000000000039f3d64a99582 <|
  consChunk 288 0x80000000000184a226a074957fffffffffff42f90a313f9b80000000000204608f6bb515 <|
  consChunk 288 0x7fffffffffffa2bb47031a6b800000000000f408fa45a8297ffffffffffed0ae16bc97d6 <|
  consChunk 288 0x8000000000009f05c391e62a800000000000778a38ce5ebc7fffffffffff56f55b89e0ba <|
  consChunk 288 0x8000000000002a1032ccca7d7fffffffffff7287f396a6ea7ffffffffffff064c22e1cd0 <|
  consChunk 288 0x8000000000001237630984f97fffffffffffa1c6a4968aab80000000000051457622eb76 <|
  consChunk 288 0x8000000000004091e56a05548000000000001393b6e8b9c1800000000000639f03b1c39f <|
  consChunk 288 0x80000043289c151e5ecb0d908000001ac5ef641a3a529d2c7ffffffffffffa511ad0b851 <|
  consChunk 288 0x8000000933ba27e28da1aa328000000abe038a87634556808000001a4213ebbd59b62ccc <|
  consChunk 288 0x800000009196ff7a6afe930c80000002ca56cf51f1617ac580000005091672c6b1d08467 <|
  consChunk 288 0x80000000a328ad78fa5c807b8000000110d18576495431e68000000210a603be94286d1d <|
  consChunk 288 0x80000000335366a7b187f7c38000000055e355e79db08c20800000003a8c6be7fbf0b0fc <|
  consChunk 288 0x80000000480139e41168947e800000000032f247463e1c1d800000003eb7d3c4aa192ab2 <|
  consChunk 288 0x80000000148305cdf10e18aa800000001861195f69e524678000000008fe050c60ae78b7 <|
  consChunk 288 0x8000000000cacf9cd7d3714a800000002157c66cd24582f78000000000b9ff0adb4ed7c5 <|
  consChunk 288 0x8000000000002094a4b12df3800000000031acffc5c32d20800000000e777d39a20dfaa3 <|
  0x800000000036f1ab3624231a800000000034f97ea86626dd800000000000000589407119

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4891` pass. -/
theorem node4891_first : firstCheck 4891 node4891 = true := by
  cega

/-- The fields `13` to `24` of the node `4891` pass. -/
theorem node4891_second : fieldsCheck 13 12 4891 node4891 = true := by
  cega

/-- The stored value of the node `4892`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4892 : ℕ :=
  consChunk 288 0x7ffffffffffa3696eee1c3797ffffffffff625e061960fd1800000000006b78806015d03 <|
  consChunk 288 0x7ffffffffffd8deae3bd10ed8000000000039f0caebfbfc6800000000003c41475bab377 <|
  consChunk 288 0x800000000001947dee2fea507fffffffffff3ada396ca0ed800000000002184282ffc74d <|
  consChunk 288 0x7fffffffffff9ea10555d85e800000000000fd89089ade587ffffffffffec4b7b2dacbb4 <|
  consChunk 288 0x800000000000a50a231707d38000000000007c549b6e9c557fffffffffff5009254d168d <|
  consChunk 288 0x8000000000002bfc68cf76e87fffffffffff6cc449a6317d7fffffffffffefa8276ff9f4 <|
  consChunk 288 0x800000000000132a594f59847fffffffffff9e0cb07dd340800000000000546a848ba291 <|
  consChunk 288 0x800000000000433ddfe21c4a800000000000144e351a37af800000000000678ba4bb8b98 <|
  consChunk 288 0x80000045e8405446c7590bb08000001bf4e1dd74c7baf8707ffffffffffffa55c8aca155 <|
  consChunk 288 0x800000098f5f28eb1bbe16028000000b207cb08c3e74d1428000001b2a94632512016608 <|
  consChunk 288 0x8000000096cff9db8a84a36080000002e6af4a433e29622e8000000533fe6b9f4617d9a9 <|
  consChunk 288 0x80000000aa142be87c429e9a800000011a9ab8ba0535eaf480000002231e21bebeb7360a <|
  consChunk 288 0x800000003510263e8d0e0dcd8000000058a881f8bc2170ac800000003c07af85e4527ced <|
  consChunk 288 0x800000004a8f04273d2775788000000000354816c8cc08a9800000004186f2e3779ca5f8 <|
  consChunk 288 0x800000001558251ae89b937c80000000191fcc763d1e20f780000000092f01e01d0916c1 <|
  consChunk 288 0x8000000000d39be77958d1088000000022b3a3714d2b4d008000000000c1bbed3a11ddb9 <|
  consChunk 288 0x800000000000218ee781b0548000000000334b71bcb9ca7c800000000ed02d6866ecebbb <|
  0x8000000000383cf27cc8216380000000003638653e8cb3a68000000000000005a0be50d8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4892` pass. -/
theorem node4892_first : firstCheck 4892 node4892 = true := by
  cega

/-- The fields `13` to `24` of the node `4892` pass. -/
theorem node4892_second : fieldsCheck 13 12 4892 node4892 = true := by
  cega

/-- The stored value of the node `4893`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4893 : ℕ :=
  consChunk 288 0x7ffffffffff9fbf5281cf8ec7ffffffffff5c3372094d50c800000000006f96d2db555cf <|
  consChunk 288 0x7ffffffffffd74e444b4fba7800000000003c3492eef3319800000000003e9b5490fedcc <|
  consChunk 288 0x800000000001a4aff9f3a35a7fffffffffff3290c11740358000000000022ca352086e20 <|
  consChunk 288 0x7fffffffffff9a7d1a3fba2f800000000001074c07a2c5517ffffffffffeb87fbda865e6 <|
  consChunk 288 0x800000000000ab3949c15c4380000000000081370e0ab0eb7fffffffffff48f94f771989 <|
  consChunk 288 0x8000000000002df0638997fd7fffffffffff66e10b7360417fffffffffffeee3d57f8238 <|
  consChunk 288 0x80000000000014264a7f3fdd7fffffffffff9a3b96455994800000000000579d38c78c6f <|
  consChunk 288 0x80000000000045f461910003800000000000150a785430998000000000006b91668d4c3f <|
  consChunk 288 0x80000048b1d96de30d2b6d008000001d2bb0154c828560007ffffffffffffa59495b1210 <|
  consChunk 288 0x80000009ebfbd8b4a510aecc8000000b8375aea99580fefc8000001c13b8192587c02b54 <|
  consChunk 288 0x800000009c065fc921a6e88d80000003036b376d0a237146800000055ee54241e0c1eaa7 <|
  consChunk 288 0x80000000b11b0c3583fbb5b280000001247799ae8b9bb5938000000235a0a44a30c54f19 <|
  consChunk 288 0x8000000036cc9183c6c25c3c800000005b718adc4f8cc224800000003d7673280e63f484 <|
  consChunk 288 0x800000004d1c1126322e8699800000000037cca575fe3a40800000004465a732d3420d3a <|
  consChunk 288 0x800000001632d875c211afb28000000019dd8ff0036565bf80000000095e330a8b363d3e <|
  consChunk 288 0x8000000000dcb090e22a7fe8800000002410d6af0009ae1f8000000000c9cb9442b05ef9 <|
  consChunk 288 0x8000000000002290f2ce3921800000000034da650aeaa4c5800000000f28b62a623d25ee <|
  0x800000000039838e0de41f2180000000003772a00183b10e8000000000000005b8464d9d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4893` pass. -/
theorem node4893_first : firstCheck 4893 node4893 = true := by
  cega

/-- The fields `13` to `24` of the node `4893` pass. -/
theorem node4893_second : fieldsCheck 13 12 4893 node4893 = true := by
  cega

/-- The stored value of the node `4894`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4894 : ℕ :=
  consChunk 288 0x7ffffffffff9c044df2543787ffffffffff55e49889b45848000000000073d344bc4473a <|
  consChunk 288 0x7ffffffffffd5b739ea2e323800000000003e84de244be358000000000041008ac68ff2c <|
  consChunk 288 0x800000000001b52deb8eaf0b7fffffffffff2a229344626880000000000241782192d84a <|
  consChunk 288 0x7fffffffffff9653d2b3a664800000000001114ca7a96b447ffffffffffeac0d222a23d5 <|
  consChunk 288 0x800000000000b19030de8d74800000000000862e3e9394c57fffffffffff41c995985c2f <|
  consChunk 288 0x8000000000002feaa3a654877fffffffffff60e25306c6057fffffffffffee17814f9433 <|
  consChunk 288 0x800000000000152b18ad85077fffffffffff9654ba4553828000000000005adb4dd6b2bf <|
  consChunk 288 0x80000000000048b3f79cfe6580000000000015c821ef127f8000000000006fad6a9d6419 <|
  consChunk 288 0x8000004b83683fedafba09508000001e69ae6bc30abca4507ffffffffffffa5bcbdbf91d <|
  consChunk 288 0x8000000a494b176777694cf28000000be69daef659d092ea8000001cfcbe301644ada358 <|
  consChunk 288 0x80000000a13550c6828761318000000320764f5fef174af78000000589a5dc2deca03bc6 <|
  consChunk 288 0x80000000b83840205e28a870800000012e60ad98aea0347f80000002481e08d7e42a7ba0 <|
  consChunk 288 0x8000000038871a9b0d842bed800000005e3c7ce039f70c47800000003ed6eb84277938dc <|
  consChunk 288 0x800000004fa609c7802171f580000000003a841d0c730fc6800000004752164cda368013 <|
  consChunk 288 0x800000001712c4e38814290f800000001a99afe3febc311980000000098b6db57a68cea1 <|
  consChunk 288 0x8000000000e608a30f650e1080000000256e0c075779b4fc8000000000d2301e6ba1ee50 <|
  consChunk 288 0x800000000000239adb94374c80000000003655178c551c23800000000f80e2e1d013d2bb <|
  0x80000000003ac4e32b2f519c800000000038a81f337cc67c8000000000000005cfd52d5d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4894` pass. -/
theorem node4894_first : firstCheck 4894 node4894 = true := by
  cega

/-- The fields `13` to `24` of the node `4894` pass. -/
theorem node4894_second : fieldsCheck 13 12 4894 node4894 = true := by
  cega

/-- The stored value of the node `4895`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4895 : ℕ :=
  consChunk 288 0x7ffffffffff983ae51b3e26b7ffffffffff4f75518b4ab7f80000000000782bc77cc92a3 <|
  consChunk 288 0x7ffffffffffd41aaf6906f5a8000000000040e03c238a46880000000000436f4ca0d8cec <|
  consChunk 288 0x800000000001c5ec446fbf4a7fffffffffff21963cc8613880000000000256b4aa573406 <|
  consChunk 288 0x7fffffffffff9229cd03147d8000000000011b84e2326d537ffffffffffe9f679fccd070 <|
  consChunk 288 0x800000000000b80b58ba4dbb8000000000008b36821ff91d7fffffffffff3a7e1ec6e318 <|
  consChunk 288 0x80000000000031e990fc893f7fffffffffff5acca63ee37e7fffffffffffed42e23749b3 <|
  consChunk 288 0x80000000000016389fe4e0317fffffffffff9259beacd0bf8000000000005e2243ffb179 <|
  consChunk 288 0x8000000000004b7b0d94f7478000000000001686c1fa73c180000000000073dc7ef4b5e7 <|
  consChunk 288 0x8000004e5ac47f961b0005608000001fae1d4eb834692ce87ffffffffffffa5d84378ddd <|
  consChunk 288 0x8000000aa702d14dfa7a6aa48000000c499ec3d361729e148000001de4daa31985e49a78 <|
  consChunk 288 0x80000000a657b1c600add1e5800000033dbaa80d9f11442480000005b4191eae49e5e344 <|
  consChunk 288 0x80000000bf665438fc07793080000001384df0ff751d0ae5800000025a85f1f35dd7e6bb <|
  consChunk 288 0x800000003a3e1f13381b5e0b80000000610741820de268a8800000004027491f574b9165 <|
  consChunk 288 0x80000000522a7c1a90affc7580000000003d72fee3cd86d1800000004a4a340e36b0b355 <|
  consChunk 288 0x8000000017f7804e4d29efea800000001b536fc618a71ad08000000009b68786167bfe21 <|
  consChunk 288 0x8000000000ef9de8541545bd8000000026c9df350121480f8000000000daeb8b35b7a230 <|
  consChunk 288 0x80000000000024acb2014ec3800000000037b705df9d5956800000000fd87acd777f857e <|
  0x80000000003c0053eaa0bd6b800000000039d7fa824aeb4d8000000000000005e76796a1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4895` pass. -/
theorem node4895_first : firstCheck 4895 node4895 = true := by
  cega

/-- The fields `13` to `24` of the node `4895` pass. -/
theorem node4895_second : fieldsCheck 13 12 4895 node4895 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
