/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0912
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7392` to `7399` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7392` to `7399`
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

* `node7392` to `node7399`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7392_first`, `_second` to `node7399_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7392`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7392 : ℕ :=
  consChunk 288 0x7ffffffffffff3ff7bf2ecfb7fffffffffffec5552d7be9e8000000000001765cdc8608e <|
  consChunk 288 0x7ffffffffffff9ffcd8f1514800000000000054b78eef88180000000000006410b3a101f <|
  consChunk 288 0x800000000000021cb506feb57ffffffffffffed434ab7f2480000000000003e8187ca954 <|
  consChunk 288 0x7fffffffffffff309b0e7fb080000000000002605a12e8a37ffffffffffffd855381f440 <|
  consChunk 288 0x80000000000000a378fe66d2800000000000011cc84f6e677fffffffffffff07eceae325 <|
  consChunk 288 0x80000000000000d60b0aaefc7ffffffffffffefb6d9b17988000000000000024d1865886 <|
  consChunk 288 0x800000000000004748c76e007fffffffffffff1c7fbb008c800000000000011d5b7e4715 <|
  consChunk 288 0x8000000000000078ef2a07c6800000000000000f3f6d97b7800000000000002a62717b24 <|
  consChunk 288 0x80000003699686c5ca013d3f80000003639ccd3b456c41b1800000000000001c04e45bd0 <|
  consChunk 288 0x80000000727fa187c1f9eaf280000000b144eb3b0f6ca2fa80000001c57cd08a832f4885 <|
  consChunk 288 0x8000000004f57fd05f07df55800000002eba790f362e1c7d800000005e52cb6f7d68595a <|
  consChunk 288 0x800000000abc46c3da33c1408000000014a3dcb7709cf761800000001a283d2c3d88e354 <|
  consChunk 288 0x80000000032c1a1d1061b7358000000004ab8fa73f5611ca800000000299f501890f19e3 <|
  consChunk 288 0x80000000041a8a340d2edc8580000000001b81df99640e958000000003f178ad9ceb09f4 <|
  consChunk 288 0x800000000184e212057dd6438000000001c49098bfa1487b8000000000eb71632d214276 <|
  consChunk 288 0x80000000000e18ace99c10748000000001728b958883a703800000000036ac33e96dce8f <|
  consChunk 288 0x800000000000001635e678f580000000000df47d7c61dce18000000001344b862a15488b <|
  0x80000000000a44d5b7aa65ab80000000000a3dad476a4ae3800000000000000027b26c0c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7392` pass. -/
theorem node7392_first : firstCheck 7392 node7392 = true := by
  cega

/-- The fields `13` to `24` of the node `7392` pass. -/
theorem node7392_second : fieldsCheck 13 12 7392 node7392 = true := by
  cega

/-- The stored value of the node `7393`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7393 : ℕ :=
  consChunk 288 0x7ffffffffffff40101be896c7fffffffffffec73c59b50b8800000000000173265d25117 <|
  consChunk 288 0x7ffffffffffffa06e721a80c80000000000005489e11c6d480000000000006465d338811 <|
  consChunk 288 0x800000000000021ef87b08617ffffffffffffed2b6146bd880000000000003eae12c594c <|
  consChunk 288 0x7fffffffffffff2d4f93275a800000000000025eb5edbc047ffffffffffffd8b592b2f35 <|
  consChunk 288 0x80000000000000a2b510db00800000000000011c5f37cf7e7fffffffffffff045482192f <|
  consChunk 288 0x80000000000000d3b14495f37ffffffffffffeff0e095e79800000000000002196412db9 <|
  consChunk 288 0x800000000000004639821b457fffffffffffff195c4bb3f4800000000000011b64e37c93 <|
  consChunk 288 0x8000000000000073fb293c56800000000000001151f1c665800000000000002deb841070 <|
  consChunk 288 0x80000003681e199b9b60775b800000036622a8997ef8d8af800000000000001a8e2fc072 <|
  consChunk 288 0x80000000723b8b59999b3d3880000000b17f93aac35caa4080000001c5f4e1ffed061745 <|
  consChunk 288 0x8000000004f6058c8683c65c800000002ee52e8cf4fd3d81800000005e4ca4219385072a <|
  consChunk 288 0x800000000ac9d961495dbf5380000000148edc3fcda29d4c800000001a1d03bc56c62d2d <|
  consChunk 288 0x80000000032dc649f87e0bbd8000000004ad387d7ea295d780000000029ec2dc608e6922 <|
  consChunk 288 0x800000000415ec3cde05535d80000000001b3201069498ef8000000003e9eb34438f2242 <|
  consChunk 288 0x80000000018a93a3474afc578000000001c52fa210a3660a8000000000ecb23e7ed06b49 <|
  consChunk 288 0x80000000000e39f8a0f28994800000000170dca16650e4b5800000000036ff27b225223f <|
  consChunk 288 0x8000000000000015c218761a80000000000dfeb7e8e20bf8800000000130dbf59edd789b <|
  0x80000000000a4409eb2cc86b80000000000a3d02dc9b19d480000000000000002736ee2f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7393` pass. -/
theorem node7393_first : firstCheck 7393 node7393 = true := by
  cega

/-- The fields `13` to `24` of the node `7393` pass. -/
theorem node7393_second : fieldsCheck 13 12 7393 node7393 = true := by
  cega

/-- The stored value of the node `7394`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7394 : ℕ :=
  consChunk 288 0x7ffffffffffff402bed379637fffffffffffec91e2041ce980000000000016ff7e62f650 <|
  consChunk 288 0x7ffffffffffffa0dfc6f77908000000000000545c959ae08800000000000064b7e154169 <|
  consChunk 288 0x80000000000002213dbb80c47ffffffffffffed14161a59580000000000003ed7b452390 <|
  consChunk 288 0x7fffffffffffff2a274ac19a800000000000025cf28bf6637ffffffffffffd9142c0f4f2 <|
  consChunk 288 0x80000000000000a2123d7a95800000000000011bee9de6857fffffffffffff00c36c6c01 <|
  consChunk 288 0x80000000000000d14272de2c7fffffffffffff02a18cac60800000000000001e7041d34b <|
  consChunk 288 0x8000000000000045201963d37fffffffffffff166888f0b480000000000001196e0f041a <|
  consChunk 288 0x800000000000006f29aa3082800000000000001342f0d315800000000000003184dac316 <|
  consChunk 288 0x8000000366bfd73119016d938000000368b7eb5c9da14746800000000000001910b3de8c <|
  consChunk 288 0x8000000071fb10ed0422a74080000000b1bed504317a81a380000001c676110ae4e170e1 <|
  consChunk 288 0x8000000004f6c7c8249f80ce800000002f110dc996528667800000005e476b0320769965 <|
  consChunk 288 0x800000000ad754ff2f5e0b67800000001479e1e1c120e6f9800000001a1335a762fa4bcc <|
  consChunk 288 0x80000000032f7f69453e22768000000004af5459d0f8efe58000000002a3b2caa3ebf0d6 <|
  consChunk 288 0x8000000004112cdae726d4f880000000001ae632f7fbdf798000000003e2a5312c19831c <|
  consChunk 288 0x8000000001906a1c61b4d1a58000000001c5cf62cae2e8c08000000000edcf46409ebd62 <|
  consChunk 288 0x80000000000e62e9d4e1bfc280000000016f6a2b8360e738800000000037463ffefc643c <|
  consChunk 288 0x800000000000001550e2bf7a80000000000e03d8ae17246180000000012d58e3fbabe995 <|
  0x80000000000a4337697b970980000000000a3c50f62f26d7800000000000000026bc8826

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7394` pass. -/
theorem node7394_first : firstCheck 7394 node7394 = true := by
  cega

/-- The fields `13` to `24` of the node `7394` pass. -/
theorem node7394_second : fieldsCheck 13 12 7394 node7394 = true := by
  cega

/-- The stored value of the node `7395`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7395 : ℕ :=
  consChunk 288 0x7ffffffffffff404b3b9e0d47fffffffffffecafad72d1e280000000000016cd1424c00c <|
  consChunk 288 0x7ffffffffffffa150dc0e04e8000000000000542f9a62d5a80000000000006506dd4eed7 <|
  consChunk 288 0x8000000000000223840c5dd77ffffffffffffecfd6c877db80000000000003efe7badbc7 <|
  consChunk 288 0x7fffffffffffff2721837b1d800000000000025b11476c3e7ffffffffffffd9710677def <|
  consChunk 288 0x80000000000000a18fac7372800000000000011b76811c0a7ffffffffffffefd3a86e532 <|
  consChunk 288 0x80000000000000cec0638c737fffffffffffff0627b3c387800000000000001b5fc82c0b <|
  consChunk 288 0x8000000000000043fd84b8207fffffffffffff13a41053c3800000000000011777019e13 <|
  consChunk 288 0x800000000000006a7b5d605c800000000000001512c7d98480000000000000352cbdd24c <|
  consChunk 288 0x80000003657bb8e973a770c7800000036b5c93f308e9aab780000000000000178e0b4163 <|
  consChunk 288 0x8000000071be38e57da5533480000000b202bd72e96dccec80000001c7007c3a426674e5 <|
  consChunk 288 0x8000000004f7c65fc344e13e800000002f3e17b978d78bab800000005e432a064c9845f3 <|
  consChunk 288 0x800000000ae4b7ac05a6f7ed800000001464f536bd05876d800000001a0ad4bcb7556973 <|
  consChunk 288 0x80000000033145725c09ee558000000004b1e2e11046c5608000000002a8c3f3ede7e11c <|
  consChunk 288 0x80000000040c4e0372d6319680000000001a9eb3edf132eb8000000003dba8fce3c21135 <|
  consChunk 288 0x800000000196635a8d5332eb8000000001c66fde11e11dba8000000000eec81e33e21b37 <|
  consChunk 288 0x80000000000e930b5376df7b80000000016e34c75da76984800000000037818e67577b00 <|
  consChunk 288 0x8000000000000014e234a82680000000000e041f8b42c549800000000129c4d1b38953ae <|
  0x80000000000a425e9510012f80000000000a3b97fb8c02ee80000000000000002643399d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7395` pass. -/
theorem node7395_first : firstCheck 7395 node7395 = true := by
  cega

/-- The fields `13` to `24` of the node `7395` pass. -/
theorem node7395_second : fieldsCheck 13 12 7395 node7395 = true := by
  cega

/-- The stored value of the node `7396`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7396 : ℕ :=
  consChunk 288 0x7ffffffffffff406e1330f4a7fffffffffffeccd2d4cb46e800000000000169b239652cc <|
  consChunk 288 0x7ffffffffffffa1c1b97ec1880000000000005402da7a11f80000000000006552c2d8c11 <|
  consChunk 288 0x8000000000000225ca864a047ffffffffffffece768b545780000000000003f227465674 <|
  consChunk 288 0x7fffffffffffff243da3cabc8000000000000259134b16087ffffffffffffd9cc27526d1 <|
  consChunk 288 0x80000000000000a12c6893ec800000000000011af6e59d087ffffffffffffef9bac31498 <|
  consChunk 288 0x80000000000000cc2cc177427fffffffffffff09a023192e800000000000001864fced40 <|
  consChunk 288 0x8000000000000042d2bfe0927fffffffffffff110e85833580000000000001157fbeb9dc <|
  consChunk 288 0x8000000000000065f0dc584e8000000000000016c1ec35348000000000000038e1749996 <|
  consChunk 288 0x800000036451a23281756a90800000036e108e004d483272800000000000001607b48f8b <|
  consChunk 288 0x80000000718503dd1c045f0b80000000b24b52c1abf3b72d80000001c7943308cd3181a4 <|
  consChunk 288 0x8000000004f900d35d23b4eb800000002f6c4a581556031d800000005e3fe63912d1343c <|
  consChunk 288 0x800000000af1feac6e1ae1258000000014501c472e73d32a800000001a03e0ad3926ccb0 <|
  consChunk 288 0x80000000033318562eb58e398000000004b4e331bbf59e1a8000000002adf53d6c5c2c8e <|
  consChunk 288 0x80000000040751810fde62fc80000000001a5bbb160d82388000000003d4f86eec776a81 <|
  consChunk 288 0x80000000019c7cf71472a9b88000000001c7110f334fe2718000000000ef9c68c90729bd <|
  consChunk 288 0x80000000000ec9dec2bf507680000000016d3ce334e9a353800000000037b1375919da18 <|
  consChunk 288 0x800000000000001475fdfa7480000000000dffd598ad42748000000001262233d36cf490 <|
  0x80000000000a417fbb21895d80000000000a3ad83eb8bf24800000000000000025cb0229

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7396` pass. -/
theorem node7396_first : firstCheck 7396 node7396 = true := by
  cega

/-- The fields `13` to `24` of the node `7396` pass. -/
theorem node7396_second : fieldsCheck 13 12 7396 node7396 = true := by
  cega

/-- The stored value of the node `7397`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7397 : ℕ :=
  consChunk 288 0x7ffffffffffff409485d9ba37fffffffffffecea672245198000000000001669a8e6f9af <|
  consChunk 288 0x7ffffffffffffa2326ccd37f800000000000053d63c0cfe38000000000000659b87ece37 <|
  consChunk 288 0x80000000000002280ffe90d27ffffffffffffecd2103372c80000000000003f43a4c14b4 <|
  consChunk 288 0x7fffffffffffff217b359e228000000000000256f98274977ffffffffffffda2598784d9 <|
  consChunk 288 0x80000000000000a0e75360c5800000000000011a6fd4efbe7ffffffffffffef645364da4 <|
  consChunk 288 0x80000000000000c9890ab6eb7fffffffffffff0d0a9b4ee580000000000000157fec14b6 <|
  consChunk 288 0x8000000000000041a0d047597fffffffffffff0ea79b6f128000000000000113884d12bc <|
  consChunk 288 0x80000000000000618aa80eaa800000000000001850f000b2800000000000003ca1418869 <|
  consChunk 288 0x8000000363415ec8b3d4ffdf8000000370d3afe4a77880bd80000000000000147f0e7eb8 <|
  consChunk 288 0x80000000714f6c51c8308dfd80000000b29892860958b8de80000001c8313536d460b438 <|
  consChunk 288 0x8000000004fa764d41f3f769800000002f9ba08f9f064b4f800000005e3d9f6144c64d39 <|
  consChunk 288 0x800000000aff2665ed1458da80000000143b5b721289174b8000000019fe57316a76560c <|
  consChunk 288 0x800000000334f7fdfc6953a88000000004b853ee5771cf218000000002b345463189d1de <|
  consChunk 288 0x80000000040238eeeaa41d9580000000001a1d76ea43d5e28000000003ce94e864e6bdca <|
  consChunk 288 0x8000000001a2b4432730a1538000000001c7b2e8be30187e8000000000f04bc06c0c3986 <|
  consChunk 288 0x80000000000f06dd94474e2180000000016c82cd041fd2ab800000000037d571a6f05366 <|
  consChunk 288 0x80000000000000140c2ef45780000000000df74bb2b9fa2c8000000001227370c62f27d6 <|
  0x80000000000a409afec6877480000000000a3a11e77ef5e480000000000000002553e147

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7397` pass. -/
theorem node7397_first : firstCheck 7397 node7397 = true := by
  cega

/-- The fields `13` to `24` of the node `7397` pass. -/
theorem node7397_second : fieldsCheck 13 12 7397 node7397 = true := by
  cega

/-- The stored value of the node `7398`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7398 : ℕ :=
  consChunk 288 0x7ffffffffffff40beabcae767fffffffffffed0760b94c3b80000000000016389fef12c4 <|
  consChunk 288 0x7ffffffffffffa2a309345aa800000000000053a9a00ca6a800000000000065e11c66e11 <|
  consChunk 288 0x800000000000022a5302bb3a7ffffffffffffecbd6a1c08b80000000000003f620d79529 <|
  consChunk 288 0x7fffffffffffff1ed9e882bb8000000000000254c49709d27ffffffffffffda7d6872d6b <|
  consChunk 288 0x80000000000000a0bf235d7d8000000000000119e15dca817ffffffffffffef2db1cd03f <|
  consChunk 288 0x80000000000000c6d68f1e267fffffffffffff1066fa30648000000000000012b08468dc <|
  consChunk 288 0x800000000000004068c5c73d7fffffffffffff0c6f1697a6800000000000011190b6a3f7 <|
  consChunk 288 0x800000000000005d4928d0b08000000000000019c0821d8280000000000000406a61adf1 <|
  consChunk 288 0x80000003624aa5f774a9d4ac8000000373a5bcc2e714be4a8000000000000012f5576512 <|
  consChunk 288 0x80000000711d67e19ff5946b80000000b2ea74095a09cb6380000001c8d7756d47cadc44 <|
  consChunk 288 0x8000000004fc25babaae0599800000002fcc12c606dabeab800000005e3c50ba35bb0d3e <|
  consChunk 288 0x800000000b0c2a7e514519ee800000001426b5b1a1c7f5428000000019fa3498c5f2c37f <|
  consChunk 288 0x800000000336e44c0eab31038000000004bc335ff8c279688000000002b8b270818f00d1 <|
  consChunk 288 0x8000000003fd05c28fa427ea800000000019e40cdc61c6058000000003c87f72944fcb6a <|
  consChunk 288 0x8000000001a9064ce7dfdd328000000001c8555577a8f1c88000000000f0d5b973adfe43 <|
  consChunk 288 0x80000000000f4979b373054f80000000016c06bc3ddd9931800000000037ee849fd81f66 <|
  consChunk 288 0x8000000000000013a4b843db80000000000dead93b398c5980000000011ebae0e11237ab <|
  0x80000000000a3fb04db28b4980000000000a3944e829b250800000000000000024ddd661

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7398` pass. -/
theorem node7398_first : firstCheck 7398 node7398 = true := by
  cega

/-- The fields `13` to `24` of the node `7398` pass. -/
theorem node7398_second : fieldsCheck 13 12 7398 node7398 = true := by
  cega

/-- The stored value of the node `7399`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7399 : ℕ :=
  consChunk 288 0x7ffffffffffff40eca224f9a7fffffffffffed241ff9fa0280000000000016080444b1a2 <|
  consChunk 288 0x7ffffffffffffa313a6841458000000000000537ce354d97800000000000066236b39597 <|
  consChunk 288 0x800000000000022c91e7fa477ffffffffffffeca97ebe82380000000000003f7daab80f6 <|
  consChunk 288 0x7fffffffffffff1c598ab28a800000000000025274fbf2207ffffffffffffdad3a99f2d0 <|
  consChunk 288 0x80000000000000a0b26c99a580000000000001194b932d407ffffffffffffeef7dd0b26e <|
  consChunk 288 0x80000000000000c41676cfec7fffffffffffff13b5362e79800000000000000ff69c0b7a <|
  consChunk 288 0x800000000000003f2bb6f8077fffffffffffff0a64c841fe800000000000010f9907f41e <|
  consChunk 288 0x80000000000000592cafcf35800000000000001b1169bb6c80000000000000443b0fd651 <|
  consChunk 288 0x80000003616d2227226f3d888000000376866a9a9c44468280000000000000116bb07074 <|
  consChunk 288 0x8000000070eee993b1be1ae880000000b340eb89895ac65f80000001c986dea028349858 <|
  consChunk 288 0x8000000004fe0df147770ea2800000002ffd97f330a640f8800000005e3bf2ad01177b37 <|
  consChunk 288 0x800000000b190629fc670b698000000014122d2ddead067b8000000019f774a3ffb9f2bd <|
  consChunk 288 0x800000000338dd1e4ec63ab18000000004c07fa9d4d392628000000002be3af693dcae22 <|
  consChunk 288 0x8000000003f7b961ba800a6d800000000019af99f850c0ed8000000003c2b8ea9fb5c440 <|
  consChunk 288 0x8000000001af6fed2ff6898e8000000001c8f83af9e843998000000000f139ec6d1bc53e <|
  consChunk 288 0x80000000000f911debaf2ca180000000016bc8de58baae7e800000000037fcc4fcdf01c1 <|
  consChunk 288 0x80000000000000133f8b03b780000000000ddadb34941fab80000000011afad20754b45a <|
  0x80000000000a3ebf5e7a190980000000000a3870fbc9b19780000000000000002468e0cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7399` pass. -/
theorem node7399_first : firstCheck 7399 node7399 = true := by
  cega

/-- The fields `13` to `24` of the node `7399` pass. -/
theorem node7399_second : fieldsCheck 13 12 7399 node7399 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
