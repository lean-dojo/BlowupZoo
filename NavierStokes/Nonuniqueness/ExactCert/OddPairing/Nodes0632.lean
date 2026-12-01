/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0620
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5056` to `5063` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5056` to `5063`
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

* `node5056` to `node5063`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5056_first`, `_second` to `node5063_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5056`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5056 : ℕ :=
  consChunk 288 0x80000000000009d46d7961e180000000000028b8f81786f37fffffffffffd740ca56d387 <|
  consChunk 288 0x800000000000050ca5ececc57ffffffffffff5b59c7a8aaf7ffffffffffff59a1c59c19f <|
  consChunk 288 0x7ffffffffffffd1c2fe5c264800000000000023c562ba3d77ffffffffffff96f229c74d6 <|
  consChunk 288 0x80000000000001563f4bffdc7ffffffffffffee1b313d49f800000000000047827f89345 <|
  consChunk 288 0x7fffffffffffff678f9b24147ffffffffffffea4ae35807980000000000002d94a88eff8 <|
  consChunk 288 0x7ffffffffffffed9ce210ad580000000000001d38bdd3860800000000000004bfc5a44ca <|
  consChunk 288 0x7fffffffffffffcfadea98cf8000000000000064ced175b17fffffffffffff101ebed263 <|
  consChunk 288 0x7fffffffffffff83b63981067ffffffffffffffc3a8d14597ffffffffffffeaab8dbf438 <|
  consChunk 288 0x80000000004359097d1a0116800000000610190fefa1f3a7800000000000002998f86937 <|
  consChunk 288 0x80000000002b824de3b73e32800000000009a276cd4b98f880000000005f6f989f94b3d9 <|
  consChunk 288 0x800000000009538065ff0778800000000021147509947a4c80000000000655ad5040c3bc <|
  consChunk 288 0x80000000000395a98402891980000000000d8ae414879c3c8000000000026aebc4be76a0 <|
  consChunk 288 0x8000000000006446771449d080000000000d84dd3245cc24800000000004189a9a64ef17 <|
  consChunk 288 0x80000000000140704733836c800000000001e21f1445a440800000000004604fe2929485 <|
  consChunk 288 0x8000000000024021b213cdca80000000000050dbe088d1a0800000000005d0345d7ef973 <|
  consChunk 288 0x800000000002401bfdc1401280000000000182c1c3abb5dd800000000000d3931f90db10 <|
  consChunk 288 0x800000000000048420cbfbe1800000000002d1d4adfe4f468000000000006c75f1d898ae <|
  0x800000000000ec36fe53be548000000000018184d3554c53800000000000000181f0954c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5056` pass. -/
theorem node5056_first : firstCheck 5056 node5056 = true := by
  cega

/-- The fields `13` to `24` of the node `5056` pass. -/
theorem node5056_second : fieldsCheck 13 12 5056 node5056 = true := by
  cega

/-- The stored value of the node `5057`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5057 : ℕ :=
  consChunk 288 0x800000000000097b4ef56c9a800000000000273d8a0c93687fffffffffffd89d412141d0 <|
  consChunk 288 0x80000000000004dd1e8d2b957ffffffffffff613747a212c7ffffffffffff5fabf72df27 <|
  consChunk 288 0x7ffffffffffffd3807b72e1f800000000000022661b4f5787ffffffffffff9aa03d1faa6 <|
  consChunk 288 0x800000000000014bb83172127ffffffffffffeef2dd0fba9800000000000045108c48a92 <|
  consChunk 288 0x7fffffffffffff70c3b6e42d7ffffffffffffeb0a11e7b0280000000000002c166c41c9b <|
  consChunk 288 0x7ffffffffffffee2579772a080000000000001c4f99726948000000000000048820058c8 <|
  consChunk 288 0x7fffffffffffffd33371cdfb800000000000005d96417ab87fffffffffffff183045313f <|
  consChunk 288 0x7fffffffffffff8ad45ce1967ffffffffffffffc1ee57f907ffffffffffffeb43631e54e <|
  consChunk 288 0x800000000042b3e7e3c1d3f580000000060baad95184433b80000000000000298dc6e7bc <|
  consChunk 288 0x8000000000290e3fb06324f48000000000094ae26c6d2c1480000000005a03ff4b37a4c9 <|
  consChunk 288 0x800000000008f800c89f467d80000000001f699038b46a238000000000060f91a10948c9 <|
  consChunk 288 0x8000000000038614134f303b80000000000cf2816fbd11c3800000000002540734962f31 <|
  consChunk 288 0x80000000000061822491f95680000000000ceb7b45621a9d800000000003e6ee3e21e1c9 <|
  consChunk 288 0x8000000000013d76d1316b2c800000000001c3f620d5cbdc8000000000044df70d9f1e78 <|
  consChunk 288 0x8000000000023fecc23a15318000000000004e6151a35fa880000000000596ae85e7f874 <|
  consChunk 288 0x8000000000021eaca7a7110180000000000180a7d65a8b1e800000000000c549430887f5 <|
  consChunk 288 0x800000000000045a6b272d09800000000002b483d4a8800d80000000000070561b284a9e <|
  0x800000000000ee7c06639c4d8000000000017c6e663a42ac800000000000000179b65ab3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5057` pass. -/
theorem node5057_first : firstCheck 5057 node5057 = true := by
  cega

/-- The fields `13` to `24` of the node `5057` pass. -/
theorem node5057_second : fieldsCheck 13 12 5057 node5057 = true := by
  cega

/-- The stored value of the node `5058`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5058 : ℕ :=
  consChunk 288 0x800000000000092591b8d8fd80000000000025d18f5e2bdc7fffffffffffd9ec3591f488 <|
  consChunk 288 0x80000000000004af824d9e157ffffffffffff66d9a080ad67ffffffffffff6577e2cf903 <|
  consChunk 288 0x7ffffffffffffd52bb8468dd8000000000000211645d921d7ffffffffffff9e29d2019b0 <|
  consChunk 288 0x80000000000001419ba003507ffffffffffffefc095c313c800000000000042b691b43e4 <|
  consChunk 288 0x7fffffffffffff7979d5ae947ffffffffffffebc1d0d3ee080000000000002aa5c51e273 <|
  consChunk 288 0x7ffffffffffffeeaa2e17a8180000000000001b6ecd318cb800000000000004527626b3b <|
  consChunk 288 0x7fffffffffffffd68cac16638000000000000056c85938e07fffffffffffff1ff514d17b <|
  consChunk 288 0x7fffffffffffff91927f09147ffffffffffffffbfeb0b7fb7ffffffffffffebd6b6939a2 <|
  consChunk 288 0x8000000000421ef72ef0563f800000000606daeb61b2ba36800000000000002970c05cf5 <|
  consChunk 288 0x800000000026d1dc91d36a3b800000000008f7cc6fda4ad380000000005514e26c40c165 <|
  consChunk 288 0x800000000008a0722de3f3f980000000001ddf65cc33b487800000000005cc6315b090e9 <|
  consChunk 288 0x800000000003754ebb170f3280000000000c6467e20109358000000000023d962fb1fc6b <|
  consChunk 288 0x8000000000005ef1694e084b80000000000c5bb4a4614b06800000000003b88c793b8926 <|
  consChunk 288 0x8000000000013a9e2eb2a513800000000001a818590f19b78000000000043ad41271b42e <|
  consChunk 288 0x8000000000023eb4bad00d1f8000000000004c10fefe447e8000000000055ff56d1cabef <|
  consChunk 288 0x800000000001ff6288a1e53c8000000000017e66893eed01800000000000b851daacf3a8 <|
  consChunk 288 0x8000000000000432766a74da80000000000298925cdba80480000000000073d3e40a13fd <|
  0x800000000000f0bc60489a4980000000000177778ca58848800000000000000171b70ef3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5058` pass. -/
theorem node5058_first : firstCheck 5058 node5058 = true := by
  cega

/-- The fields `13` to `24` of the node `5058` pass. -/
theorem node5058_second : fieldsCheck 13 12 5058 node5058 = true := by
  cega

/-- The stored value of the node `5059`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5059 : ℕ :=
  consChunk 288 0x80000000000008d31c338e9280000000000024746a7735707fffffffffffdb2e310c8e5d <|
  consChunk 288 0x8000000000000483bf88c9e87ffffffffffff6c42fdc70f47ffffffffffff6b07dcf0f5b <|
  consChunk 288 0x7ffffffffffffd6c55f79f3980000000000001fd5381127f7ffffffffffffa1903ece2b8 <|
  consChunk 288 0x8000000000000137e4626d5a7fffffffffffff084ba58c2680000000000004073a95cf45 <|
  consChunk 288 0x7fffffffffffff81b77a62b77ffffffffffffec726542c35800000000000029423f111c5 <|
  consChunk 288 0x7ffffffffffffef2b17f815880000000000001a960c9a00d8000000000000041ec4233ed <|
  consChunk 288 0x7fffffffffffffd9bacda99f8000000000000050601285287fffffffffffff276fcfd9f9 <|
  consChunk 288 0x7fffffffffffff97f4f37d207ffffffffffffffbdaa2148a7ffffffffffffec65a6868ec <|
  consChunk 288 0x8000000000419880a7662bd0800000000601b3dd233379f6800000000000002943d94bb6 <|
  consChunk 288 0x800000000024c5a011b85559800000000008a95e8647268d8000000000509136994c0d12 <|
  consChunk 288 0x8000000000084cc05ec60d7680000000001c72098f542aa28000000000058c55b55257a6 <|
  consChunk 288 0x80000000000363aa350484f180000000000bdf5fcea63dd680000000000227c4c5d7309a <|
  consChunk 288 0x8000000000005c8bd5b3495880000000000bd495ec5c5a988000000000038d2684fbf5e9 <|
  consChunk 288 0x80000000000137d68a8a13c78000000000018e4cd2b1fd3480000000000427202afe6a02 <|
  consChunk 288 0x8000000000023c9a68fd148980000000000049e4d5b212828000000000052bd42605add5 <|
  consChunk 288 0x800000000001e2145bb7cda18000000000017bf83988dd4d800000000000ac87445ff82f <|
  consChunk 288 0x800000000000040c2d44e25e8000000000027dec3d45ea6b80000000000076f3cd89b776 <|
  0x800000000000f2f7fe238927800000000001729f3016ba78800000000000000169f0acbd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5059` pass. -/
theorem node5059_first : firstCheck 5059 node5059 = true := by
  cega

/-- The fields `13` to `24` of the node `5059` pass. -/
theorem node5059_second : fieldsCheck 13 12 5059 node5059 = true := by
  cega

/-- The stored value of the node `5060`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5060 : ℕ :=
  consChunk 288 0x8000000000000883d2b0b32e80000000000023257fd8725d7fffffffffffdc63baab12c1 <|
  consChunk 288 0x8000000000000459c3c8ecc97ffffffffffff717594f7d217ffffffffffff705e4331d62 <|
  consChunk 288 0x7ffffffffffffd84e264cdd180000000000001ea2475c06a7ffffffffffffa4d4e0ef0c6 <|
  consChunk 288 0x800000000000012e8d3afcd37fffffffffffff13fb23f9a380000000000003e46e873412 <|
  consChunk 288 0x7fffffffffffff89826e51be7ffffffffffffed1c1428d4b800000000000027eb6183b38 <|
  consChunk 288 0x7ffffffffffffefa852a68de800000000000019c508dafb8800000000000003ed066135f <|
  consChunk 288 0x7fffffffffffffdcbf0129bf800000000000004a584dc57c7fffffffffffff2ea316a9d8 <|
  consChunk 288 0x7fffffffffffff9e0000c7e27ffffffffffffffbb340e35e7ffffffffffffecf0544a44e <|
  consChunk 288 0x8000000000411eea1216e7c78000000005fc3f438f7d57c4800000000000002908ea5eb6 <|
  consChunk 288 0x800000000022e373ca489d0c8000000000085f919ba46b9580000000004c6b1eaccad4a8 <|
  consChunk 288 0x800000000007fccb3c92d4ae80000000001b1e4bc0a4e2478000000000054f75b58aa284 <|
  consChunk 288 0x80000000000351611b4799be80000000000b6275ae6ce1e480000000000212aa1fc211e8 <|
  consChunk 288 0x8000000000005a4a5e8076f280000000000b55579ac453818000000000036476c4db7000 <|
  consChunk 288 0x80000000000135154b72354f8000000000017660dd7608da8000000000041304bfeb8d30 <|
  consChunk 288 0x80000000000239b8216844ad80000000000047d7c29bd0f1800000000004fa1f5572fde2 <|
  consChunk 288 0x800000000001c69ce40f7219800000000001795a73851d5f800000000000a1c8dd8b596c <|
  consChunk 288 0x80000000000003e77b79edb1800000000002647e6423c83d80000000000079ba6f3b0994 <|
  0x800000000000f52edace4c718000000000016de444aeeae18000000000000001626142b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5060` pass. -/
theorem node5060_first : firstCheck 5060 node5060 = true := by
  cega

/-- The fields `13` to `24` of the node `5060` pass. -/
theorem node5060_second : fieldsCheck 13 12 5060 node5060 = true := by
  cega

/-- The stored value of the node `5061`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5061 : ℕ :=
  consChunk 288 0x80000000000008379865f66180000000000021e4371dd0557fffffffffffdd8d5627475c <|
  consChunk 288 0x80000000000004317c5bf0427ffffffffffff76739a610b17ffffffffffff757d71e3140 <|
  consChunk 288 0x7ffffffffffffd9c6c4f6c8780000000000001d7ccb9ab187ffffffffffffa7f91578cef <|
  consChunk 288 0x80000000000001259111b9367fffffffffffff1f1e7ed4a680000000000003c2f64e2e74 <|
  consChunk 288 0x7fffffffffffff90e0892f967ffffffffffffedbf21c2931800000000000026a0b2aea7c <|
  consChunk 288 0x7fffffffffffff021fb11866800000000000018fb7318bfc800000000000003bd384cd7c <|
  consChunk 288 0x7fffffffffffffdf9a76f9778000000000000044abf08eff7fffffffffffff359182c9f8 <|
  consChunk 288 0x7fffffffffffffa3b7d8be5c7ffffffffffffffb88fc87857ffffffffffffed76e258686 <|
  consChunk 288 0x800000000040b0afde84235b8000000005f685aa751a76f68000000000000028c1ac7c6f <|
  consChunk 288 0x800000000021266347de6fe78000000000081a3dee7f17e380000000004897470545b7f3 <|
  consChunk 288 0x800000000007b06aee3088c8800000000019e1913a8f523d80000000000515b3dfd6f99a <|
  consChunk 288 0x8000000000033e9cb5ed258680000000000aecea8f8619c3800000000001fe4e621dd3d1 <|
  consChunk 288 0x800000000000582720deb3d880000000000add549c6ed25b8000000000033e403d62f202 <|
  consChunk 288 0x8000000000013253f7f0fda780000000000160276f258e64800000000003fe9efb7f9bb7 <|
  consChunk 288 0x8000000000023622f6be088380000000000045e587ee8438800000000004cab2ed938ea5 <|
  consChunk 288 0x800000000001acda591c32c8800000000001768d33b622b280000000000097fa59bf331c <|
  consChunk 288 0x80000000000003c44dd482678000000000024c36bc17288d8000000000007c2c4ccdadf9 <|
  0x800000000000f760e1ad6f088000000000016945c59e607e80000000000000015b06f2cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5061` pass. -/
theorem node5061_first : firstCheck 5061 node5061 = true := by
  cega

/-- The fields `13` to `24` of the node `5061` pass. -/
theorem node5061_second : fieldsCheck 13 12 5061 node5061 = true := by
  cega

/-- The stored value of the node `5062`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5062 : ℕ :=
  consChunk 288 0x80000000000007ee506b187080000000000020affbeb68f67fffffffffffdeab82e9c8d2 <|
  consChunk 288 0x800000000000040ad6df60367ffffffffffff7b3f368fcb57ffffffffffff7a67b9fd991 <|
  consChunk 288 0x7ffffffffffffdb2fef722b580000000000001c6421e5c417ffffffffffffaafe31e6e50 <|
  consChunk 288 0x800000000000011ceb1f8ab37fffffffffffff29bc3aecd680000000000003a2c3a861a8 <|
  consChunk 288 0x7fffffffffffff97d779a1947ffffffffffffee5bd134ceb80000000000002561bb0622b <|
  consChunk 288 0x7fffffffffffff0982d63c9280000000000001838fe978c18000000000000038f5319183 <|
  consChunk 288 0x7fffffffffffffe24e7559bb800000000000003f5605b05a7fffffffffffff3c3da3bf25 <|
  consChunk 288 0x7fffffffffffffa92090e1dc7ffffffffffffffb5c3fc50f7ffffffffffffedf972ac30d <|
  consChunk 288 0x8000000000404c68ac9742b68000000005f08ead453f6abb80000000000000286fb23460 <|
  consChunk 288 0x80000000001f8a56bf623025800000000007d92accdd090f8000000000450c523e5b3d51 <|
  consChunk 288 0x8000000000076773f9dc06bc800000000018b9ad48f1056c800000000004def1fece0249 <|
  consChunk 288 0x8000000000032b7add7c05db80000000000a7e2414fb9d4d800000000001eab10c7d27c3 <|
  consChunk 288 0x800000000000561d3594eb1e80000000000a6c00a1be636d8000000000031a4da59cc96d <|
  consChunk 288 0x8000000000012f8ee84e16fa8000000000014b78a8666174800000000003ea03f13d4105 <|
  consChunk 288 0x80000000000231ec4f200718800000000000440a9d8ed44d8000000000049d6f998c9d93 <|
  consChunk 288 0x80000000000194add8496901800000000001739209032af08000000000008f0325cf670d <|
  consChunk 288 0x80000000000003a2921a4b6380000000000235043f48bbca8000000000007e4dcbdccf1e <|
  0x800000000000f98e10741ad880000000000164c2c79c9720800000000000000153dff17b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5062` pass. -/
theorem node5062_first : firstCheck 5062 node5062 = true := by
  cega

/-- The fields `13` to `24` of the node `5062` pass. -/
theorem node5062_second : fieldsCheck 13 12 5062 node5062 = true := by
  cega

/-- The stored value of the node `5063`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5063 : ℕ :=
  consChunk 288 0x80000000000007a7de7f2e0b8000000000001f883eb33e407fffffffffffdfbebb599fc1 <|
  consChunk 288 0x80000000000003e5c1b21a247ffffffffffff7fda7dc1e837ffffffffffff7f1f58b2fd2 <|
  consChunk 288 0x7ffffffffffffdc8a4fc4e8f80000000000001b57aed227e7ffffffffffffade57dff3bc <|
  consChunk 288 0x8000000000000114970e93207fffffffffffff33da77998f8000000000000383c8f9beb9 <|
  consChunk 288 0x7fffffffffffff9e6c97381d7ffffffffffffeef2644b2598000000000000242e082fc75 <|
  consChunk 288 0x7fffffffffffff10b0346d628000000000000177d62721ac800000000000003634cd1dfb <|
  consChunk 288 0x7fffffffffffffe4dc650140800000000000003a51d96d527fffffffffffff42a9fd3c23 <|
  consChunk 288 0x7fffffffffffffae3e1b7e867ffffffffffffffb2d7faf8c7ffffffffffffee78257a24b <|
  consChunk 288 0x80000000003ff0ca6547250d8000000005ea6121e3f308e580000000000000281460c6bf <|
  consChunk 288 0x80000000001e0bd7305441648000000000079c1b88afcec5800000000041c25ad3b18971 <|
  consChunk 288 0x80000000000721bad62ddf26800000000017a4bfd42ee679800000000004ab0d8a28c803 <|
  consChunk 288 0x8000000000031813e1adf26b80000000000a159dabad4d45800000000001d7cec49d5d53 <|
  consChunk 288 0x80000000000054288f3b010780000000000a00df43bbee69800000000002f8702abe550c <|
  consChunk 288 0x8000000000012cc3f1ccc2e580000000000138316047f276800000000003d544aff3eea1 <|
  consChunk 288 0x8000000000022d238b4b71bd800000000000424418cde77c80000000000472384629ea3b <|
  consChunk 288 0x8000000000017dfaea378a2f800000000001706b35c3a09180000000000086cdd464f41f <|
  consChunk 288 0x800000000000038236ff517e8000000000021ed70f412eb380000000000080233dc4851f <|
  0x800000000000fbb66c5604f3800000000001605a6dec3ea380000000000000014cea850e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5063` pass. -/
theorem node5063_first : firstCheck 5063 node5063 = true := by
  cega

/-- The fields `13` to `24` of the node `5063` pass. -/
theorem node5063_second : fieldsCheck 13 12 5063 node5063 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
