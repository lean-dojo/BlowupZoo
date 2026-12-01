/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0430
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3536` to `3543` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3536` to `3543`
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

* `node3536` to `node3543`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3536_first`, `_second` to `node3543_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3536`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3536 : ℕ :=
  consChunk 288 0x800000000000076f4b558a8f800000000000095a5e88ee477ffffffffffff658d1e2343d <|
  consChunk 288 0x80000000000002def69516397ffffffffffffc82018350397ffffffffffffb0ab17e4ac7 <|
  consChunk 288 0x7ffffffffffffdeeb9c8e27380000000000000da3110282a7ffffffffffffd97f680f0ad <|
  consChunk 288 0x8000000000000076430b8e1c7fffffffffffff0a8272be568000000000000173cc8f5694 <|
  consChunk 288 0x7fffffffffffff401ab48f427fffffffffffff61fdd0ca1e80000000000000c03b1e6b7c <|
  consChunk 288 0x7fffffffffffffa7b0120d9d80000000000000a9eda24fca8000000000000002ebee6989 <|
  consChunk 288 0x7fffffffffffffd97f660605800000000000006ea52eeedc7fffffffffffff984b3ab32a <|
  consChunk 288 0x7fffffffffffffb170087c8e7fffffffffffffdf9a9bc7b27fffffffffffff96a65e7410 <|
  consChunk 288 0x80000005f87e9002b7c01a2f800000065bfbea6c5361fa32800000000000000b630315b9 <|
  consChunk 288 0x80000000edcdc6f8d603aa6d80000001cff14b396a2ec8b180000003e29a57f4cc8a6704 <|
  consChunk 288 0x800000000bc13471afe93dae800000006756e35d54a82893800000009a126fe029bb7437 <|
  consChunk 288 0x80000000120c154fd6ed12ed8000000027972953412784d7800000004ae5088cb6d0bd79 <|
  consChunk 288 0x8000000007bc3279a32386ce800000000a7ce47114620cc68000000004fca129aef73438 <|
  consChunk 288 0x80000000076d6da6c5eebfc8800000000049b1ffcdf023bf800000000a5d316a277cfad6 <|
  consChunk 288 0x800000000346f393cffa93a68000000002825920e55c735a80000000021a3e2d12d0016a <|
  consChunk 288 0x80000000005b08fcee82147380000000038f94a1305ed5628000000000623d44c4c045fb <|
  consChunk 288 0x8000000000000001151c8c17800000000029f31ddc280a6980000000025515d78bbcf8e2 <|
  0x80000000000cd78dd2d960b780000000000cdb1ef3b91a06800000000000000006f918d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3536` pass. -/
theorem node3536_first : firstCheck 3536 node3536 = true := by
  cega

/-- The fields `13` to `24` of the node `3536` pass. -/
theorem node3536_second : fieldsCheck 13 12 3536 node3536 = true := by
  cega

/-- The stored value of the node `3537`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3537 : ℕ :=
  consChunk 288 0x8000000000000767a13d34e3800000000000094d770cedd67ffffffffffff6670756e7e2 <|
  consChunk 288 0x80000000000002dc0ce68fc97ffffffffffffc83b84020987ffffffffffffb0d96fe6e8c <|
  consChunk 288 0x7ffffffffffffdf0aaf0dfea80000000000000d8f9bde2b97ffffffffffffd9b35ceee7c <|
  consChunk 288 0x80000000000000761296a7f77fffffffffffff0abc226ec780000000000001739414da6e <|
  consChunk 288 0x7fffffffffffff417989b7517fffffffffffff625c5f28cd80000000000000bee94a8004 <|
  consChunk 288 0x7fffffffffffffa7c9ed8e2080000000000000a93a130ae480000000000000037a13ad84 <|
  consChunk 288 0x7fffffffffffffda37a269c6800000000000006f088fdb617fffffffffffff98ef3978dc <|
  consChunk 288 0x7fffffffffffffb2008def227fffffffffffffdf9cb85b1b7fffffffffffff96ad0f8f7e <|
  consChunk 288 0x80000005faf332cf618ff468800000065d7c58dd735ed6d6800000000000000c0cb60720 <|
  consChunk 288 0x80000000eef504dba4a2311380000001d2317c592348356e80000003e5cf60237721a658 <|
  consChunk 288 0x800000000bc635a921f34d3f8000000067751532a6a29ecc800000009a771cf1120c6d41 <|
  consChunk 288 0x80000000122803618f1bbd1e8000000027dbfaf5433fa643800000004b2866de15f91ec8 <|
  consChunk 288 0x8000000007c4a8bea5505501800000000a7a7dd18ab8e019800000000501d6e878a80b87 <|
  consChunk 288 0x800000000775eb630c25727a80000000004aa8f2de2edfff800000000a5a46af14c69895 <|
  consChunk 288 0x800000000351503d09959745800000000282f1d42c772ee080000000021dcaf4be0084c3 <|
  consChunk 288 0x80000000005b14b483d5723b8000000003928c2c01228efb800000000060b787c4a0e058 <|
  consChunk 288 0x8000000000000001101b14e380000000002b3d9eda039b828000000002541e501b5f1db1 <|
  0x80000000000cd70bfe273ae280000000000cda9240e19a2c800000000000000006e7bcd5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3537` pass. -/
theorem node3537_first : firstCheck 3537 node3537 = true := by
  cega

/-- The fields `13` to `24` of the node `3537` pass. -/
theorem node3537_second : fieldsCheck 13 12 3537 node3537 = true := by
  cega

/-- The stored value of the node `3538`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3538 : ℕ :=
  consChunk 288 0x800000000000075fe5851077800000000000094086580ff37ffffffffffff675453d072c <|
  consChunk 288 0x80000000000002d9238598ec7ffffffffffffc8578aa27137ffffffffffffb108f3c53aa <|
  consChunk 288 0x7ffffffffffffdf2a700f0ed80000000000000d7c15ffd787ffffffffffffd9e76ac311b <|
  consChunk 288 0x8000000000000075e54b54497fffffffffffff0af5581cdd800000000000017351a0e3d7 <|
  consChunk 288 0x7fffffffffffff42d89477897fffffffffffff62bd873f9b80000000000000bd9e2ae99f <|
  consChunk 288 0x7fffffffffffffa7ed27c1b580000000000000a881f08301800000000000000409cdc773 <|
  consChunk 288 0x7fffffffffffffdaf2007fef800000000000006f65448d3c7fffffffffffff9992dba785 <|
  consChunk 288 0x7fffffffffffffb28bc272a47fffffffffffffdfa78d78df7fffffffffffff96b10d8b16 <|
  consChunk 288 0x80000005fd5f9467ba4cd123800000065ef4809d23f3cc3f800000000000000cb0c5ba06 <|
  consChunk 288 0x80000000f01d33d5ef3bdccb80000001d4712fb7d15692a880000003e8ff4e3cded6f317 <|
  consChunk 288 0x800000000bcb10a1c26ed631800000006792806773206bd1800000009adc4afc3cc6255c <|
  consChunk 288 0x8000000012446aa3e95afe9d800000002820cec7d728ac46800000004b6a81e0a62564e5 <|
  consChunk 288 0x8000000007cd16be53c2d623800000000a785c9d32bdd25380000000050739f88c62a9bc <|
  consChunk 288 0x80000000077e2dd0f6e0486380000000004ba49e532c75e3800000000a57245d6878a239 <|
  consChunk 288 0x80000000035bbbc7e01a7d5c8000000002838ead638e76c8800000000221223ca77a4ce8 <|
  consChunk 288 0x80000000005b077b84b7554a800000000395bebec79dbf7b80000000005f2be9b97035ed <|
  consChunk 288 0x80000000000000010b31904c80000000002c8cc3116dc5f78000000002532fff680d1c0b <|
  0x80000000000cd6814190b34f80000000000cd9fcbd6a0dff800000000000000006d67e4b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3538` pass. -/
theorem node3538_first : firstCheck 3538 node3538 = true := by
  cega

/-- The fields `13` to `24` of the node `3538` pass. -/
theorem node3538_second : fieldsCheck 13 12 3538 node3538 = true := by
  cega

/-- The stored value of the node `3539`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3539 : ℕ :=
  consChunk 288 0x800000000000075818d04f1880000000000009338cffee9f7ffffffffffff6838afa292e <|
  consChunk 288 0x80000000000002d63ab744277ffffffffffffc87426d730c7ffffffffffffb1399b098aa <|
  consChunk 288 0x7ffffffffffffdf4ad8146cf80000000000000d6881f86b97ffffffffffffda1b8ade215 <|
  consChunk 288 0x8000000000000075bb2052177fffffffffffff0b2e27da288000000000000173055ac055 <|
  consChunk 288 0x7fffffffffffff44376ca87a7fffffffffffff632146a62880000000000000bc59e242b2 <|
  consChunk 288 0x7fffffffffffffa819824a5a80000000000000a7c57ce86a80000000000000049ae2c292 <|
  consChunk 288 0x7fffffffffffffdbae39ed35800000000000006fbb26710d7fffffffffffff9a3611582e <|
  consChunk 288 0x7fffffffffffffb31184c6aa7fffffffffffffdfbaf225597fffffffffffff96b298f84a <|
  consChunk 288 0x80000005ffc377dee3dce4f2800000066064296632098356800000000000000d4ef1d7ff <|
  consChunk 288 0x80000000f14644ff5723605d80000001d6b045fc7dbbae5b80000003ec29ed96d105602c <|
  consChunk 288 0x800000000bcfc4b42ae53d968000000067af215ca47d43b9800000009b41f2eb4a2e11f6 <|
  consChunk 288 0x800000001261481e7a9c45998000000028659a63e19eeccf800000004bab4ef9d88274b2 <|
  consChunk 288 0x8000000007d57bf9bc36b936800000000a7681fca51fa67180000000050cca1d98a5d33c <|
  consChunk 288 0x8000000007863421e3973adf80000000004ca557c5ad924f800000000a53cd335ae438fb <|
  consChunk 288 0x8000000003663253905401b38000000002842feafc1a561580000000022441c0a99d34c8 <|
  consChunk 288 0x80000000005ae10a92eb3c498000000003992bcd70380a6a80000000005d9ba2b72e1d6a <|
  consChunk 288 0x8000000000000001065f925580000000002ddf8d2fc162368000000002524ca7bff57ef0 <|
  0x80000000000cd5ed5cce337180000000000cd95e28d801a2800000000000000006c55d06

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3539` pass. -/
theorem node3539_first : firstCheck 3539 node3539 = true := by
  cega

/-- The fields `13` to `24` of the node `3539` pass. -/
theorem node3539_second : fieldsCheck 13 12 3539 node3539 = true := by
  cega

/-- The stored value of the node `3540`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3540 : ℕ :=
  consChunk 288 0x80000000000007503b76f25680000000000009268b4c2afd7ffffffffffff691d83e3aab <|
  consChunk 288 0x80000000000002d3528a7c227ffffffffffffc89157089bc7ffffffffffffb16b6154822 <|
  consChunk 288 0x7ffffffffffffdf6be23f3d080000000000000d54e14f5d07ffffffffffffda4fb987d8e <|
  consChunk 288 0x800000000000007593fa19ea7fffffffffffff0b66c18ab78000000000000172af47470e <|
  consChunk 288 0x7fffffffffffff4595c112997fffffffffffff63879ca85b80000000000000bb1c787772 <|
  consChunk 288 0x7fffffffffffffa84eca3f7880000000000000a704edd4ff80000000000000052d201651 <|
  consChunk 288 0x7fffffffffffffdc6c03bd7a80000000000000700a04d5347fffffffffffff9ad8cd7bc0 <|
  consChunk 288 0x7fffffffffffffb391bed0f27fffffffffffffdfd6b4245a7fffffffffffff96b1fcc5e9 <|
  consChunk 288 0x80000006021e903ed8b6ce7f8000000661cb0b630c513714800000000000000de7039bb0 <|
  consChunk 288 0x80000000f27024586d10bf0b80000001d8ee9803ac4e60b480000003ef4efce1ce980211 <|
  consChunk 288 0x800000000bd450e4797999b18000000067caf1b28ee0dc46800000009ba809cd7f6a4256 <|
  consChunk 288 0x80000000127e97f995b073478000000028aa51c747db51ff800000004beac16b6d8878b7 <|
  consChunk 288 0x8000000007ddd7f468af9fd1800000000a74ee891849295580000000051286d8afabb364 <|
  consChunk 288 0x80000000078dfd6ec2fb55d380000000004dab791c63f581800000000a5043911f378311 <|
  consChunk 288 0x800000000370afb184012589800000000284d5cdfe99ef98800000000227272e9aba2357 <|
  consChunk 288 0x80000000005aa13d47f5573180000000039cd29c2b8c38d480000000005c07f19efcba80 <|
  consChunk 288 0x800000000000000101a4b0f580000000002f34f3dec74f4e80000000025175f3523d4ff6 <|
  0x80000000000cd55010db2eb280000000000cd8b643f4983c800000000000000006b458dc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3540` pass. -/
theorem node3540_first : firstCheck 3540 node3540 = true := by
  cega

/-- The fields `13` to `24` of the node `3540` pass. -/
theorem node3540_second : fieldsCheck 13 12 3540 node3540 = true := by
  cega

/-- The stored value of the node `3541`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3541 : ℕ :=
  consChunk 288 0x80000000000007484d7bf5338000000000000919812bc4a77ffffffffffff6a02d0d6f97 <|
  consChunk 288 0x80000000000002d06ad1d1237ffffffffffffc8af1db7f347ffffffffffffb19e46e1f1b <|
  consChunk 288 0x7ffffffffffffdf8d8c950d680000000000000d413466e4e7ffffffffffffda83f64e07d <|
  consChunk 288 0x80000000000000756fa956b57fffffffffffff0b9f73903f80000000000001724f454715 <|
  consChunk 288 0x7fffffffffffff46f35975ed7fffffffffffff63f08b03ff80000000000000b9e5d8a65f <|
  consChunk 288 0x7fffffffffffffa88cd94ddf80000000000000a6406a9c2c8000000000000005c05add40 <|
  consChunk 288 0x7fffffffffffffdd2b0e8484800000000000007051a38c557fffffffffffff9b7b06b89a <|
  consChunk 288 0x7fffffffffffffb40c66aed77fffffffffffffdffa9809f77fffffffffffff96af8f6ab2 <|
  consChunk 288 0x80000006047091018a2e9045800000066328dfcf1415e7cc800000000000000e78cdf04c <|
  consChunk 288 0x80000000f39abce7fbc9abee80000001db2bfd75a41a2d5880000003f26e3a30f4fb0054 <|
  consChunk 288 0x800000000bd8b431184648928000000067e5eacb2ad49ea3800000009c0e84195891b63c <|
  consChunk 288 0x80000000129c562517517a9b8000000028eee89a39f99808800000004c28cc648837387e <|
  consChunk 288 0x8000000007e62a30add42a7c800000000a73a2bafb7bf4388000000005186f98f9d876e3 <|
  consChunk 288 0x80000000079588e40612a09180000000004eb762b51e8eb2800000000a4c89d5d09331f4 <|
  consChunk 288 0x80000000037b2f8eaeb31c6080000000028580981ba2c935800000000229d04dea36f4a9 <|
  consChunk 288 0x80000000005a480a11c01c2c8000000003a0b2538eedf67980000000005a7211bd660185 <|
  consChunk 288 0x8000000000000000fd0084028000000000308be08550d6da800000000250ad7af3b09984 <|
  0x80000000000cd4a9211aa1d980000000000cd804d1f10b6a800000000000000006a371a0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3541` pass. -/
theorem node3541_first : firstCheck 3541 node3541 = true := by
  cega

/-- The fields `13` to `24` of the node `3541` pass. -/
theorem node3541_second : fieldsCheck 13 12 3541 node3541 = true := by
  cega

/-- The stored value of the node `3542`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3542 : ℕ :=
  consChunk 288 0x80000000000007404e95e68e800000000000090c6e3dc3e07ffffffffffff6ae89b7e3d0 <|
  consChunk 288 0x80000000000002cd832a4f867ffffffffffffc8cd810c2f87ffffffffffffb1d2500d33e <|
  consChunk 288 0x7ffffffffffffdfafd7a548080000000000000d2d7a9ec6f7ffffffffffffdab843a3417 <|
  consChunk 288 0x80000000000000754ded8a487fffffffffffff0bd8a6b3ee8000000000000171e5129631 <|
  consChunk 288 0x7fffffffffffff485013a3887fffffffffffff645c160bc980000000000000b8b5d4b05b <|
  consChunk 288 0x7fffffffffffffa8d39395bb80000000000000a5780dd22d8000000000000006546e7f38 <|
  consChunk 288 0x7fffffffffffffddeb07b41b800000000000007091bcf8257fffffffffffff9c1cb7883e <|
  consChunk 288 0x7fffffffffffffb4817e23027fffffffffffffe0265aa0e67fffffffffffff96abb1a26a <|
  consChunk 288 0x8000000606b93e9f1af20d0c80000006647d7184573ad8ff800000000000000f042c771a <|
  consChunk 288 0x80000000f4c5fd19faaf54da80000001dd6853b688ebd99e80000003f5876f4dc68f0050 <|
  consChunk 288 0x800000000bdcede470d977428000000068000862dd48a93c800000009c755915fa66b595 <|
  consChunk 288 0x8000000012ba7f09392484bb80000000293353887984bebe800000004c65652768d289e2 <|
  consChunk 288 0x8000000007ee722be88354ac800000000a729f5bd5e8400280000000051e83eff08bc431 <|
  consChunk 288 0x80000000079cd5efd91a22e180000000004fc97bd95ef0d6800000000a48a2bf44fd9451 <|
  consChunk 288 0x800000000385ada04e02dabc8000000002863089c0e71a0680000000022c3b28a4950264 <|
  consChunk 288 0x800000000059d579c1c40e858000000003a4ca15c5b03a40800000000058db312bf5d903 <|
  consChunk 288 0x8000000000000000f872a52a800000000031e32d53d8e0ee80000000024ff4cd628e62d9 <|
  0x80000000000cd3f84249953380000000000cd7498759379f80000000000000000692a729

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3542` pass. -/
theorem node3542_first : firstCheck 3542 node3542 = true := by
  cega

/-- The fields `13` to `24` of the node `3542` pass. -/
theorem node3542_second : fieldsCheck 13 12 3542 node3542 = true := by
  cega

/-- The stored value of the node `3543`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3543 : ℕ :=
  consChunk 288 0x80000000000007383e4806db80000000000008ff51eb451c7ffffffffffff6bceec0ca1a <|
  consChunk 288 0x80000000000002ca9b0dd6ae7ffffffffffffc8ec8993dfe7ffffffffffffb20783f1460 <|
  consChunk 288 0x7ffffffffffffdfd2c5a235d80000000000000d19b2add327ffffffffffffdaeca5e1419 <|
  consChunk 288 0x80000000000000752e7b47fa7fffffffffffff0c12d43798800000000000017170589b7b <|
  consChunk 288 0x7fffffffffffff49abdc53287fffffffffffff64ca44274a80000000000000b78c2dae1c <|
  consChunk 288 0x7fffffffffffffa922e2c90d80000000000000a4abe9adcd8000000000000006e93a1f8d <|
  consChunk 288 0x7fffffffffffffdeab9be0568000000000000070ca07078f7fffffffffffff9cbddd8da3 <|
  consChunk 288 0x7fffffffffffffb4f1107c787fffffffffffffe059b35f9c7fffffffffffff96a6cafa32 <|
  consChunk 288 0x8000000608f87b8513df933b8000000665c8a9c9ed3a0333800000000000000f8901ac8a <|
  consChunk 288 0x80000000f5f1da67e4f0225e80000001dfa383a5c4879fe080000003f89a7b9b1f5be381 <|
  consChunk 288 0x800000000be0fdd76c8076688000000068194aac55222163800000009cdc85ab1445c2bd <|
  consChunk 288 0x8000000012d9101a18b243c0800000002977896202e9446f800000004ca084c9c6883cf9 <|
  consChunk 288 0x8000000007f6af5b8661c1f3800000000a71e5e254974daa800000000524c3bd8fb97e62 <|
  consChunk 288 0x8000000007a3e4686b28a0cf800000000050e2314379ddbf800000000a4491b72683224b <|
  consChunk 288 0x80000000039025ca6fb74def800000000286e5e09f14c7ec80000000022e662cec9ad66f <|
  consChunk 288 0x80000000005949a0dbd127878000000003a919100130b0e78000000000574469d4c1d7f1 <|
  consChunk 288 0x8000000000000000f3faafea80000000003339a36d160db880000000024f4d75687a5dba <|
  0x80000000000cd33d5b8e194080000000000cd6844b22940080000000000000000681f94c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3543` pass. -/
theorem node3543_first : firstCheck 3543 node3543 = true := by
  cega

/-- The fields `13` to `24` of the node `3543` pass. -/
theorem node3543_second : fieldsCheck 13 12 3543 node3543 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
