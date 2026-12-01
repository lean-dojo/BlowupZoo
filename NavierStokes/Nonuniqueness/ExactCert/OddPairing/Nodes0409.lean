/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0397
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3272` to `3279` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3272` to `3279`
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

* `node3272` to `node3279`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3272_first`, `_second` to `node3279_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3272`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3272 : ℕ :=
  consChunk 288 0x8000000000000082f2e72eb98000000000000e9d39ace3b27ffffffffffff0014ff6886a <|
  consChunk 288 0x80000000000000900b3789a17ffffffffffffbd9e9fc79e4800000000000009f5a9b5cd7 <|
  consChunk 288 0x7ffffffffffffda527a02cbd80000000000000d669c0ac2a80000000000000ac3bf2caa6 <|
  consChunk 288 0x800000000000009185c6bea88000000000000032aa3c50207fffffffffffffc911af7225 <|
  consChunk 288 0x7fffffffffffff871b52b57b7fffffffffffffcd6c791c3680000000000000e9024b41d6 <|
  consChunk 288 0x8000000000000005df85e97e7fffffffffffff606394970480000000000000931244ff58 <|
  consChunk 288 0x7fffffffffffffebf8fe88b680000000000000d7df7f0f9a7fffffffffffffbb3d11e0cf <|
  consChunk 288 0x8000000000000054d1c4485b7fffffffffffffeb37fe1b217ffffffffffffff2ac948efc <|
  consChunk 288 0x800000029d8d6dc8b88c3cc6800000029041cd120136edb7800000000000003c06f14437 <|
  consChunk 288 0x800000004484f2692456023980000000564ee6b808a8d71a80000000d2de84e0d7e2b8a5 <|
  consChunk 288 0x800000000324239dfd75456e80000000145e6a2b9ecfa3a4800000002fd742cade57d159 <|
  consChunk 288 0x8000000003e034f291111355800000000b98620f350144a880000000107bd76ccea3204e <|
  consChunk 288 0x800000000193effc15d1df1a8000000003ffd06bf8ebda588000000000e83ce52aff6dce <|
  consChunk 288 0x8000000001c352df668f90b180000000003cfada706b437e80000000025900f1aa2b6f37 <|
  consChunk 288 0x8000000000fb472fdfc0849b8000000001709cb6fa34356880000000004230d0c2182977 <|
  consChunk 288 0x800000000037fdf36eefa0f78000000000c8ff61b1b1502e8000000000236aa2898301ca <|
  consChunk 288 0x800000000000010610a2899780000000003e9ec3a844081d80000000009e4d319f982cf0 <|
  0x800000000008d24ac6bb3b89800000000008f7957ec3904580000000000000009cf1d0f7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3272` pass. -/
theorem node3272_first : firstCheck 3272 node3272 = true := by
  cega

/-- The fields `13` to `24` of the node `3272` pass. -/
theorem node3272_second : fieldsCheck 13 12 3272 node3272 = true := by
  cega

/-- The stored value of the node `3273`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3273 : ℕ :=
  consChunk 288 0x80000000000000ae78fd5d418000000000000f30010214e87fffffffffffefb03b9810eb <|
  consChunk 288 0x80000000000000a67b959f9e7ffffffffffffbab53b36443800000000000008a34fcaf57 <|
  consChunk 288 0x7ffffffffffffd904d74ab0980000000000000e0c9f3f7d580000000000000a2d003c9f8 <|
  consChunk 288 0x8000000000000091133fa76e800000000000002e105274937fffffffffffffd544f8fbc1 <|
  consChunk 288 0x7fffffffffffff7fb9dcd3237fffffffffffffcb71c7139880000000000000f4758dd088 <|
  consChunk 288 0x8000000000000008e60340537fffffffffffff6851705e2880000000000000965f7960e3 <|
  consChunk 288 0x7fffffffffffffec7212a71c80000000000000dae234b1ba7fffffffffffffbe676a40a3 <|
  consChunk 288 0x800000000000005711200b7c7fffffffffffffe6c38c539c7fffffffffffffe829e849d9 <|
  consChunk 288 0x800000029be69f6eea7a498f80000002913dec00c99c0671800000000000003a464e72f5 <|
  consChunk 288 0x8000000044575d6aa2b8b1938000000055e1f118499e47ef80000000d18ad5b2ea9a275c <|
  consChunk 288 0x80000000031debf6a2a07924800000001455ec1c52886f04800000002f8182d0b1209dd4 <|
  consChunk 288 0x8000000003e16ff148f48776800000000b7d4a6c07a4304280000000106e24e9389d19a1 <|
  consChunk 288 0x80000000019240259976a59a8000000003f9d499948786b08000000000e78fd1ab9d36c4 <|
  consChunk 288 0x8000000001c25c0d8092644580000000003cf91a2d17730380000000025466cb0b13d5c9 <|
  consChunk 288 0x8000000000f94ce20666bc3a80000000016e77e019613ebb8000000000435d5225c4d23d <|
  consChunk 288 0x800000000037ecdcfccede598000000000c8c91a8f8cd51e8000000000227de0cab9be20 <|
  consChunk 288 0x80000000000000ff07b248ad80000000003d2ee988318de780000000009cee41a82fdb56 <|
  0x800000000008d939b696d001800000000008ff3054ca741b80000000000000009a1a8570

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3273` pass. -/
theorem node3273_first : firstCheck 3273 node3273 = true := by
  cega

/-- The fields `13` to `24` of the node `3273` pass. -/
theorem node3273_second : fieldsCheck 13 12 3273 node3273 = true := by
  cega

/-- The stored value of the node `3274`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3274 : ℕ :=
  consChunk 288 0x80000000000000daf254b8088000000000000fbe664430777fffffffffffef61e173478e <|
  consChunk 288 0x80000000000000bdbe7f81817ffffffffffffb7e18430bf78000000000000074d0e8cb4a <|
  consChunk 288 0x7ffffffffffffd7c044cd67b80000000000000eac9b703d2800000000000009995c03553 <|
  consChunk 288 0x800000000000009068c44c278000000000000029d0d087387fffffffffffffe2249dbd21 <|
  consChunk 288 0x7fffffffffffff78086ef2d67fffffffffffffc96de2c5f480000000000000ffb117713e <|
  consChunk 288 0x800000000000000c2576d1647fffffffffffff702f3ac2898000000000000099567b9a5f <|
  consChunk 288 0x7fffffffffffffed374d3d2a80000000000000dda1a2b2fc7fffffffffffffc151a4deaf <|
  consChunk 288 0x80000000000000592731c32b7fffffffffffffe286fda7a27fffffffffffffdd9ff7c65c <|
  consChunk 288 0x800000029a61ba7de6a997ae80000002924e1d54b6286bb18000000000000038e6d03bc0 <|
  consChunk 288 0x80000000442eda4c87ad4196800000005580d9ca6e7f481580000000d05a50a0b0d903e1 <|
  consChunk 288 0x800000000317fd2ec8b232ec80000000144fa95e7d39df4f800000002f343a70f0e4eaa7 <|
  consChunk 288 0x8000000003e31c5d9221ab58800000000b643e7bd3cd1eb6800000001061c8637502d579 <|
  consChunk 288 0x800000000190ca0f310d07dd8000000003f43562c62600188000000000e7061f6a9a8afb <|
  consChunk 288 0x8000000001c19e81039aef2680000000003ce5246c2c39be800000000250302cc3da62af <|
  consChunk 288 0x8000000000f75238690c9ea780000000016c7f6085a5f5958000000000449f9b20e02932 <|
  consChunk 288 0x800000000037cb1d902c21368000000000c8aa1d654f86838000000000219dd36068ecc3 <|
  consChunk 288 0x80000000000000f8326f7f3280000000003bc61770314e5a80000000009bb9e3b8b3704a <|
  0x800000000008e0a8f5b3df8980000000000906a6af7845108000000000000000974b2774

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3274` pass. -/
theorem node3274_first : firstCheck 3274 node3274 = true := by
  cega

/-- The fields `13` to `24` of the node `3274` pass. -/
theorem node3274_second : fieldsCheck 13 12 3274 node3274 = true := by
  cega

/-- The stored value of the node `3275`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3275 : ℕ :=
  consChunk 288 0x800000000000010819e2d4cf800000000000104833ddd01b7fffffffffffef1658c865ca <|
  consChunk 288 0x80000000000000d5ad38bc2f7ffffffffffffb5250ebb614800000000000005f52d7c6e4 <|
  consChunk 288 0x7ffffffffffffd685f73e04880000000000000f462b83de0800000000000009097293fc6 <|
  consChunk 288 0x800000000000008f8244e9908000000000000025e9f733fc7fffffffffffffef9bf7d847 <|
  consChunk 288 0x7fffffffffffff7010ec00147fffffffffffffc764fd1b2a800000000000010aa614e7a8 <|
  consChunk 288 0x800000000000000f99292db47fffffffffffff77fba23e93800000000000009bf76ab371 <|
  consChunk 288 0x7fffffffffffffee41e469f880000000000000e014c2e0c97fffffffffffffc40039ab4f <|
  consChunk 288 0x800000000000005b144b3a487fffffffffffffde86d23a877fffffffffffffd3138440f5 <|
  consChunk 288 0x8000000298fc4b11caf67419800000029371a13733dbc6e28000000000000037e3645c2c <|
  consChunk 288 0x80000000440b03008b6da11580000000552b01e62f01f6f780000000cf4b206df64046ec <|
  consChunk 288 0x800000000312510b46b4610280000000144b8789680601ec800000002eeefe20d0527246 <|
  consChunk 288 0x8000000003e536ae07d5323e800000000b4d2ae9fee5d8258000000010569ec081b530dd <|
  consChunk 288 0x80000000018f8ad500b87c258000000003eee5a03930af1d8000000000e69e269591803e <|
  consChunk 288 0x8000000001c11767ff2fd67480000000003cbf8a5a5fdc9480000000024c5b62dfecb4af <|
  consChunk 288 0x8000000000f553a0f85a477380000000016ab15c211368af800000000045f75061a9dc55 <|
  consChunk 288 0x80000000003798293c0b954d8000000000c8a25205181557800000000020cacbeb1ce966 <|
  consChunk 288 0x80000000000000f18f6303b980000000003a656e6a26099880000000009aae49f93ceb87 <|
  0x800000000008e8248cba92ef8000000000090e8fecab37f980000000000000009483d6b2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3275` pass. -/
theorem node3275_first : firstCheck 3275 node3275 = true := by
  cega

/-- The fields `13` to `24` of the node `3275` pass. -/
theorem node3275_second : fieldsCheck 13 12 3275 node3275 = true := by
  cega

/-- The stored value of the node `3276`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3276 : ℕ :=
  consChunk 288 0x8000000000000135b1ffd74680000000000010cd3e31ad857fffffffffffeecdb3300ea8 <|
  consChunk 288 0x80000000000000ee24cf9b227ffffffffffffb28128258068000000000000049da994eb2 <|
  consChunk 288 0x7ffffffffffffd556f5a2faa80000000000000fd8fe158d18000000000000087dc0c72f8 <|
  consChunk 288 0x800000000000008e5cd0fe8480000000000000225909febd7ffffffffffffffd981adbe0 <|
  consChunk 288 0x7fffffffffffff67dc9c54427fffffffffffffc55ac57b6f8000000000000115476c67b2 <|
  consChunk 288 0x80000000000000133be524da7fffffffffffff7fb5e72569800000000000009e428bf475 <|
  consChunk 288 0x7fffffffffffffef8b2c6d2f80000000000000e233cdf6d37fffffffffffffc6774c37b4 <|
  consChunk 288 0x800000000000005cd83fc4107fffffffffffffdac712cdc77fffffffffffffc889360c32 <|
  consChunk 288 0x8000000297b415ede57ae2eb8000000294a7c77b10c3aa2c8000000000000037369f1517 <|
  consChunk 288 0x8000000043eb79abcd6ec0ed8000000054dfd41465e9631f80000000ce5b8c039761184b <|
  consChunk 288 0x80000000030ce1e8905216028000000014496dbee0185c8f800000002eb167c1fa208882 <|
  consChunk 288 0x8000000003e7bb68705a8e3e800000000b37fcfbc9ff6aaf80000000104c879e41ae5432 <|
  consChunk 288 0x80000000018e7fc762214b7e8000000003e9d90c7bf683378000000000e6567cf8e9ae1c <|
  consChunk 288 0x8000000001c0c4161f29e69580000000003c88f22e08793b800000000248e69ca54c3c32 <|
  consChunk 288 0x8000000000f34e11fc6503368000000001690c0cbcca650980000000004763e8487e5413 <|
  consChunk 288 0x80000000003753a93b0b4d2e8000000000c8b18eb0b19a5c80000000002004fb1049f279 <|
  consChunk 288 0x80000000000000eb1d1ea4518000000000390de7d32b4efb800000000099c9a78b37ebc9 <|
  0x800000000008efebdbae6cc5800000000009167afef55d4c800000000000000091c4bf59

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3276` pass. -/
theorem node3276_first : firstCheck 3276 node3276 = true := by
  cega

/-- The fields `13` to `24` of the node `3276` pass. -/
theorem node3276_second : fieldsCheck 13 12 3276 node3276 = true := by
  cega

/-- The stored value of the node `3277`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3277 : ℕ :=
  consChunk 288 0x80000000000001638493d67f800000000000114d637d2ca47fffffffffffee87fc685dce <|
  consChunk 288 0x8000000000000107066875e87ffffffffffffaff6d348b3b80000000000000348310dcc3 <|
  consChunk 288 0x7ffffffffffffd434154111380000000000001064d6c6c82800000000000007f69ba031e <|
  consChunk 288 0x800000000000008cf6b66680800000000000001f1a1b5326800000000000000c081ee82d <|
  consChunk 288 0x7fffffffffffff5f73fa976e7fffffffffffffc352762dc9800000000000011f89ed030b <|
  consChunk 288 0x800000000000001707dc66327fffffffffffff875deafe9d80000000000000a0382e69d0 <|
  consChunk 288 0x7ffffffffffffff10cb5957c80000000000000e3f85775997fffffffffffffc8bab348bc <|
  consChunk 288 0x800000000000005e7269cd497fffffffffffffd74b69cfca7fffffffffffffbe05888af9 <|
  consChunk 288 0x8000000296871853aed7f7308000000295eff1feea1712548000000000000036dab4f925 <|
  consChunk 288 0x8000000043cfe8eba6f50b8780000000549ec45d659c889a80000000cd89f5dffed45f3f <|
  consChunk 288 0x800000000307aabefba9fa1880000000144944ae098e69a3800000002e7b16d0371723a3 <|
  consChunk 288 0x8000000003eaa72f94d8b7d8800000000b24a2a800c3f28d800000001043657edd870360 <|
  consChunk 288 0x80000000018da667304d45f58000000003e5045b23ef55aa8000000000e62def3d467e25 <|
  consChunk 288 0x8000000001c0a207ae30cc7d80000000003c4214a8d06308800000000245cff56053cda5 <|
  consChunk 288 0x8000000000f13f0e8c0437ef8000000001678dc1244641bb800000000048e4a9b4deb5f2 <|
  consChunk 288 0x800000000036fd79213f62798000000000c8d7989903213180000000001f4c7333132e98 <|
  consChunk 288 0x80000000000000e4da3d10f8800000000037c053286327cf8000000000990a30ad5abc85 <|
  0x800000000008f7f1a9868e958000000000091e90c0702c2580000000000000008f0dec31

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3277` pass. -/
theorem node3277_first : firstCheck 3277 node3277 = true := by
  cega

/-- The fields `13` to `24` of the node `3277` pass. -/
theorem node3277_second : fieldsCheck 13 12 3277 node3277 = true := by
  cega

/-- The stored value of the node `3278`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3278 : ℕ :=
  consChunk 288 0x800000000000019162e3558680000000000011c88b61dad47fffffffffffee453a8208be <|
  consChunk 288 0x8000000000000120373bfb8a7ffffffffffffad86c9d3daf800000000000001f62477652 <|
  consChunk 288 0x7ffffffffffffd31df98fccf800000000000010e98e1023b800000000000007742fee29a <|
  consChunk 288 0x800000000000008b4f82cfcd800000000000001c2805c97a800000000000001add32fa04 <|
  consChunk 288 0x7fffffffffffff56dea225ec7fffffffffffffc14edf215080000000000001296456bb47 <|
  consChunk 288 0x800000000000001af6a52be67fffffffffffff8ef42dcf9780000000000000a1d89e3c9d <|
  consChunk 288 0x7ffffffffffffff2c05bdea980000000000000e55d522d597fffffffffffffcacdff6115 <|
  consChunk 288 0x800000000000005fe1b5f3ba7fffffffffffffd4172f0ab97fffffffffffffb38cc2961f <|
  consChunk 288 0x80000002957387b6a8a2e77e800000029749966f740f7da68000000000000036c97f22b3 <|
  consChunk 288 0x8000000043b8041f22b392628000000054675022979d5d4b80000000ccd4dbb3e83901f7 <|
  consChunk 288 0x800000000302a726e1ffe44a80000000144af6a533699aeb800000002e4bb09a04370b7c <|
  consChunk 288 0x8000000003edf6d325c74a04800000000b130ab583f7fe0680000000103b1df2b24af2f6 <|
  consChunk 288 0x80000000018cfc623f79ed6c8000000003e05d4e347f925c8000000000e6237c3b6df5a2 <|
  consChunk 288 0x8000000001c0aee53c70c46a80000000003bebbabc892f90800000000243157ee7b8f59d <|
  consChunk 288 0x8000000000ef24a9b2a33ccf80000000016634dc4eaf20de80000000004a78ac440c4a42 <|
  consChunk 288 0x80000000003695a41703ef4e8000000000c9142505969cee80000000001ea12af1d33a07 <|
  consChunk 288 0x80000000000000dec561c3f08000000000367d5465b8582d8000000000986e1b62760848 <|
  0x8000000000090014f976b9a080000000000926d0c04a4c8480000000000000008c5f8be9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3278` pass. -/
theorem node3278_first : firstCheck 3278 node3278 = true := by
  cega

/-- The fields `13` to `24` of the node `3278` pass. -/
theorem node3278_second : fieldsCheck 13 12 3278 node3278 = true := by
  cega

/-- The stored value of the node `3279`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3279 : ℕ :=
  consChunk 288 0x80000000000001bf24f2d524800000000000123ea60d71cf7fffffffffffee056e74b789 <|
  consChunk 288 0x8000000000000139a041dec27ffffffffffffab31830d5e7800000000000000a89da625c <|
  consChunk 288 0x7ffffffffffffd215188c7a7800000000000011670f69b42800000000000006f6868586e <|
  consChunk 288 0x800000000000008967e4f09f80000000000000197c9647b1800000000000002a0a7132cf <|
  consChunk 288 0x7fffffffffffff4e2361c8307fffffffffffffbf526efa7a8000000000000132cf37aa1e <|
  consChunk 288 0x800000000000001f015337b27fffffffffffff9679b7d75080000000000000a324293dde <|
  consChunk 288 0x7ffffffffffffff4a0471c7580000000000000e65efb7a127fffffffffffffccb4801443 <|
  consChunk 288 0x800000000000006124b437fc7fffffffffffffd12d6496807fffffffffffffa922fc2945 <|
  consChunk 288 0x800000029477d068f59bee9d8000000298b43eb34c37115b8000000000000036fc8aaeb0 <|
  consChunk 288 0x8000000043a38780f8784b68800000005438fe1fd47426ce80000000cc3ad5e1856e229e <|
  consChunk 288 0x8000000002fdd35911519adb80000000144e6fa6a3664e09800000002e22e064eea6787f <|
  consChunk 288 0x8000000003f1a75cf560ab13800000000b0324d6a8a34c3a80000000103399ad4c30aa26 <|
  consChunk 288 0x80000000018c7f900f5f43ec8000000003dbdac35b31ffb98000000000e63651c8a58b99 <|
  consChunk 288 0x8000000001c0e8866a3691a080000000003b86bb7d6dab3b800000000240b54acfcd3ccc <|
  consChunk 288 0x8000000000ecfd86a743d773800000000164ffd4a429c8e580000000004c1eda508a6999 <|
  consChunk 288 0x8000000000361c6261dd19058000000000c966da4cff7f3b80000000001e02ff261a54f1 <|
  consChunk 288 0x80000000000000d8dd38e80e80000000003545634e1e29b9800000000097f3a0558f31a3 <|
  0x8000000000090854837770928000000000092f130b8a3bba800000000000000089d29e04

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3279` pass. -/
theorem node3279_first : firstCheck 3279 node3279 = true := by
  cega

/-- The fields `13` to `24` of the node `3279` pass. -/
theorem node3279_second : fieldsCheck 13 12 3279 node3279 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
