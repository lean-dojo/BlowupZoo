/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0868
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7040` to `7047` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7040` to `7047`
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

* `node7040` to `node7047`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7040_first`, `_second` to `node7047_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7040`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7040 : ℕ :=
  consChunk 288 0x7ffffffffffff6c843baf8a57fffffffffffd97b955252ec8000000000008b953f183946 <|
  consChunk 288 0x8000000000001673e1cc949f8000000000001d62897c415e7ffffffffffff44cb9f1aedf <|
  consChunk 288 0x7fffffffffffef1847db30868000000000000e1d44c49df88000000000001fabc0b92b0e <|
  consChunk 288 0x80000000000016451b17a7337ffffffffffff7cb7ec281c07fffffffffffeb5516e9773c <|
  consChunk 288 0x7ffffffffffff4d8310bd2987ffffffffffffccc7166f8587fffffffffffe4bc631512b1 <|
  consChunk 288 0x800000000000116c4d47d4f680000000000001721445d4347ffffffffffff02875e89fff <|
  consChunk 288 0x8000000000000c7d7adb98e2800000000000040e53d57e937fffffffffffff1e008310e3 <|
  consChunk 288 0x80000000000002052f0bfe227fffffffffffef1d402f5a20800000000000003f2796250c <|
  consChunk 288 0x8000000974d74fa4605832d480000005077dad7e52b343257ffffffffffff0b68765ae1f <|
  consChunk 288 0x800000017141254ce96edb1b8000000143e8b552b8073ba5800000039199fa918215ce0a <|
  consChunk 288 0x800000000c2e664d293dd5bc800000007ef21547d61082b5800000008748cc5f26297f3f <|
  consChunk 288 0x800000001a964a688245f7e3800000002a268888635db5a0800000003ab2d575c53e2180 <|
  consChunk 288 0x8000000004fbb41b8f70ad30800000000ffa59fa1dacffa4800000000140b6fd101cc8a8 <|
  consChunk 288 0x80000000067b54297e975058800000000113619b4bcab51c800000000bb5731b6bb9f524 <|
  consChunk 288 0x80000000058a5d76c6ca9cb8800000000214ba69d0fce1ec80000000016a2ec075991ae1 <|
  consChunk 288 0x80000000002bad43f7d9a1c28000000002d0c6131b8d09858000000001624ddd0a25e453 <|
  consChunk 288 0x8000000000001e63f95f548c80000000002f6c34b2a2fcd98000000002c1352a97a4ca60 <|
  0x8000000000157507761ed53e800000000016597d8a5d49208000000000000004f913a607

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7040` pass. -/
theorem node7040_first : firstCheck 7040 node7040 = true := by
  cega

/-- The fields `13` to `24` of the node `7040` pass. -/
theorem node7040_second : fieldsCheck 13 12 7040 node7040 = true := by
  cega

/-- The stored value of the node `7041`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7041 : ℕ :=
  consChunk 288 0x7fffffffffffe3e3986497ee7fffffffffffb79498437fee800000000000a99b7654a9c3 <|
  consChunk 288 0x800000000000103668b1081d8000000000002acbcf88d02e7fffffffffffff009f42116a <|
  consChunk 288 0x7ffffffffffff36d4b4211928000000000000cea8ee5022e8000000000002817f286569f <|
  consChunk 288 0x8000000000001790d97bcac77ffffffffffffb8867cd252f7fffffffffffe6d6cabcaded <|
  consChunk 288 0x7ffffffffffff71aacccf3457ffffffffffffdc9966ca92f7fffffffffffe136a1fefd35 <|
  consChunk 288 0x80000000000012ab255e7cbb800000000000003f8c1038ba7fffffffffffee64f743d9cd <|
  consChunk 288 0x8000000000000e56ea4a81e5800000000000022f664bdf707fffffffffffffa26eac1424 <|
  consChunk 288 0x800000000000036485a742d47fffffffffffedf7baaad67280000000000000f8f1598721 <|
  consChunk 288 0x8000000ab760e3c3d6c17b7c80000005ae2fa039f22709f17fffffffffffefca401a43cf <|
  consChunk 288 0x800000019f7e42d703a3ad42800000016f438f9b856147a780000004040fc770dbfd2659 <|
  consChunk 288 0x800000000e00b2e1a53ecded800000008e5c17e477a3e5b9800000009999335301817fa1 <|
  consChunk 288 0x800000001e080e97b36d8e81800000002f4e2df0259bf2c0800000004296de24a421277f <|
  consChunk 288 0x8000000005aa7c5e62f963418000000011bf28d4cb65ac92800000000180e49a361dc7e2 <|
  consChunk 288 0x80000000075be64a200bb03d8000000001289cab7f1bbafc800000000d431681db07258f <|
  consChunk 288 0x80000000063d4913ef79795280000000025e4b0d12fd10c3800000000189141e44e9f46a <|
  consChunk 288 0x80000000002e1c80be07776180000000033158a8b35a6ffe8000000001803e2fc8b3fc39 <|
  consChunk 288 0x8000000000001f72e63b27928000000000323c3402b64f1980000000031852a66587fe43 <|
  0x8000000000167ec650d5740d8000000000175ba7212dd6ee800000000000000519a4c829

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7041` pass. -/
theorem node7041_first : firstCheck 7041 node7041 = true := by
  cega

/-- The fields `13` to `24` of the node `7041` pass. -/
theorem node7041_second : fieldsCheck 13 12 7041 node7041 = true := by
  cega

/-- The stored value of the node `7042`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7042 : ℕ :=
  consChunk 288 0x7fffffffffffcefca7c075ba7fffffffffff92088ecf61c3800000000000ca565e8c7211 <|
  consChunk 288 0x800000000000092cbff2ce5e800000000000398b9854100b8000000000000af6f05d1a12 <|
  consChunk 288 0x7ffffffffffff84fa3f2c4108000000000000b82a7c94110800000000000314cccb3bdab <|
  consChunk 288 0x80000000000018e1a96cccb17fffffffffffffb4a1f73c787fffffffffffe1ef9c4534b0 <|
  consChunk 288 0x7ffffffffffff9a6994369277ffffffffffffee7f5ebd8227fffffffffffdd6cfdda75e9 <|
  consChunk 288 0x80000000000013f8fb676e6d7ffffffffffffee608c8c8a57fffffffffffec85b9ade05a <|
  consChunk 288 0x8000000000001050a84fdf6b800000000000001b300246f48000000000000037f93c67d6 <|
  consChunk 288 0x80000000000004e3fda76af77fffffffffffecc9e323f45380000000000001cb1a269006 <|
  consChunk 288 0x8000000c20e139fa5b3780ac8000000667027131e43ab1d17fffffffffffeed7d39c883a <|
  consChunk 288 0x80000001d2eedfde208f21da80000001a00f89f49308356f8000000483bbb90bf8438869 <|
  consChunk 288 0x8000000010149e0ef057bd2c800000009f71172fe876b37280000000ae43c6196dd38fa9 <|
  consChunk 288 0x8000000021e3ea5ad6e9e6158000000035078311df4f1d54800000004b7b0bcda282d0bc <|
  consChunk 288 0x80000000066f9723ca3a26518000000013b0624c85e066028000000001cd88be4eae36ec <|
  consChunk 288 0x800000000859407c1787260e80000000013ed0da3679ccae800000000f0158da02d12f4e <|
  consChunk 288 0x8000000007044983e63d37998000000002b151cd1228667e8000000001aa526275c9da20 <|
  consChunk 288 0x800000000030dcfa40eba71280000000039e9f0e44e134488000000001a012080c316a00 <|
  consChunk 288 0x80000000000020856dc27e2080000000003525221167d39b8000000003789471d32b066b <|
  0x8000000000178d996545623f80000000001870862f86e6bb80000000000000053ab40cf4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7042` pass. -/
theorem node7042_first : firstCheck 7042 node7042 = true := by
  cega

/-- The fields `13` to `24` of the node `7042` pass. -/
theorem node7042_second : fieldsCheck 13 12 7042 node7042 = true := by
  cega

/-- The stored value of the node `7043`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7043 : ℕ :=
  consChunk 288 0x7fffffffffffb7fc871124617fffffffffff68adf7b79928800000000000ede0a5a3d88e <|
  consChunk 288 0x800000000000014cf17782bb80000000000049b08877384d800000000000183eb756a877 <|
  consChunk 288 0x7ffffffffffffdc655299d1580000000000009e2bd00434c8000000000003b5269bf36c3 <|
  consChunk 288 0x8000000000001a36ccd043c980000000000004557823388c7fffffffffffdc9b828a2e6e <|
  consChunk 288 0x7ffffffffffffc7f81bab41c80000000000000294012406e7fffffffffffd95d63374293 <|
  consChunk 288 0x8000000000001555d07ef4997ffffffffffffd636c0f07ea7fffffffffffea8a4d18cffb <|
  consChunk 288 0x800000000000126b35b1e1677ffffffffffffdcf7fd4a5d780000000000000df7ef152cf <|
  consChunk 288 0x8000000000000684790c14667fffffffffffeb94786d549380000000000002b72b62955b <|
  consChunk 288 0x8000000db3e3022144e9275c8000000732d16b20014928527fffffffffffeddfe04c9952 <|
  consChunk 288 0x800000020be05e6eb88da1a680000001d6b2374ae5e2356480000005117552bf160c9154 <|
  consChunk 288 0x8000000012700148667e477380000000b247a36f86fd759280000000c576d2137d2f581e <|
  consChunk 288 0x800000002630ae46357f1286800000003b5ad8d60333576580000000557270f0515a3121 <|
  consChunk 288 0x80000000074cc06fd215fdb18000000015cfe2ed19310350800000000228689bf6da384b <|
  consChunk 288 0x800000000975ae170b0c7a76800000000155e68b192e5f628000000010f361111ca74ebc <|
  consChunk 288 0x8000000007e05c87bb4c929980000000030e90969d69381b8000000001cdf689d075b5a2 <|
  consChunk 288 0x80000000003401885bf8e0bb800000000419b354017996218000000001c1b47add883517 <|
  consChunk 288 0x800000000000219b349bb4ac8000000000382507d1d40ba48000000003e257f453de6fa6 <|
  0x800000000018aad47d4a670f8000000000198e367040e16e80000000000000055c3a2784

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7043` pass. -/
theorem node7043_first : firstCheck 7043 node7043 = true := by
  cega

/-- The fields `13` to `24` of the node `7043` pass. -/
theorem node7043_second : fieldsCheck 13 12 7043 node7043 = true := by
  cega

/-- The stored value of the node `7044`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7044 : ℕ :=
  consChunk 288 0x7fffffffffff9ecc5e9f39737fffffffffff3b5bba4b3187800000000001145491ca0be9 <|
  consChunk 288 0x7ffffffffffff88d131742478000000000005b492cff2eb080000000000026e6e177656a <|
  consChunk 288 0x80000000000003d85bd95e998000000000000807faf830158000000000004630d06d0523 <|
  consChunk 288 0x8000000000001b8f6c9dd84a800000000000097026ea6c607fffffffffffd6d67f3e2db3 <|
  consChunk 288 0x7fffffffffffffa8e5c07ce8800000000000018f296239947fffffffffffd505cf000c04 <|
  consChunk 288 0x80000000000016c19d0df30b7ffffffffffffbb58d9e73677fffffffffffe8725772e41a <|
  consChunk 288 0x80000000000014a6f3be30c17ffffffffffffb4a376c40a88000000000000199e4a23488 <|
  consChunk 288 0x8000000000000846c748c1147fffffffffffea5856a673cd80000000000003bebc37528e <|
  consChunk 288 0x8000000f72a7d2a9d77c076080000008124a1db8d355bbec7fffffffffffece319d7cdf2 <|
  consChunk 288 0x800000024a95d45c16ebd223800000021388d62e9afb1e0380000005adfd41ada90d7be0 <|
  consChunk 288 0x8000000015187ae1c37ad16680000000c6f2ba9862fec2c780000000df5d733b504ca350 <|
  consChunk 288 0x800000002af45f84795eeaf980000000424f632587f765ab80000000608ea89a77ae28ad <|
  consChunk 288 0x80000000084398183343a69580000000181f1f86e5cd54fa8000000002935f6d0fd24f76 <|
  consChunk 288 0x800000000ab35a61e273a3d580000000016dc1b5aec5382680000000131bf52d814b5901 <|
  consChunk 288 0x8000000008d24b42412fbb17800000000376bef30d6cdfa28000000001f408486094351a <|
  consChunk 288 0x8000000000379fb1f69fba3e8000000004a3a68cdd4fec878000000001e50802669918ef <|
  consChunk 288 0x80000000000022b3e2c3961680000000003b39c6fd9f6e99800000000455e0a3cca45f20 <|
  0x800000000019d37d4cfec53b80000000001aae485857332780000000000000057e2aba27

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7044` pass. -/
theorem node7044_first : firstCheck 7044 node7044 = true := by
  cega

/-- The fields `13` to `24` of the node `7044` pass. -/
theorem node7044_second : fieldsCheck 13 12 7044 node7044 = true := by
  cega

/-- The stored value of the node `7045`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7045 : ℕ :=
  consChunk 288 0x7fffffffffff835516681ead7fffffffffff09e89a55c88d8000000000013dcc65e44656 <|
  consChunk 288 0x7fffffffffffeee32397323b8000000000006e642f47fee480000000000036fe74387580 <|
  consChunk 288 0x8000000000000a8cc481afc580000000000005ef7f401e6d80000000000051f010d2019f <|
  consChunk 288 0x8000000000001cea8f80c1748000000000000f09e7ff81b27fffffffffffd09c8c1965e3 <|
  consChunk 288 0x800000000000032640e9b80a800000000000031b729c011e7fffffffffffd064450d1553 <|
  consChunk 288 0x800000000000183c5361e7817ffffffffffff9da325e26aa7fffffffffffe63d958fb4fe <|
  consChunk 288 0x8000000000001704235ff33c7ffffffffffff88946feb48a80000000000002681b32f60e <|
  consChunk 288 0x8000000000000a2ba92626567fffffffffffe91679a2db8680000000000004e377a7f92c <|
  consChunk 288 0x800000115f107f130e70ed648000000905e25527a26a5f427fffffffffffebe249a59b2c <|
  consChunk 288 0x800000028f452379617afb8c8000000256e4f8a6055c92508000000659f5e1c8a1c9c0d6 <|
  consChunk 288 0x8000000018134347b51461de80000000dd80e2ce236735a680000000fc1e1fc8b4c9df60 <|
  consChunk 288 0x800000003033f92046652c948000000049eae9bc6072d0dc800000006cdf396d2561742d <|
  consChunk 288 0x80000000095593e52a83706c800000001a9f109bd76da464800000000310562cb547a9ed <|
  consChunk 288 0x800000000c143f3f9aca537080000000018642590eab8acf80000000157d5c5e7fac6697 <|
  consChunk 288 0x8000000009da9e9a46ef12628000000003ea8432a70f5e8e80000000021c89705de8c276 <|
  consChunk 288 0x80000000003bcf70214f3cb880000000053d795479bce27c800000000209e67c25823986 <|
  consChunk 288 0x80000000000023cf259fd63e80000000003e611e956e08ab8000000004d3531cb512d6a0 <|
  0x80000000001afe197b38fdc580000000001bcf097376ec428000000000000005a07e0ee7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7045` pass. -/
theorem node7045_first : firstCheck 7045 node7045 = true := by
  cega

/-- The fields `13` to `24` of the node `7045` pass. -/
theorem node7045_second : fieldsCheck 13 12 7045 node7045 = true := by
  cega

/-- The stored value of the node `7046`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7046 : ℕ :=
  consChunk 288 0x7fffffffffff657eebc99cac7ffffffffffed42a82d2b6db8000000000016a62dfdbc11c <|
  consChunk 288 0x7fffffffffffe444dcd24c14800000000000831096d8f0448000000000004894d256c8e5 <|
  consChunk 288 0x80000000000011eac7d89374800000000000039646a548c88000000000005e9868f0b510 <|
  consChunk 288 0x8000000000001e470df990e28000000000001528017280497fffffffffffc9e98373e1d1 <|
  consChunk 288 0x80000000000006fb154c333880000000000004cff2ce6f897fffffffffffcb76c46e8387 <|
  consChunk 288 0x80000000000019c5e2c44b367ffffffffffff7cf0109e16a7fffffffffffe3ebdc2e5950 <|
  consChunk 288 0x8000000000001982e462988d7ffffffffffff58aa772b339800000000000034b26fa68c6 <|
  consChunk 288 0x8000000000000c33d5d7557b7fffffffffffe7cfffb62344800000000000062724377cef <|
  consChunk 288 0x800000137a85261ffb408ee08000000a0dce7b3d0d0aea467fffffffffffeade4f2bf263 <|
  consChunk 288 0x80000002da14106d95276c8b80000002a1090cd6a1ac53aa8000000715db9bf12a3c0a50 <|
  consChunk 288 0x800000001b64fef0ae58643880000000f5fb478457f68da6800000011bd921e761166e52 <|
  consChunk 288 0x8000000035f32cce1125603180000000523178903a0ab895800000007a70f228e188ad58 <|
  consChunk 288 0x800000000a83f0efef92536e800000001d501ea0b8bab99f8000000003a1395715954f7b <|
  consChunk 288 0x800000000d9a12c3196f5ca480000000019f45254bbf330680000000181940ca5778d92e <|
  consChunk 288 0x800000000af9940e7d64ba5a80000000046a7132be6a5ac88000000002477566b68d4095 <|
  consChunk 288 0x800000000040aac5d775d74d8000000005e813ad88934af28000000002302176a1a8b231 <|
  consChunk 288 0x80000000000024ecb20e4c8680000000004198aee7f6b9ca80000000055ab089605143a0 <|
  0x80000000001c28d2bf77465d80000000001cee977c06ed6a8000000000000005c3254ecd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7046` pass. -/
theorem node7046_first : firstCheck 7046 node7046 = true := by
  cega

/-- The fields `13` to `24` of the node `7046` pass. -/
theorem node7046_second : fieldsCheck 13 12 7046 node7046 = true := by
  cega

/-- The stored value of the node `7047`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7047 : ℕ :=
  consChunk 288 0x7fffffffffff4530f24f138b7ffffffffffe99f5ab27e8768000000000019a33cd206be1 <|
  consChunk 288 0x7fffffffffffd8a77bbe64e5800000000000995e17bd27918000000000005bba0fdeef1a <|
  consChunk 288 0x80000000000019f9edc9647c80000000000000f917646a6d8000000000006c327008a554 <|
  consChunk 288 0x8000000000001fa383f59cd08000000000001bcfd86d7b1a7fffffffffffc2b904939ab7 <|
  consChunk 288 0x8000000000000b2af868109080000000000006aea36c233c7fffffffffffc63b39b89aa8 <|
  consChunk 288 0x8000000000001b5e3b011bc57ffffffffffff591749ce2c27fffffffffffe17d1939f473 <|
  consChunk 288 0x8000000000001c2334c2f5017ffffffffffff24c531c962f800000000000044428889f8e <|
  consChunk 288 0x8000000000000e600120b1397fffffffffffe6862cea0a6c800000000000078bad07021e <|
  consChunk 288 0x80000015c5dde1ebcc2f89a08000000b29f8d4b4dacb04da7fffffffffffe9d820309c56 <|
  consChunk 288 0x800000032b1574499c80da5380000002f224e41e334e8c2180000007e1fd61d84ac5a246 <|
  consChunk 288 0x800000001f118e4cc1358239800000011064e20bcd1ac487800000013ea70ba2a0600098 <|
  consChunk 288 0x800000003c34257daf3fcfaa800000005b2512973585c50880000000894d44eb5a897c26 <|
  consChunk 288 0x800000000bcfa4b78e50c6848000000020320fda758dd556800000000447ecbb5a23b414 <|
  consChunk 288 0x800000000f46343163b60c4e8000000001b8a45a297a7765800000001af0923106e64de8 <|
  consChunk 288 0x800000000c2f13744285468f8000000004f6f9efc59fd511800000000274c0a85d3480fd <|
  consChunk 288 0x8000000000464d2ac69eb7558000000006a43c6cedbaa99680000000025782d57d9686e8 <|
  consChunk 288 0x800000000000260c465ff921800000000044ddfca4cc3f5b8000000005ebd2909743a962 <|
  0x80000000001d51aa70d8ae0380000000001e0ae70dc21a048000000000000005e616feed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7047` pass. -/
theorem node7047_first : firstCheck 7047 node7047 = true := by
  cega

/-- The fields `13` to `24` of the node `7047` pass. -/
theorem node7047_second : fieldsCheck 13 12 7047 node7047 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
